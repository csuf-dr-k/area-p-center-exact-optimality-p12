// ===================== MWR: moving-witness relaxation (step S0006) =====================
// DISCOVERY ONLY, floating point, NOT MECHANICALLY VERIFIED.  C++ port of discovery/mwr.py.
// For a box of normalized labeled center tuples and any covering with radius r in [rlo, sqrt(T2)], derive
// witnesses that must exist (anchor contacts, side ties from chord ends, lens-tip triples) and solve the convex
// program  min s  s.t. |W - G_i|^2 <= s on all forced contacts, G in box, W in its region.  Value > T2 excludes.
// Included by loc12m.cpp after the definitions of P, N, NA, Vec, T2, ANCH.  p = 12 copy of
// Research/ExactOptimalityP11/discovery/mwr_inc.h made by port_loc12m.py (only the default lower radius changed).
#include <cmath>
#include <cstring>
#include <functional>
static bool OPT_MWR = false; static double MWRW = 0.45; static int MWRDIS = 12; static int MWRSOLVES = 400; static int MWRROUNDS = 1;
static thread_local long MWR_PIECES = 0, MWR_SOLVES_T = 0; static thread_local int MTIP_LAST = 0; static thread_local vector<double> MWR_X, MWR_LO, MWR_HI;   // S0008 instrumentation (tip pieces, relaxation solves)
static int MWRBUDGET = 3000; static int MWRNRP = 6; static int MWRALT = 2;   // S0008 mwralt=K: lens-tip disjunctions with up to K third disks
static double MWR_RLO = 0.16286750;   // sqrt(1/(12 pi)): area bound 12 pi r^2 >= 1 (option mwrrlo= changes it)
struct MWit { int nown; int own[3]; int nalt; int alt[4]; double lo[2], hi[2];
  int kind = -1, cost = 0, dep = -1, ti = -1, tj = -1, tsg = 0; int sd = -1, dr = 0; double kl = 0, kh = 0; };   // S0009: kind 0 side, 1 tip, 2 fixed; cost = primitive checks; dep = witness it relies on
struct MIV { double l, h; };
static inline MIV miadd(MIV a, MIV b) { return {a.l + b.l, a.h + b.h}; }
static inline MIV misub(MIV a, MIV b) { return {a.l - b.h, a.h - b.l}; }
static inline MIV mimul(MIV a, MIV b) { double p[4] = {a.l * b.l, a.l * b.h, a.h * b.l, a.h * b.h}; return {min(min(p[0], p[1]), min(p[2], p[3])), max(max(p[0], p[1]), max(p[2], p[3]))}; }
static inline MIV misq(MIV a) { if (a.l >= 0) return {a.l * a.l, a.h * a.h}; if (a.h <= 0) return {a.h * a.h, a.l * a.l}; return {0, max(a.l * a.l, a.h * a.h)}; }
static inline MIV misqrt(MIV a) { return {sqrt(max(0.0, a.l)), sqrt(max(0.0, a.h))}; }
static inline double mbdist2(const double* l1, const double* h1, const double* l2, const double* h2) {
  double dx = max(0.0, max(l1[0] - h2[0], l2[0] - h1[0])), dy = max(0.0, max(l1[1] - h2[1], l2[1] - h1[1]));
  return dx * dx + dy * dy;
}
// side maps: s = 0 bottom (x,y); 1 top (x,1-y); 2 left (y,x); 3 right (y,1-x)
static inline void smap(int s, double x, double y, double& u, double& v) {
  if (s == 0) { u = x; v = y; } else if (s == 1) { u = x; v = 1 - y; } else if (s == 2) { u = y; v = x; } else { u = y; v = 1 - x; }
}
static inline void sinv0(int s, double u, double& x, double& y) {   // side point (u, 0) back to Q
  if (s == 0) { x = u; y = 0; } else if (s == 1) { x = u; y = 1; } else if (s == 2) { x = 0; y = u; } else { x = 1; y = u; }
}
static void mwr_sides(const double (*L)[2], const double (*H)[2], double rlo, vector<MWit>& W) {
  double R = sqrt(T2);
  for (int s = 0; s < 4; s++) {
    double bl[P][2], bh[P][2];
    for (int k = 0; k < P; k++) {
      double u0, v0, u1, v1; smap(s, L[k][0], L[k][1], u0, v0); smap(s, H[k][0], H[k][1], u1, v1);
      bl[k][0] = min(u0, u1); bh[k][0] = max(u0, u1); bl[k][1] = min(v0, v1); bh[k][1] = max(v0, v1);
    }
    bool kn[P] = {}; double klo[P], khi[P]; int kdep[P]; for (int k = 0; k < P; k++) kdep[k] = -1;
    for (int k = 0; k < NA; k++) { double u, v; smap(s, ANCH[k][0], ANCH[k][1], u, v); if (fabs(v) < 1e-12) { kn[k] = true; klo[k] = khi[k] = u; } }
    bool done[P][2] = {};
    bool changed = true;
    while (changed) {
      changed = false;
      for (int k = 0; k < P; k++) {
        if (!kn[k]) continue;
        double ylo = max(0.0, bl[k][1]), yhi = max(0.0, bh[k][1]);
        for (int dir = 0; dir < 2; dir++) {
          if (done[k][dir]) continue;
          unsigned cmk = 0; double x0 = 1e300, x1 = -1e300; bool okall = true, any = false;
          for (int pp = 0; pp < MWRNRP; pp++) {
            double ra = rlo + (R - rlo) * pp / MWRNRP, rb = rlo + (R - rlo) * (pp + 1) / MWRNRP;
            double wmax = sqrt(max(0.0, rb * rb - ylo * ylo)), wmin = sqrt(max(0.0, ra * ra - yhi * yhi));
            double a0, a1;
            if (dir == 0) { a0 = max(klo[k], bl[k][0] + wmin); a1 = bh[k][0] + wmax; if (a0 <= a1 && a1 >= 1 - 1e-9) okall = false; }
            else { a0 = bl[k][0] - wmax; a1 = min(khi[k], bh[k][0] - wmin); if (a0 <= a1 && a0 <= 1e-9) okall = false; }
            if (a0 > a1) continue;
            any = true; x0 = min(x0, a0); x1 = max(x1, a1);
            for (int m = 0; m < P; m++) {
              if (m == k) continue;
              double dx = max(0.0, max(bl[m][0] - (a1 + 1e-9), (a0 - 1e-9) - bh[m][0])), dy = max(0.0, bl[m][1]);
              if (dx * dx + dy * dy <= rb * rb + 1e-12) cmk |= 1u << m;
            }
          }
          if (!okall || !any || __builtin_popcount(cmk) != 1) continue;
          int cm = __builtin_ctz(cmk);
          done[k][dir] = true;
          MWit w; w.nown = 2; w.own[0] = k; w.own[1] = cm; w.nalt = 0;
          w.kind = 0; w.cost = MWRNRP * (P - 1); w.dep = kdep[k]; w.sd = s; w.dr = dir; w.kl = klo[k]; w.kh = khi[k];
          double xa, ya, xb, yb; sinv0(s, x0, xa, ya); sinv0(s, x1, xb, yb);
          w.lo[0] = min(xa, xb); w.hi[0] = max(xa, xb); w.lo[1] = min(ya, yb); w.hi[1] = max(ya, yb);
          W.push_back(w);
          if (!kn[cm]) { kn[cm] = true; klo[cm] = x0; khi[cm] = x1; kdep[cm] = (int)W.size() - 1; changed = true; }
        }
      }
    }
  }
}
// S0009: re-check one side witness with nrp uniform r-pieces; true iff the same unique next disk results
static bool mside_check(const double (*L)[2], const double (*H)[2], const MWit& w, double rlo, int nrp) {
  double R = sqrt(T2);
  int s = w.sd, k = w.own[0], dir = w.dr; double bl[P][2], bh[P][2];
  for (int m = 0; m < P; m++) { double u0, v0, u1, v1; smap(s, L[m][0], L[m][1], u0, v0); smap(s, H[m][0], H[m][1], u1, v1);
    bl[m][0] = min(u0, u1); bh[m][0] = max(u0, u1); bl[m][1] = min(v0, v1); bh[m][1] = max(v0, v1); }
  double ylo = max(0.0, bl[k][1]), yhi = max(0.0, bh[k][1]); unsigned cmk = 0; bool any = false;
  for (int pp = 0; pp < nrp; pp++) {
    double ra = rlo + (R - rlo) * pp / nrp, rb = rlo + (R - rlo) * (pp + 1) / nrp;
    double wmax = sqrt(max(0.0, rb * rb - ylo * ylo)), wmin = sqrt(max(0.0, ra * ra - yhi * yhi)), a0, a1;
    if (dir == 0) { a0 = max(w.kl, bl[k][0] + wmin); a1 = bh[k][0] + wmax; if (a0 <= a1 && a1 >= 1 - 1e-9) return false; }
    else { a0 = bl[k][0] - wmax; a1 = min(w.kh, bh[k][0] - wmin); if (a0 <= a1 && a0 <= 1e-9) return false; }
    if (a0 > a1) continue;
    any = true;
    for (int m = 0; m < P; m++) { if (m == k) continue;
      double dx = max(0.0, max(bl[m][0] - (a1 + 1e-9), (a0 - 1e-9) - bh[m][0])), dy = max(0.0, bl[m][1]);
      if (dx * dx + dy * dy <= rb * rb + 1e-12) cmk |= 1u << m; }
  }
  return any && cmk == (1u << w.own[1]);
}
// tip pieces: v[5] = xi, yi, xj, yj, r.  returns 0 none, 1 ok (tp, tm filled), 2 degenerate
static int mtip_piece(const MIV* v, MIV* tpx, MIV* tpy, MIV* tmx, MIV* tmy) {
  MIV dx = misub(v[2], v[0]), dy = misub(v[3], v[1]);
  MIV l2 = miadd(misq(dx), misq(dy));
  if (l2.l <= 1e-12) return 2;
  MIV rr2 = misq(v[4]);
  MIV q = {rr2.l / l2.h - 0.25, rr2.h / l2.l - 0.25};
  if (q.h < 0) return 0;
  MIV hl = misqrt({max(0.0, q.l), q.h});
  MIV mx = mimul(miadd(v[0], v[2]), {0.5, 0.5}), my = mimul(miadd(v[1], v[3]), {0.5, 0.5});
  MIV ox = mimul(hl, {-dy.h, -dy.l}), oy = mimul(hl, dx);
  *tpx = miadd(mx, ox); *tpy = miadd(my, oy); *tmx = misub(mx, ox); *tmy = misub(my, oy);
  return 1;
}
// returns number of possible third disks (0 = fail), fills alts and hull
static int mtip_force(const double (*L)[2], const double (*H)[2], int i, int j, int sg, double rlo, int allow, int* alts, double* hl, double* hh) {
  double R2 = T2;
  unsigned cmask = 0; hl[0] = hl[1] = 1e300; hh[0] = hh[1] = -1e300;
  struct Pc { MIV v[5]; int dep; };
  vector<Pc> st; st.reserve(64);
  Pc p0; p0.v[0] = {L[i][0], H[i][0]}; p0.v[1] = {L[i][1], H[i][1]}; p0.v[2] = {L[j][0], H[j][0]}; p0.v[3] = {L[j][1], H[j][1]}; p0.v[4] = {rlo, sqrt(T2)}; p0.dep = 0;
  st.push_back(p0);
  int used = 0;
  while (!st.empty()) {
    Pc pc = st.back(); st.pop_back();
    if (++used > MWRBUDGET) { MTIP_LAST = used; return 0; }
    MWR_PIECES++;
    MIV ax, ay, bx, by; int rs = mtip_piece(pc.v, &ax, &ay, &bx, &by);
    if (rs == 0) continue;
    if (rs == 1) {
      MIV tx = sg > 0 ? ax : bx, ty = sg > 0 ? ay : by;
      bool inside = tx.l > 1e-9 && ty.l > 1e-9 && tx.h < 1 - 1e-9 && ty.h < 1 - 1e-9;
      if (inside) {
        double rl[2] = {tx.l, ty.l}, rh[2] = {tx.h, ty.h};
        unsigned cm = 0;
        double rb2 = pc.v[4].h * pc.v[4].h;
        for (int m = 0; m < P; m++) if (m != i && m != j && mbdist2(L[m], H[m], rl, rh) <= rb2) cm |= 1u << m;
        unsigned u = cm | cmask;
        if (cm && __builtin_popcount(u) <= allow) {
          cmask = u; hl[0] = min(hl[0], rl[0]); hl[1] = min(hl[1], rl[1]); hh[0] = max(hh[0], rh[0]); hh[1] = max(hh[1], rh[1]);
          continue;
        }
      }
    }
    if (pc.dep >= 16) { MTIP_LAST = used; return 0; }
    int q = 0; double bw = -1;
    for (int k = 0; k < 5; k++) { double w = (pc.v[k].h - pc.v[k].l) * (k == 4 ? 0.5 : 1.0); if (w > bw) { bw = w; q = k; } }
    double mid = 0.5 * (pc.v[q].l + pc.v[q].h);
    Pc a = pc, b = pc; a.v[q].h = mid; b.v[q].l = mid; a.dep = b.dep = pc.dep + 1;
    st.push_back(a); st.push_back(b);
  }
  int n = 0; for (int m = 0; m < P; m++) if (cmask >> m & 1) alts[n++] = m;
  MTIP_LAST = used;
  return n;
}
struct MState { vector<MWit> W; bool meet[P][P]; bool tried[P][P][2]; int msrc[P][P]; };   // msrc: witness index proving the pair meets, -2 segment argument
static void mwr_tips(const double (*L)[2], const double (*H)[2], double rlo, MState& st) {
  bool changed = true;
  while (changed) {
    changed = false;
    for (int i = 0; i < P; i++) for (int j = i + 1; j < P; j++) {
      if (!st.meet[i][j]) continue;
      for (int sgi = 0; sgi < 2; sgi++) {
        if (st.tried[i][j][sgi]) continue;
        st.tried[i][j][sgi] = true;
        int sg = sgi ? -1 : 1, alts[P]; double hl[2], hh[2];
        int n = mtip_force(L, H, i, j, sg, rlo, 1, alts, hl, hh);
        if (n == 1) {
          MWit w; w.nown = 3; w.own[0] = i; w.own[1] = j; w.own[2] = alts[0]; w.nalt = 0;
          w.kind = 1; w.cost = MTIP_LAST; w.dep = st.msrc[i][j]; w.ti = i; w.tj = j; w.tsg = sg;
          w.lo[0] = hl[0]; w.lo[1] = hl[1]; w.hi[0] = hh[0]; w.hi[1] = hh[1]; st.W.push_back(w);
          int m = alts[0], qi = (int)st.W.size() - 1;
          if (!st.meet[i][m]) { st.meet[i][m] = st.meet[m][i] = true; st.msrc[i][m] = st.msrc[m][i] = qi; changed = true; }
          if (!st.meet[j][m]) { st.meet[j][m] = st.meet[m][j] = true; st.msrc[j][m] = st.msrc[m][j] = qi; changed = true; }
          continue;
        }
        for (int al = 2; al <= MWRALT; al++) {
          n = mtip_force(L, H, i, j, sg, rlo, al, alts, hl, hh);
          if (n >= 2 && n <= al) {
            MWit w; w.nown = 2; w.own[0] = i; w.own[1] = j; w.nalt = n; for (int z = 0; z < n; z++) w.alt[z] = alts[z];
            w.kind = 1; w.cost = MTIP_LAST; w.dep = st.msrc[i][j]; w.ti = i; w.tj = j; w.tsg = sg;
            w.lo[0] = hl[0]; w.lo[1] = hl[1]; w.hi[0] = hh[0]; w.hi[1] = hh[1]; st.W.push_back(w);
            break;
          }
        }
      }
    }
  }
}
static void mwr_derive_st(const double (*L)[2], const double (*H)[2], double rlo, MState& st) {
  st.W.clear(); memset(st.meet, 0, sizeof st.meet); memset(st.tried, 0, sizeof st.tried); memset(st.msrc, 0xff, sizeof st.msrc);
  mwr_sides(L, H, rlo, st.W);
  for (size_t q = 0; q < st.W.size(); q++) { auto& w = st.W[q]; for (int a = 0; a < w.nown; a++) for (int b = 0; b < w.nown; b++) if (a != b) { st.meet[w.own[a]][w.own[b]] = true; if (st.msrc[w.own[a]][w.own[b]] < 0) st.msrc[w.own[a]][w.own[b]] = q; } }
  double R2 = T2;
  for (int i = 0; i < P; i++) for (int j = i + 1; j < P; j++) {
    if (st.meet[i][j]) continue;
    bool ok = true; const int K = 8;
    for (int q = 0; q < K && ok; q++) {
      double t0 = (double)q / K, t1 = (double)(q + 1) / K, sl[2], sh[2];
      for (int c = 0; c < 2; c++) {
        double a0 = (1 - t0) * L[i][c] + t0 * L[j][c], a1 = (1 - t1) * L[i][c] + t1 * L[j][c];
        double b0 = (1 - t0) * H[i][c] + t0 * H[j][c], b1 = (1 - t1) * H[i][c] + t1 * H[j][c];
        sl[c] = min(a0, a1); sh[c] = max(b0, b1);
      }
      for (int m = 0; m < P && ok; m++) if (m != i && m != j && mbdist2(L[m], H[m], sl, sh) <= R2) ok = false;
    }
    if (ok) { st.meet[i][j] = st.meet[j][i] = true; st.msrc[i][j] = st.msrc[j][i] = -2; }
  }
  mwr_tips(L, H, rlo, st);
}
static void mwr_derive(const double (*L)[2], const double (*H)[2], double rlo, vector<MWit>& W) {
  MState st; mwr_derive_st(L, H, rlo, st); W = st.W;
}
// ---------- barrier solver for  min s  s.t. s >= |P - G_k|^2 ----------
// variables: G (22), then 2 per witness, then s.  contacts: (k, wit index or -1-anchor)
struct MCon { int k; int w; };
static bool chol_solve(vector<double>& A, vector<double>& b, int n) {
  for (int j = 0; j < n; j++) {
    double d = A[j * n + j]; for (int k = 0; k < j; k++) d -= A[j * n + k] * A[j * n + k];
    if (d <= 1e-300) return false; d = sqrt(d); A[j * n + j] = d;
    for (int i = j + 1; i < n; i++) { double s = A[i * n + j]; for (int k = 0; k < j; k++) s -= A[i * n + k] * A[j * n + k]; A[i * n + j] = s / d; }
  }
  for (int i = 0; i < n; i++) { double s = b[i]; for (int k = 0; k < i; k++) s -= A[i * n + k] * b[k]; b[i] = s / A[i * n + i]; }
  for (int i = n - 1; i >= 0; i--) { double s = b[i]; for (int k = i + 1; k < n; k++) s -= A[k * n + i] * b[k]; b[i] = s / A[i * n + i]; }
  return true;
}
// mode 0: decide (stop when lb > T2 -> return lb; or ub <= T2 -> return ub);  mode 1: accurate value (gap < 1e-9)
static double mwr_solve(const double (*L)[2], const double (*H)[2], const vector<MWit>& W, const vector<MCon>& C, int mode, double* Gout = nullptr, vector<double>* muout = nullptr) {
  MWR_SOLVES_T++;
  int nw = W.size(), nv = N + 2 * nw + 1, S = nv - 1;
  vector<double> lo(nv), hi(nv), x(nv); vector<char> fx(nv, 0);
  for (int k = 0; k < P; k++) for (int c = 0; c < 2; c++) { lo[2 * k + c] = L[k][c]; hi[2 * k + c] = H[k][c]; }
  for (int q = 0; q < nw; q++) for (int c = 0; c < 2; c++) { lo[N + 2 * q + c] = W[q].lo[c]; hi[N + 2 * q + c] = W[q].hi[c]; }
  for (int v = 0; v < S; v++) { if (hi[v] - lo[v] < 1e-11) { fx[v] = 1; x[v] = 0.5 * (lo[v] + hi[v]); } else x[v] = 0.5 * (lo[v] + hi[v]); }
  vector<int> fr; for (int v = 0; v < S; v++) if (!fx[v]) fr.push_back(v); fr.push_back(S);
  vector<int> pos(nv, -1); for (size_t a = 0; a < fr.size(); a++) pos[fr[a]] = a;
  int nf = fr.size();
  auto pt = [&](const vector<double>& z, const MCon& c, double& px, double& py) {
    if (c.w < 0) { px = ANCH[-1 - c.w][0]; py = ANCH[-1 - c.w][1]; } else { px = z[N + 2 * c.w]; py = z[N + 2 * c.w + 1]; }
  };
  double m0 = 0; for (auto& c : C) { double px, py; pt(x, c, px, py); double dx = px - x[2 * c.k], dy = py - x[2 * c.k + 1]; m0 = max(m0, dx * dx + dy * dy); }
  x[S] = m0 + 0.01;
  int mtot = C.size() + 2 * (nf - 1);
  auto fval = [&](const vector<double>& z, double t, double& f) -> bool {
    f = t * z[S];
    for (auto& c : C) { double px, py; pt(z, c, px, py); double dx = px - z[2 * c.k], dy = py - z[2 * c.k + 1]; double cc = z[S] - dx * dx - dy * dy; if (cc <= 0) return false; f -= log(cc); }
    for (int a = 0; a < nf - 1; a++) { int v = fr[a]; double p = z[v] - lo[v], q = hi[v] - z[v]; if (p <= 0 || q <= 0) return false; f -= log(p) + log(q); }
    return true;
  };
  vector<double> Hm(nf * nf), g(nf), dlt(nf), z2(nv);
  double t = 1.0;
  for (int outer = 0; outer < 40; outer++) {
    for (int it = 0; it < 60; it++) {
      fill(Hm.begin(), Hm.end(), 0.0); fill(g.begin(), g.end(), 0.0);
      g[pos[S]] = t;
      for (auto& c : C) {
        double px, py; pt(x, c, px, py); double dx = px - x[2 * c.k], dy = py - x[2 * c.k + 1];
        double cc = x[S] - dx * dx - dy * dy;
        int id[5]; double gv[5]; int ni = 0;
        id[ni] = pos[S]; gv[ni++] = 1;
        if (pos[2 * c.k] >= 0) { id[ni] = pos[2 * c.k]; gv[ni++] = 2 * dx; }
        if (pos[2 * c.k + 1] >= 0) { id[ni] = pos[2 * c.k + 1]; gv[ni++] = 2 * dy; }
        int wx = c.w >= 0 ? pos[N + 2 * c.w] : -1, wy = c.w >= 0 ? pos[N + 2 * c.w + 1] : -1;
        if (wx >= 0) { id[ni] = wx; gv[ni++] = -2 * dx; }
        if (wy >= 0) { id[ni] = wy; gv[ni++] = -2 * dy; }
        for (int a = 0; a < ni; a++) { g[id[a]] -= gv[a] / cc; for (int b = 0; b < ni; b++) Hm[id[a] * nf + id[b]] += gv[a] * gv[b] / (cc * cc); }
        // -hess(c)/c : +2/c on G and W diagonals, -2/c on the G-W cross terms
        int gx = pos[2 * c.k], gy = pos[2 * c.k + 1];
        if (gx >= 0) Hm[gx * nf + gx] += 2 / cc;
        if (gy >= 0) Hm[gy * nf + gy] += 2 / cc;
        if (wx >= 0) Hm[wx * nf + wx] += 2 / cc;
        if (wy >= 0) Hm[wy * nf + wy] += 2 / cc;
        if (gx >= 0 && wx >= 0) { Hm[gx * nf + wx] -= 2 / cc; Hm[wx * nf + gx] -= 2 / cc; }
        if (gy >= 0 && wy >= 0) { Hm[gy * nf + wy] -= 2 / cc; Hm[wy * nf + gy] -= 2 / cc; }
      }
      for (int a = 0; a < nf - 1; a++) { int v = fr[a]; double p = x[v] - lo[v], q = hi[v] - x[v]; g[a] += -1 / p + 1 / q; Hm[a * nf + a] += 1 / (p * p) + 1 / (q * q); }
      for (int a = 0; a < nf; a++) dlt[a] = -g[a];
      vector<double> Hc = Hm; for (int a = 0; a < nf; a++) Hc[a * nf + a] += 1e-14;
      if (!chol_solve(Hc, dlt, nf)) break;
      double lam2 = 0; for (int a = 0; a < nf; a++) lam2 -= g[a] * dlt[a];
      if (lam2 < 1e-10) break;
      double f0; fval(x, t, f0);
      double al = 1; bool moved = false;
      for (int ls = 0; ls < 60; ls++) {
        z2 = x; for (int a = 0; a < nf; a++) z2[fr[a]] += al * dlt[a];
        double f1; if (fval(z2, t, f1) && f1 <= f0 - 0.25 * al * lam2) { x = z2; moved = true; break; }
        al *= 0.5;
      }
      if (!moved) break;
    }
    double ub = x[S], lb;
    {   // rigorous (up to rounding) dual bound: mu = normalized barrier multipliers, q(x) = sum mu_i |P_i - G_k|^2 is
        // convex, so min_box q >= q(xh) + sum_j min(g_j (lo_j - xh_j), g_j (hi_j - xh_j)).
      vector<double> gq(nv, 0.0); double Lsum = 0, qv = 0;
      vector<double> mu(C.size());
      for (size_t ci = 0; ci < C.size(); ci++) { double px, py; pt(x, C[ci], px, py); double dx = px - x[2 * C[ci].k], dy = py - x[2 * C[ci].k + 1]; mu[ci] = 1.0 / (x[S] - dx * dx - dy * dy); Lsum += mu[ci]; }
      for (size_t ci = 0; ci < C.size(); ci++) {
        const MCon& c = C[ci]; double m_ = mu[ci] / Lsum, px, py; pt(x, c, px, py); double dx = px - x[2 * c.k], dy = py - x[2 * c.k + 1];
        qv += m_ * (dx * dx + dy * dy);
        gq[2 * c.k] -= 2 * m_ * dx; gq[2 * c.k + 1] -= 2 * m_ * dy;
        if (c.w >= 0) { gq[N + 2 * c.w] += 2 * m_ * dx; gq[N + 2 * c.w + 1] += 2 * m_ * dy; }
      }
      lb = qv;
      for (int v = 0; v < S; v++) if (!fx[v]) lb += min(gq[v] * (lo[v] - x[v]), gq[v] * (hi[v] - x[v]));
      if (muout) { muout->assign(C.size(), 0.0); for (size_t ci = 0; ci < C.size(); ci++) (*muout)[ci] = mu[ci] / Lsum; MWR_X = x; MWR_LO = lo; MWR_HI = hi; }
    }
    if (Gout) for (int v = 0; v < N; v++) Gout[v] = x[v];
    if (mode == 0) { if (lb > T2) return lb; if (ub <= T2) return ub; }
    if ((double)mtot / t < 1e-10) return lb;
    t *= 20;
  }
  return x[S] - (double)mtot / t;
}
static void mwr_cons(const vector<MWit>& W, const vector<int>& choice, vector<MWit>& W2, vector<MCon>& C) {
  W2.clear(); C.clear();
  for (int k = 0; k < NA; k++) C.push_back({k, -1 - k});
  int di = 0;
  for (auto& w : W) {
    if (w.nalt) { if (di >= (int)choice.size()) { di++; continue; } }
    int q = W2.size(); W2.push_back(w);
    for (int a = 0; a < w.nown; a++) C.push_back({w.own[a], q});
    if (w.nalt) { C.push_back({w.alt[choice[di]], q}); di++; }
  }
}
static int MWRDBG = 0; static bool MWRFIX = false;
// fixed witnesses: sample points that only one disk can reach (convex-hull vertices per disk)
static void mwr_fixed(const Vec& lo, const Vec& hi, vector<MWit>& W) {
  vector<Pt> S; samples(lo, hi, S);
  vector<vector<Pt>> own(P);
  for (auto& p : S) { int cnt = 0, f0 = -1; for (int f = 0; f < P && cnt < 2; f++) if (md2(p, lo, hi, f) <= T2) { cnt++; f0 = f; } if (cnt == 1) own[f0].push_back(p); }
  for (int f = 0; f < P; f++) {
    auto& v = own[f]; if (v.empty()) continue;
    sort(v.begin(), v.end(), [](const Pt& a, const Pt& b) { return a.x < b.x || (a.x == b.x && a.y < b.y); });
    v.erase(unique(v.begin(), v.end(), [](const Pt& a, const Pt& b) { return a.x == b.x && a.y == b.y; }), v.end());
    vector<Pt> hl;
    if (v.size() <= 2) hl = v;
    else {
      auto cr = [](const Pt& o, const Pt& a, const Pt& b) { return (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x); };
      vector<Pt> h(2 * v.size()); int k = 0;
      for (size_t i = 0; i < v.size(); i++) { while (k >= 2 && cr(h[k - 2], h[k - 1], v[i]) <= 0) k--; h[k++] = v[i]; }
      for (int i = (int)v.size() - 2, t = k + 1; i >= 0; i--) { while (k >= t && cr(h[k - 2], h[k - 1], v[i]) <= 0) k--; h[k++] = v[i]; }
      h.resize(k - 1); hl = h;
    }
    for (auto& p : hl) { MWit w; w.nown = 1; w.own[0] = f; w.nalt = 0; w.lo[0] = w.hi[0] = p.x; w.lo[1] = w.hi[1] = p.y; w.kind = 2; w.cost = P - 1; W.push_back(w); }
  }
}
static bool MWRPROP = false;
// branch-and-propagate: resolve the first open disjunction; the chosen third disk meets both lens disks, whose
// new lens tips are derived again.  Returns true when every branch is excluded.
static bool mwr_pdfs(const double (*L)[2], const double (*H)[2], double rlo, MState& st, const vector<MWit>& FW, int& solves, int dep) {
  vector<MWit> W2; vector<MCon> C;
  for (int k = 0; k < NA; k++) C.push_back({k, -1 - k});
  const vector<MWit>* lists[2] = {&st.W, &FW};
  for (auto* lst : lists) for (auto& w : *lst) { if (w.nalt) continue; int q = W2.size(); W2.push_back(w); for (int a = 0; a < w.nown; a++) C.push_back({w.own[a], q}); }
  if (++solves > MWRSOLVES) return false;
  double v = mwr_solve(L, H, W2, C, 0);
  if (MWRDBG > 1) printf("   pdfs dep %d wit %zu value %.7f\n", dep, W2.size(), v);
  if (v > T2) return true;
  int q = -1; for (size_t i = 0; i < st.W.size(); i++) if (st.W[i].nalt) { q = i; break; }
  if (q < 0) return false;
  for (int a = 0; a < st.W[q].nalt; a++) {
    MState s2 = st; MWit& w = s2.W[q]; int m = w.alt[a], i = w.own[0], j = w.own[1];
    w.own[2] = m; w.nown = 3; w.nalt = 0;
    s2.meet[i][m] = s2.meet[m][i] = s2.meet[j][m] = s2.meet[m][j] = true;
    mwr_tips(L, H, rlo, s2);
    if (!mwr_pdfs(L, H, rlo, s2, FW, solves, dep + 1)) return false;
  }
  return true;
}
// lower bound on min over all disjunction branches of the relaxation value (branch and bound, accurate solves);
// returns +inf-like (> T2) as soon as every branch exceeds T2.  budget exhaustion returns the forced-only value.
static double mwr_minbranch(const double (*L)[2], const double (*H)[2], const vector<MWit>& W, int nd, double vroot) {
  vector<MWit> W2; vector<MCon> C; vector<int> ch; vector<double> pv; vector<int> ar; for (auto& w : W) if (w.nalt) ar.push_back(w.nalt);
  double best = 1e300; int solves = 0; bool hit = false;
  function<void(int)> rec = [&](int lev) {
    if (hit) return;
    double v;
    if (lev == 0) v = vroot;
    else {
      if (++solves > MWRSOLVES) { hit = true; return; }
      mwr_cons(W, ch, W2, C);
      v = max(mwr_solve(L, H, W2, C, 1), pv.back());   // a child's relaxation contains its parent's
    }
    pv.push_back(v);
    if (MWRDBG > 1) { printf("   bb lev %d [", lev); for (int c : ch) printf("%d", c); printf("] %.7f\n", v); }
    if (v >= best) { pv.pop_back(); return; }            // completions are >= v >= best
    if (lev == nd) { best = v; pv.pop_back(); return; }
    for (int a = 0; a < ar[lev]; a++) { ch.push_back(a); rec(lev + 1); ch.pop_back(); }
    pv.pop_back();
  };
  rec(0);
  if (hit) return vroot;
  return best;
}
// returns true if the box is excluded (no covering with r^2 <= T2)
static bool mwr_test(const Vec& lo, const Vec& hi, double* val = nullptr) {
  double L[P][2], H[P][2];
  for (int k = 0; k < P; k++) for (int c = 0; c < 2; c++) { L[k][c] = lo[2 * k + c]; H[k][c] = hi[2 * k + c]; }
  double rlo = MWR_RLO; vector<MWit> W, W2; vector<MCon> C;
  double best = 0;
  for (int rd = 0; rd < MWRROUNDS; rd++) {
    mwr_derive(L, H, rlo, W);
    if (MWRFIX) mwr_fixed(lo, hi, W);
    mwr_cons(W, {}, W2, C);
    double v0 = mwr_solve(L, H, W2, C, 1);
    int nd = 0; for (auto& w : W) if (w.nalt) nd++;
    nd = min(nd, MWRDIS);
    bool last = rd + 1 == MWRROUNDS;
    if (last && MWRPROP && nd > 0 && v0 <= T2) {
      MState st; mwr_derive_st(L, H, rlo, st);
      vector<MWit> FW; if (MWRFIX) mwr_fixed(lo, hi, FW);
      int solves = 0; bool ex = mwr_pdfs(L, H, rlo, st, FW, solves, 0);
      if (MWRDBG) printf("   round %d (last, prop) rlo %.5f wit %zu disj %d forced %.7f pdfs %s solves %d\n", rd, rlo, W.size(), nd, v0, ex ? "EXCL" : "no", solves);
      if (val) *val = ex ? T2 : max(best, v0);
      return ex;
    }
    if (last && nd > 0 && v0 <= T2) {
      int solves = 0; vector<int> ch; vector<int> ar; for (auto& w : W) if (w.nalt) ar.push_back(w.nalt);
      function<bool(int)> dfs = [&](int lev) -> bool {
        if (lev > 0) {
          if (++solves > MWRSOLVES) return false;
          mwr_cons(W, ch, W2, C);
          if (mwr_solve(L, H, W2, C, 0) > T2) return true;
          if (lev == nd) return false;
        }
        for (int a = 0; a < ar[lev]; a++) { ch.push_back(a); bool ok = dfs(lev + 1); ch.pop_back(); if (!ok) return false; }
        return true;
      };
      bool ex = dfs(0);
      if (MWRDBG) printf("   round %d (last) rlo %.5f wit %zu disj %d forced %.7f dfs %s\n", rd, rlo, W.size(), nd, v0, ex ? "EXCL" : "no");
      if (val) *val = ex ? T2 : max(best, v0);
      return ex;
    }
    double v = (v0 > T2 || nd == 0) ? v0 : mwr_minbranch(L, H, W, nd, v0);
    if (MWRDBG) printf("   round %d rlo %.5f wit %zu disj %d forced %.7f minbranch %.7f\n", rd, rlo, W.size(), nd, v0, v);
    best = max(best, v);
    if (v > T2) { if (val) *val = v; return true; }
    double nr = sqrt(max(0.0, v)) - 1e-9;
    if (nr <= rlo + 1e-5) break;
    rlo = nr;
  }
  if (val) *val = best;
  return false;
}

// ===================== S0008: adaptive point branching (APB) on top of MWR =====================
// DISCOVERY ONLY.  Solve the forced-witness relaxation; take the point p* of Q worst covered by the relaxation's
// centers; branch on which disk (among those whose box reaches p*) covers it (fixed point witness); recurse.
// The box is excluded when every branch is (relaxation value > T2) or p* is reachable by no box.
static int APB = 0;            // option apb=B: total relaxation solves allowed per node (0 = off)
static int APB_DEPTH = 12;     // apbd=D: maximal number of branched points on a path
static long APB_SOLVES_EXCL = 0, APB_CALLS = 0, APB_EXCL = 0;
static void apb_worst(const double* G, double& px, double& py, double& dmax) {
  dmax = -1; const int M = 48;
  for (int a = 0; a <= M; a++) for (int b = 0; b <= M; b++) {
    double x = (double)a / M, y = (double)b / M, m = 1e300;
    for (int f = 0; f < P; f++) { double dx = x - G[2 * f], dy = y - G[2 * f + 1]; m = min(m, dx * dx + dy * dy); }
    if (m > dmax) { dmax = m; px = x; py = y; }
  }
  double st = 0.5 / M;   // pattern search refinement
  for (int it = 0; it < 40 && st > 1e-7; it++) {
    bool imp = false;
    for (int dd = 0; dd < 8; dd++) {
      double ang = dd * M_PI / 4, x = min(1.0, max(0.0, px + st * cos(ang))), y = min(1.0, max(0.0, py + st * sin(ang))), m = 1e300;
      for (int f = 0; f < P; f++) { double dx = x - G[2 * f], dy = y - G[2 * f + 1]; m = min(m, dx * dx + dy * dy); }
      if (m > dmax) { dmax = m; px = x; py = y; imp = true; }
    }
    if (!imp) st *= 0.5;
  }
}
static bool mwr_apb(const Vec& lo, const Vec& hi, long* nsolve = nullptr) {
  double L[P][2], H[P][2];
  for (int k = 0; k < P; k++) for (int c = 0; c < 2; c++) { L[k][c] = lo[2 * k + c]; H[k][c] = hi[2 * k + c]; }
  vector<MWit> W, W0; vector<MCon> C0;
  mwr_derive(L, H, MWR_RLO, W);
  if (MWRFIX) mwr_fixed(lo, hi, W);
  mwr_cons(W, {}, W0, C0);
  int solves = 0; bool budget = false;
  vector<MWit> Wc = W0; vector<MCon> Cc = C0;
  function<bool(int)> rec = [&](int dep) -> bool {
    if (++solves > APB) { budget = true; return false; }
    double G[N];
    double v = mwr_solve(L, H, Wc, Cc, 1, G);
    if (v > T2) return true;
    double px, py, dm; apb_worst(G, px, py, dm);
    if (dm <= T2) { if (getenv("APBDBG")) { printf("    APB stop: covered dm/T2 %.6f v/T2 %.6f dep %d G", dm / T2, v / T2, dep); for (int k = 0; k < N; k++) printf(" %.6f", G[k]); printf("\n"); } return false; }
    if (dep >= APB_DEPTH) { if (getenv("APBDBG")) printf("    APB stop: depth %d v/T2 %.6f dm/T2 %.6f\n", dep, v / T2, dm / T2); return false; }
    vector<pair<double, int>> cand;
    for (int f = 0; f < P; f++) {
      double dx = max(0.0, max(L[f][0] - px, px - H[f][0])), dy = max(0.0, max(L[f][1] - py, py - H[f][1]));
      if (dx * dx + dy * dy <= T2) { double ex = px - G[2 * f], ey = py - G[2 * f + 1]; cand.push_back({ex * ex + ey * ey, f}); }
    }
    sort(cand.begin(), cand.end());
    for (auto& cf : cand) {
      MWit w; w.nown = 1; w.own[0] = cf.second; w.nalt = 0; w.lo[0] = w.hi[0] = px; w.lo[1] = w.hi[1] = py;
      int q = Wc.size(); Wc.push_back(w); Cc.push_back({cf.second, q});
      bool ok = rec(dep + 1);
      Wc.pop_back(); Cc.pop_back();
      if (!ok) return false;
    }
    return true;                             // every candidate branch excluded (or no candidate)
  };
  bool ex = rec(0);
  if (nsolve) *nsolve = solves;
  return ex && !budget;
}
// ===================== S0009: certificate audit of an MWR leaf =====================
// DISCOVERY ONLY.  Re-runs the mwr_test logic (one round, DFS over disjunctions) and records, for every dual
// certificate (one per excluded DFS node), the witnesses with dual weight, then the derivation closure (side-chain
// predecessors, meet sources of lens tips) and its primitive check counts.
struct MAudit {
  bool excl = false; int ncert = 0; long contacts = 0, contacts_used = 0; int nwit = 0, used_side = 0, used_tip = 0, used_fix = 0, used_seg = 0;
  long side_checks = 0, tip_pieces = 0, fix_checks = 0, seg_checks = 0, all_tip_pieces = 0; bool pruned_ok = true; int dfs_nodes = 0; long side_min = 0;
  long own_cost = 0, sh_new = 0, base_cost = 0; int sh_outer = 0, sh_inner = 0, sh_none = 0;   // sharing (option share)
  long tl_in = 0, tl_reg = 0, tl_sep = 0, tl_fail = 0; double regpad = 0;
  struct TipInfo { uint64_t key; long cost; long sep[P]; int nalt; };   // S0011: per used tip, separation tree leaves per disk
  vector<TipInfo> tinfo; int altadd = 0;
  vector<pair<uint64_t, long>> tipcost; int dropped = 0;   // S0010: cost of each used tip; tips banned by option tipdrop   // breakdown of the no-sharing tip cost (option tiplean)
};
// S0009: Lean-style cost of a lens-tip witness (formulation of S0007, generators/gen_nfw.py): bisection trees over
// (G_i, G_j, mu), mu in [0, MUB], naive interval evaluation of the same expression trees; a leaf certifies one of
// INF = l2 (1/4 + mu^2) - THI > 0, LOW = rlo^2 - l2 (1/4 + mu^2) > 0, or the goal expression > 0.
static int TIPLEAN = 0;   // option tiplean: use this cost for tips
static int REGPAD = 0; static int TIPLA = 0; static int TIPFORM = 0;   // S0010 option tipform: bilinear separation form, mu root range from r_lo   // option tipla: lookahead split choice in the tip trees    // option regpad: widen tip regions as far as all certificates of the leaf still exclude
struct TI { double l, h; };
static inline TI ti_add(TI a, TI b) { return {a.l + b.l, a.h + b.h}; }
static inline TI ti_sub(TI a, TI b) { return {a.l - b.h, a.h - b.l}; }
static inline TI ti_mul(TI a, TI b) { double p1 = a.l * b.l, p2 = a.l * b.h, p3 = a.h * b.l, p4 = a.h * b.h; return {min(min(p1, p2), min(p3, p4)), max(max(p1, p2), max(p3, p4))}; }
static inline TI ti_sq(TI a) { if (a.l >= 0) return {a.l * a.l, a.h * a.h}; if (a.h <= 0) return {a.h * a.h, a.l * a.l}; return {0, max(a.l * a.l, a.h * a.h)}; }
static inline TI ti_c(double c) { return {c, c}; }
// goal kinds: 0..3 inside Q (Lx, 1-Lx, Ly, 1-Ly); 4..7 region (Lx-hl0, hh0-Lx, Ly-hl1, hh1-Ly); 8 separation from m (SEP, SEP2)
// S0010: slope (centered) arithmetic over 7 variables (xi, yi, xj, yj, mu, xm, ym): value at the box center c,
// naive enclosure, and slope intervals S_k with f(x) - f(c) in sum_k S_k (x_k - c_k) on the box.
static int TIPSLOPE = 0;
struct SL { double c; TI v; TI s[7]; };
static inline SL sl_c(double q) { SL r; r.c = q; r.v = {q, q}; for (int k = 0; k < 7; k++) r.s[k] = {0, 0}; return r; }
static inline SL sl_var(int k, TI b) { SL r = sl_c(0); r.c = 0.5 * (b.l + b.h); r.v = b; r.s[k] = {1, 1}; return r; }
static inline SL sl_add(const SL& a, const SL& b) { SL r; r.c = a.c + b.c; r.v = ti_add(a.v, b.v); for (int k = 0; k < 7; k++) r.s[k] = ti_add(a.s[k], b.s[k]); return r; }
static inline SL sl_sub(const SL& a, const SL& b) { SL r; r.c = a.c - b.c; r.v = ti_sub(a.v, b.v); for (int k = 0; k < 7; k++) r.s[k] = ti_sub(a.s[k], b.s[k]); return r; }
static inline SL sl_mul(const SL& a, const SL& b) { SL r; r.c = a.c * b.c; r.v = ti_mul(a.v, b.v); for (int k = 0; k < 7; k++) r.s[k] = ti_add(ti_mul(a.s[k], b.v), ti_mul(ti_c(a.c), b.s[k])); return r; }
static inline SL sl_sq(const SL& a) { SL r; r.c = a.c * a.c; r.v = ti_sq(a.v); TI f = ti_add(a.v, ti_c(a.c)); for (int k = 0; k < 7; k++) r.s[k] = ti_mul(a.s[k], f); return r; }
static inline double sl_lb(const SL& a, const TI* B) {   // lower bound of the centered form, intersected with the naive one
  double lb = a.c; for (int k = 0; k < 7; k++) { double c = 0.5 * (B[k].l + B[k].h); TI d = {B[k].l - c, B[k].h - c}; lb += ti_mul(a.s[k], d).l; }
  return max(lb, a.v.l);
}
static long tip_tree(const TI* B0, int sg, int goal, TI xm, TI ym, const double* hl, const double* hh, double rlo2, long cap, int strat = 0) {
  struct Nd { TI v[5]; int d; }; vector<Nd> st; Nd n0; for (int k = 0; k < 5; k++) n0.v[k] = B0[k]; n0.d = 0; st.push_back(n0);
  long leaves = 0, nodes = 0;
  auto score = [&](const TI* v) -> double {   // max of the certifying lower bounds (> 0: leaf)
    if (TIPSLOPE) {
      TI B[7] = {v[0], v[1], v[2], v[3], v[4], xm, ym}; SL X[7]; for (int k = 0; k < 7; k++) X[k] = sl_var(k, B[k]);
      SL dx = sl_sub(X[2], X[0]), dy = sl_sub(X[3], X[1]), l2 = sl_add(sl_sq(dx), sl_sq(dy));
      SL r2 = sl_mul(l2, sl_add(sl_c(0.25), sl_sq(X[4])));
      double sc = max(sl_lb(sl_sub(r2, sl_c(T2)), B), rlo2 > 0 ? sl_lb(sl_sub(sl_c(rlo2), r2), B) : -1e300);
      SL h = sl_c(0.5), mx = sl_mul(h, sl_add(X[0], X[2])), my = sl_mul(h, sl_add(X[1], X[3])), tm = sl_mul(sl_c(-(double)sg), X[4]);
      SL Lx = sl_add(mx, sl_mul(tm, dy)), Ly = sl_sub(my, sl_mul(tm, dx));
      double g;
      switch (goal) {
        case 0: g = sl_lb(Lx, B); break; case 1: g = sl_lb(sl_sub(sl_c(1), Lx), B); break; case 2: g = sl_lb(Ly, B); break; case 3: g = sl_lb(sl_sub(sl_c(1), Ly), B); break;
        case 4: g = sl_lb(sl_sub(Lx, sl_c(hl[0])), B) + 1e-12; break; case 5: g = sl_lb(sl_sub(sl_c(hh[0]), Lx), B) + 1e-12; break;
        case 6: g = sl_lb(sl_sub(Ly, sl_c(hl[1])), B) + 1e-12; break; case 7: g = sl_lb(sl_sub(sl_c(hh[1]), Ly), B) + 1e-12; break;
        default: {
          SL ax = sl_sub(X[0], X[5]), ay = sl_sub(X[1], X[6]), bx = sl_sub(X[2], X[5]), by = sl_sub(X[3], X[6]), t2 = sl_mul(sl_c(-2.0 * sg), X[4]);
          SL f1 = sl_add(sl_add(sl_mul(ax, bx), sl_mul(ay, by)), sl_mul(t2, sl_sub(sl_mul(ax, by), sl_mul(ay, bx))));
          SL ex = sl_sub(Lx, X[5]), ey = sl_sub(Ly, X[6]), d2 = sl_add(sl_sq(ex), sl_sq(ey));
          g = max(sl_lb(f1, B), sl_lb(sl_sub(d2, sl_c(T2)), B));
        }
      }
      return max(sc, g);
    }
    TI dx = ti_sub(v[2], v[0]), dy = ti_sub(v[3], v[1]);
    TI l2 = ti_add(ti_sq(dx), ti_sq(dy)), r2 = ti_mul(l2, ti_add(ti_c(0.25), ti_sq(v[4])));
    double sc = max(r2.l - T2, rlo2 > 0 ? rlo2 - r2.h : -1e300);
    TI mx = ti_mul(ti_c(0.5), ti_add(v[0], v[2])), my = ti_mul(ti_c(0.5), ti_add(v[1], v[3]));
    TI Lx = sg > 0 ? ti_sub(mx, ti_mul(v[4], dy)) : ti_add(mx, ti_mul(v[4], dy));
    TI Ly = sg > 0 ? ti_add(my, ti_mul(v[4], dx)) : ti_sub(my, ti_mul(v[4], dx));
    double g;
    switch (goal) {
      case 0: g = Lx.l; break; case 1: g = 1 - Lx.h; break; case 2: g = Ly.l; break; case 3: g = 1 - Ly.h; break;
      case 4: g = Lx.l - hl[0] + 1e-12; break; case 5: g = hh[0] - Lx.h + 1e-12; break; case 6: g = Ly.l - hl[1] + 1e-12; break; case 7: g = hh[1] - Ly.h + 1e-12; break;
      default:
        if (TIPFORM) {   // sqd(L, Gm) - r^2 = a.b + 2 sigma mu (a x b), a = Gi - Gm, b = Gj - Gm, sigma = -sg (S0010)
          TI ax = ti_sub(v[0], xm), ay = ti_sub(v[1], ym), bx = ti_sub(v[2], xm), by = ti_sub(v[3], ym), tm = ti_mul(ti_c(-2.0 * sg), v[4]);
          TI f1 = ti_add(ti_add(ti_mul(ax, bx), ti_mul(ay, by)), ti_mul(tm, ti_sub(ti_mul(ax, by), ti_mul(ay, bx))));
          TI f2 = ti_add(ti_mul(ax, ti_add(bx, ti_mul(tm, by))), ti_mul(ay, ti_sub(by, ti_mul(tm, bx))));
          TI f3 = ti_add(ti_mul(bx, ti_sub(ax, ti_mul(tm, ay))), ti_mul(by, ti_add(ay, ti_mul(tm, ax))));
          TI d2 = ti_add(ti_sq(ti_sub(Lx, xm)), ti_sq(ti_sub(Ly, ym)));
          g = max(max(f1.l, max(f2.l, f3.l)), d2.l - T2);
        } else { TI d2 = ti_add(ti_sq(ti_sub(Lx, xm)), ti_sq(ti_sub(Ly, ym))); g = max(d2.l - T2, ti_sub(d2, r2).l); }
    }
    return max(sc, g);
  };
  while (!st.empty()) {
    Nd nd = st.back(); st.pop_back();
    if (++nodes > cap) return -1;
    const TI* v = nd.v;
    if (strat) {
      if (score(v) > 0) { leaves++; continue; }
      if (nd.d >= 60) return -1;
      double s0 = score(v); int q = -1; double best = 1e-9, bw = -1; int qw = 0;
      for (int k = 0; k < 5; k++) { double wk = (v[k].h - v[k].l) * (k == 4 ? 0.5 : 1.0); if (wk > bw) { bw = wk; qw = k; }
        if (v[k].h - v[k].l <= 0) continue; double md = 0.5 * (v[k].l + v[k].h); TI a[5], b[5]; for (int z = 0; z < 5; z++) a[z] = b[z] = v[z]; a[k].h = md; b[k].l = md;
        double sa = score(a), sb = score(b), val;
        if (strat == 1) val = 1e-9 + (sa > 0) + (sb > 0) + 1e-3 * min(sa, sb) / (1e-9 + fabs(s0));
        else { double imp = (min(sa, sb) - s0) / (fabs(s0) + 1e-12); val = (sa > 0) + (sb > 0) + 0.5 * max(-1.0, min(1.0, imp)); }
        if (val > best) { best = val; q = k; } }
      if (q < 0) q = qw;
      double md = 0.5 * (v[q].l + v[q].h); Nd a = nd, b = nd; a.v[q].h = md; b.v[q].l = md; a.d = b.d = nd.d + 1; st.push_back(a); st.push_back(b);
      continue;
    }
    bool ok = score(v) > 0;
    if (ok) { leaves++; continue; }
    if (nd.d >= 40) return -1;
    int q = 0; double bw = -1; for (int k = 0; k < 5; k++) { double w = (v[k].h - v[k].l) * (k == 4 ? 0.5 : 1.0); if (w > bw) { bw = w; q = k; } }
    double md = 0.5 * (v[q].l + v[q].h); Nd a = nd, b = nd; a.v[q].h = md; b.v[q].l = md; a.d = b.d = nd.d + 1; st.push_back(a); st.push_back(b);
  }
  return leaves;
}
static thread_local long TIPLEAN_FAIL = 0, TL_IN = 0, TL_REG = 0, TL_SEP = 0;
// S0010 mu-free formulation (option tipmu0): every tip condition is U + mu V > 0 with mu in [mu(r_lo), mu(R)],
// mu(r)^2 l2 = r^2 - l2/4.  Sufficient: (U > 0 & V >= 0) | (U > 0 & U^2 l2 - (T2 - l2/4) V^2 > 0)
// | (V > 0 & (r_lo^2 - l2/4) V^2 - U^2 l2 > 0).  Trees bisect (xi, yi, xj, yj) only.
static long tip_tree_mu0(const TI* B0, int sg, int goal, TI xm, TI ym, const double* hl, const double* hh, double rlo2, long cap, int slope = -1) {
  const int SLP = slope < 0 ? TIPSLOPE : slope;
  // variables: xi, yi, xj, yj, xm, ym (the last two only for separations)
  struct Nd { TI v[6]; int d; }; vector<Nd> st; Nd n0; for (int k = 0; k < 4; k++) n0.v[k] = B0[k]; n0.v[4] = xm; n0.v[5] = ym; n0.d = 0; st.push_back(n0);
  int nv = goal == 8 ? 6 : 4;
  double sig = -(double)sg; long leaves = 0, nodes = 0;
  auto okf = [&](const TI* v) -> bool {
    TI B[7] = {v[0], v[1], v[2], v[3], {0, 0}, v[4], v[5]}; SL X[7]; for (int k = 0; k < 7; k++) X[k] = sl_var(k, B[k]);
    SL dx = sl_sub(X[2], X[0]), dy = sl_sub(X[3], X[1]), l2 = sl_add(sl_sq(dx), sl_sq(dy));
    SL h = sl_c(0.5), mx = sl_mul(h, sl_add(X[0], X[2])), my = sl_mul(h, sl_add(X[1], X[3]));
    SL U, V;
    switch (goal) {
      case 0: U = mx; V = sl_mul(sl_c(sig), dy); break;
      case 1: U = sl_sub(sl_c(1), mx); V = sl_mul(sl_c(-sig), dy); break;
      case 2: U = my; V = sl_mul(sl_c(-sig), dx); break;
      case 3: U = sl_sub(sl_c(1), my); V = sl_mul(sl_c(sig), dx); break;
      case 4: U = sl_sub(mx, sl_c(hl[0])); V = sl_mul(sl_c(sig), dy); break;
      case 5: U = sl_sub(sl_c(hh[0]), mx); V = sl_mul(sl_c(-sig), dy); break;
      case 6: U = sl_sub(my, sl_c(hl[1])); V = sl_mul(sl_c(-sig), dx); break;
      case 7: U = sl_sub(sl_c(hh[1]), my); V = sl_mul(sl_c(sig), dx); break;
      default: { SL ax = sl_sub(X[0], X[5]), ay = sl_sub(X[1], X[6]), bx = sl_sub(X[2], X[5]), by = sl_sub(X[3], X[6]);
        // far: |M - Gm|^2 > 4 T2 - l2/2  (|L - M| = sqrt(r^2 - l2/4) and (R + h)^2 <= 4 T2 - l2/2)
        SL fx = sl_sub(mx, X[5]), fy = sl_sub(my, X[6]);
        SL far = sl_sub(sl_add(sl_sq(fx), sl_sq(fy)), sl_sub(sl_c(4 * T2), sl_mul(sl_c(0.5), l2)));
        if ((SLP ? sl_lb(far, B) : far.v.l) > 0) return true;
        U = sl_add(sl_mul(ax, bx), sl_mul(ay, by)); V = sl_mul(sl_c(2 * sig), sl_sub(sl_mul(ax, by), sl_mul(ay, bx))); }
    }
    auto lb = [&](const SL& e) { return SLP ? sl_lb(e, B) : e.v.l; };
    double u = lb(U), vv = lb(V);
    if (u > 0 && vv >= 0) return true;
    SL q4 = sl_mul(sl_c(0.25), l2);
    if (u > 0 && lb(sl_sub(sl_mul(sl_sq(U), l2), sl_mul(sl_sub(sl_c(T2), q4), sl_sq(V)))) > 0) return true;
    if (vv > 0 && rlo2 > 0 && lb(sl_sub(sl_mul(sl_sub(sl_c(rlo2), q4), sl_sq(V)), sl_mul(sl_sq(U), l2))) > 0) return true;
    return false;
  };
  while (!st.empty()) {
    Nd nd = st.back(); st.pop_back();
    if (++nodes > cap) return -1;
    if (okf(nd.v)) { leaves++; continue; }
    if (nd.d >= 60) return -1;
    int q = 0; double bw = -1; for (int k = 0; k < nv; k++) { double w = nd.v[k].h - nd.v[k].l; if (w > bw) { bw = w; q = k; } }
    double md = 0.5 * (nd.v[q].l + nd.v[q].h); Nd a = nd, b = nd; a.v[q].h = md; b.v[q].l = md; a.d = b.d = nd.d + 1; st.push_back(a); st.push_back(b);
  }
  return leaves;
}
// S0010 histogram of tip-tree sizes (kind 0 inside, 1 region, 2 separation; log2 bins of the leaf count)
static atomic<long> TH_N[3][24], TH_L[3][24];
struct THPrint { ~THPrint() { if (!getenv("TIPHIST")) return; for (int k = 0; k < 3; k++) { fprintf(stderr, "TIPHIST %d", k);
  for (int b = 0; b < 24; b++) if (TH_N[k][b]) fprintf(stderr, " %d:%ld/%ld", b, (long)TH_N[k][b], (long)TH_L[k][b]); fprintf(stderr, "\n"); } } };
static THPrint TH_PRINTER;
static long tip_tree_best0(const TI* B0, int sg, int goal, TI xm, TI ym, const double* hl, const double* hh, double rlo2, long cap);
static long MU0W = 2; static atomic<long> MU0_WIN{0};
struct MU0Print { ~MU0Print() { if (TIPFORM == 3) fprintf(stderr, "MU0WIN %ld\n", (long)MU0_WIN); } };
static MU0Print MU0_PRINTER;
static long tip_tree_best(const TI* B0, int sg, int goal, TI xm, TI ym, const double* hl, const double* hh, double rlo2, long cap) {
  long c = tip_tree_best0(B0, sg, goal, xm, ym, hl, hh, rlo2, cap);
  int k = goal < 4 ? 0 : goal < 8 ? 1 : 2, b = c < 0 ? 23 : min(22, 63 - __builtin_clzll((unsigned long long)max(1L, c)));
  TH_N[k][b]++; TH_L[k][b] += max(0L, c);
  return c;
}
static long tip_tree_best0(const TI* B0, int sg, int goal, TI xm, TI ym, const double* hl, const double* hh, double rlo2, long cap) {
  if (TIPFORM == 2) return tip_tree_mu0(B0, sg, goal, xm, ym, hl, hh, rlo2, cap);
  long b = tip_tree(B0, sg, goal, xm, ym, hl, hh, rlo2, cap, 0);
  if (TIPFORM == 3) {   // S0011: cheaper of the mu tree and the mu-free tree, a mu-free leaf weighted MU0W (two conditions)
    long c = tip_tree_mu0(B0, sg, goal, xm, ym, hl, hh, rlo2, b > 0 ? max(1L, b / MU0W) : cap, 1);
    if (c > 0 && (b < 0 || MU0W * c < b)) { MU0_WIN++; return MU0W * c; }
    return b;
  }
  if (TIPLA) for (int st = 1; st <= 2; st++) { long c = tip_tree(B0, sg, goal, xm, ym, hl, hh, rlo2, b > 0 ? b : cap, st); if (c > 0 && (b < 0 || c < b)) b = c; }
  return b;
}
static long tip_lean_cost(const double (*L)[2], const double (*H)[2], const MWit& w, long* sepc = nullptr) {
  int i = w.ti, j = w.tj; if (i < 0) return w.cost;
  TI B0[5] = {{L[i][0], H[i][0]}, {L[i][1], H[i][1]}, {L[j][0], H[j][0]}, {L[j][1], H[j][1]}, {0, 0}};
  TI dx = ti_sub(B0[2], B0[0]), dy = ti_sub(B0[3], B0[1]); TI l2 = ti_add(ti_sq(dx), ti_sq(dy));
  if (l2.l <= 1e-6) { TIPLEAN_FAIL++; return 100000; }
  double mub = sqrt(max(0.0, T2 / l2.l - 0.25)) * (1 + 1e-9) + 1e-12; B0[4] = {0, mub};
  double rlo2 = MWR_RLO * MWR_RLO;
  if (TIPFORM) B0[4].l = sqrt(max(0.0, rlo2 / l2.h - 0.25)) * (1 - 1e-9);   // mu >= sqrt(r_lo^2 / l2 - 1/4)
  bool ex[P] = {}; ex[i] = ex[j] = true; for (int a = 2; a < w.nown; a++) ex[w.own[a]] = true; for (int a = 0; a < w.nalt; a++) ex[w.alt[a]] = true;
  long tot = 2; const long cap = 20000;   // l2 > 0 and the mu bound
  for (int goal = 0; goal < 8; goal++) {
    if (REGPAD >= 2 && ((goal == 4 && w.lo[0] <= 0) || (goal == 5 && w.hi[0] >= 1) || (goal == 6 && w.lo[1] <= 0) || (goal == 7 && w.hi[1] >= 1))) continue;   // S0011: region side on the side of Q, implied by inside-Q
    long c = tip_tree_best(B0, w.tsg, goal, {0, 0}, {0, 0}, w.lo, w.hi, rlo2, cap);
    if (c < 0 && getenv("TIPDBG")) { static atomic<int> nd{0}; if (nd++ < 5) fprintf(stderr, "TIPFAIL goal %d i %d j %d sg %d box %.9g %.9g %.9g %.9g %.9g %.9g %.9g %.9g reg %.9g %.9g %.9g %.9g\n", goal, i, j, w.tsg,
      B0[0].l, B0[0].h, B0[1].l, B0[1].h, B0[2].l, B0[2].h, B0[3].l, B0[3].h, w.lo[0], w.hi[0], w.lo[1], w.hi[1]); }
    if (c < 0) { TIPLEAN_FAIL++; return 100000; } tot += c; (goal < 4 ? TL_IN : TL_REG) += c; }
  for (int m = 0; m < P; m++) if (!ex[m]) { long c = tip_tree_best(B0, w.tsg, 8, {L[m][0], H[m][0]}, {L[m][1], H[m][1]}, w.lo, w.hi, rlo2, cap);
    if (c < 0 && getenv("TIPDBG")) { static atomic<int> nd{0}; if (nd++ < 5) fprintf(stderr, "TIPFAIL goal 8 m %d i %d j %d sg %d box %.9g %.9g %.9g %.9g %.9g %.9g %.9g %.9g m %.9g %.9g %.9g %.9g\n", m, i, j, w.tsg,
      B0[0].l, B0[0].h, B0[1].l, B0[1].h, B0[2].l, B0[2].h, B0[3].l, B0[3].h, L[m][0], H[m][0], L[m][1], H[m][1]); }
    if (c < 0) { TIPLEAN_FAIL++; return 100000; } tot += c; TL_SEP += c; if (sepc) sepc[m] = c; }
  return tot;
}
// ancestors for witness sharing: box and derived witnesses of an internal node of the certificate tree
struct MAnc { int id; double L[P][2], H[P][2]; vector<MWit> W; };
static uint64_t mwkey(const MWit& w) {
  uint64_t h = 1469598103934665603ull; auto mix = [&](long v) { h ^= (uint64_t)v + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2); };
  mix(w.kind); mix(w.nown); for (int a = 0; a < w.nown; a++) mix(w.own[a]); mix(w.nalt); for (int a = 0; a < w.nalt; a++) mix(w.alt[a]);
  if (w.kind == 0) { mix(w.sd); mix(w.dr); } else if (w.kind == 1) { mix(w.ti); mix(w.tj); mix(w.tsg); } else { mix(llround(w.lo[0] * 1e9)); mix(llround(w.lo[1] * 1e9)); }
  return h;
}
static long mw_cost(const double (*L)[2], const double (*H)[2], const MWit& w) {
  if (w.kind == 0) { int nm = MWRNRP; for (int nr : {1, 2, 3}) if (nr < MWRNRP && MWRNRP % nr == 0 && mside_check(L, H, w, MWR_RLO, nr)) { nm = nr; break; } return (long)nm * (P - 1); }
  if (w.kind == 1) return (TIPLEAN ? tip_lean_cost(L, H, w) : w.cost) + (w.dep == -2 ? 8 * (P - 2) : 0);
  return w.cost;
}
// cost of a witness and its dependency closure in list W (box L, H); with a proved-set, count only new (id, key)
static long mw_closure_cost(const double (*L)[2], const double (*H)[2], const vector<MWit>& W, int q, int id, set<pair<int, uint64_t>>* proved) {
  long c = 0;
  while (q >= 0) {
    if (proved) { if (!proved->insert({id, mwkey(W[q])}).second) break; }
    c += mw_cost(L, H, W[q]); q = W[q].dep;
  }
  return c;
}
static double MWR_MUEPS = 1e-7;
static thread_local set<uint64_t> MBAN; static int TIPDROP = 0;
// S0011 option altsep=S: a separation tree with more than S leaves may be replaced by an alternative disk (the tip
// witness becomes, or grows, a disjunction); MALT maps the key of the derived tip to the added disks (bit mask).
static thread_local map<uint64_t, unsigned> MALT; static int ALTSEP = 0; static int OPTMODE = 0; static int ALTFIRST = 0;
// S0012 option dumpm=FILE dumpn=K: export K audited relaxation leaves (box, witnesses, branching, re-solved duals)
static thread_local string* MREC = nullptr;   // S0013: emission walk, the dump of an M leaf goes to this buffer
static FILE* MDUMPF = nullptr; static int MDUMPN = 0; static atomic<int> MDUMPC{0}; static mutex MDUMPMX; static thread_local bool MDUMP_ON = false;
static thread_local bool MDUMP_BAD = false;   // S0013: a dumped certificate, recomputed as dumped, does not exceed T2
static bool mwr_audit(const Vec& lo, const Vec& hi, MAudit& A, const vector<MAnc>* anc = nullptr, set<pair<int, uint64_t>>* proved = nullptr) {
  double L[P][2], H[P][2];
  for (int k = 0; k < P; k++) for (int c = 0; c < 2; c++) { L[k][c] = lo[2 * k + c]; H[k][c] = hi[2 * k + c]; }
  vector<MWit> W; mwr_derive(L, H, MWR_RLO, W);
  if (MWRFIX) mwr_fixed(lo, hi, W);
  A = MAudit(); A.nwit = W.size();
  vector<uint64_t> bkey(W.size()); for (size_t q = 0; q < W.size(); q++) bkey[q] = mwkey(W[q]);
  vector<char> ban(W.size(), 0); for (size_t q = 0; q < W.size(); q++) if (W[q].kind == 1 && MBAN.count(bkey[q])) ban[q] = 1;
  if (!MALT.empty()) {   // S0011: added alternative disks; a tip that loses its single third disk no longer proves meets
    vector<char> lost(W.size(), 0);
    for (size_t q = 0; q < W.size(); q++) { if (W[q].kind != 1 || ban[q]) continue; auto it = MALT.find(bkey[q]); if (it == MALT.end()) continue;
      MWit& w = W[q]; if (w.nown == 3) { w.alt[0] = w.own[2]; w.nalt = 1; w.nown = 2; lost[q] = 1; }
      for (int m = 0; m < P; m++) if (it->second >> m & 1) { bool have = false; for (int a = 0; a < w.nalt; a++) have |= w.alt[a] == m; if (!have && w.nalt < 4) w.alt[w.nalt++] = m; } }
    for (bool ch = true; ch; ) { ch = false; for (size_t q = 0; q < W.size(); q++) { int d = W[q].dep; if (d >= 0 && (lost[d] || ban[d]) && !ban[q]) { ban[q] = 1; ch = true; } } }
    A.altadd = MALT.size();
  }
  for (auto& w : W) if (w.kind == 1) A.all_tip_pieces += w.cost;
  vector<int> drank(W.size(), -1); int ndis = 0;   // S0011: branching order of the disjunction witnesses
  { vector<int> conv; for (size_t q = 0; q < W.size(); q++) if (W[q].nalt && !ban[q] && ALTFIRST && MALT.count(bkey[q])) { drank[q] = ndis++; }
    for (size_t q = 0; q < W.size(); q++) if (W[q].nalt && !ban[q] && drank[q] < 0) drank[q] = ndis++; }
  vector<char> used(W.size(), 0), relu(W.size(), 0);
  vector<pair<vector<MWit>, vector<MCon>>> certs; vector<vector<int>> certmap;   // final pruned certificates, W2 index -> W index
  vector<vector<int>> certch; vector<int> curch;   // S0012: disjunction choices of each certificate
  // cons with index map W2 -> W
  auto cons = [&](const vector<int>& choice, vector<MWit>& W2, vector<MCon>& C, vector<int>& map) {
    W2.clear(); C.clear(); map.clear();
    for (int k = 0; k < NA; k++) C.push_back({k, -1 - k});
    for (size_t qi = 0; qi < W.size(); qi++) { auto& w = W[qi];
      if (ban[qi]) continue;
      if (w.nalt && drank[qi] >= (int)choice.size()) continue;
      int q = W2.size(); W2.push_back(w); map.push_back(qi);
      for (int a = 0; a < w.nown; a++) C.push_back({w.own[a], q});
      if (w.nalt) C.push_back({w.alt[choice[drank[qi]]], q});
    }
  };
  // dual bound of a weight vector at point x (same linearization as mwr_solve); weights need not sum to 1
  auto dualb = [&](const vector<MWit>& W2, const vector<MCon>& C, const vector<double>& mu, const vector<char>& keep) {
    const vector<double>& x = MWR_X; int nv = x.size(), S = nv - 1; vector<double> gq(nv, 0.0); double qv = 0, Ls = 0;
    for (size_t ci = 0; ci < C.size(); ci++) { if (!keep[ci]) continue; const MCon& c = C[ci]; double m_ = mu[ci]; Ls += m_;
      double px, py; if (c.w < 0) { px = ANCH[-1 - c.w][0]; py = ANCH[-1 - c.w][1]; } else { px = x[N + 2 * c.w]; py = x[N + 2 * c.w + 1]; }
      double dx = px - x[2 * c.k], dy = py - x[2 * c.k + 1]; qv += m_ * (dx * dx + dy * dy);
      gq[2 * c.k] -= 2 * m_ * dx; gq[2 * c.k + 1] -= 2 * m_ * dy; if (c.w >= 0) { gq[N + 2 * c.w] += 2 * m_ * dx; gq[N + 2 * c.w + 1] += 2 * m_ * dy; } }
    double lb = qv; for (int v = 0; v < S; v++) if (MWR_HI[v] - MWR_LO[v] >= 1e-11) lb += min(gq[v] * (MWR_LO[v] - x[v]), gq[v] * (MWR_HI[v] - x[v]));
    return Ls > 0 ? lb / Ls : 0.0;
  };
  auto record = [&](const vector<MWit>& W2in, const vector<MCon>& Cin, const vector<int>& mapin, const vector<double>& muin) {
    A.ncert++; A.contacts += Cin.size();
    // iterative witness pruning: keep witnesses with dual weight >= eps * max, re-solve, accept if still excluded
    vector<int> keepw(W2in.size()); for (size_t q = 0; q < W2in.size(); q++) keepw[q] = q;
    vector<double> mu = muin; vector<MCon> C = Cin; vector<MWit> W2 = W2in; vector<int> idx = keepw;  // idx: W2 index -> W2in index
    for (int round = 0; round < 4; round++) {
      vector<double> ww(W2.size(), 0.0); double mx = 0;
      for (size_t ci = 0; ci < C.size(); ci++) if (C[ci].w >= 0) ww[C[ci].w] += mu[ci];
      for (double v : ww) mx = max(mx, v);
      bool progressed = false;
      for (double eps : {0.3, 0.1, 0.03, 0.01, 0.003, 0.001}) {
        vector<int> sel; for (size_t q = 0; q < W2.size(); q++) if (ww[q] >= eps * mx) sel.push_back(q);
        if (sel.size() == W2.size()) break;
        vector<MWit> W3; vector<MCon> C3; vector<int> m3(W2.size(), -1), idx3;
        for (int k = 0; k < NA; k++) C3.push_back({k, -1 - k});
        for (int q : sel) { m3[q] = W3.size(); W3.push_back(W2[q]); idx3.push_back(idx[q]); }
        for (auto& c : C) if (c.w >= 0 && m3[c.w] >= 0) C3.push_back({c.k, m3[c.w]});
        vector<double> mu3;
        if (mwr_solve(L, H, W3, C3, 0, nullptr, &mu3) > T2) { W2 = W3; C = C3; idx = idx3; mu = mu3; progressed = true; break; }
      }
      if (!progressed) break;
    }
    if (!(mwr_solve(L, H, W2, C, 0, nullptr, &mu) > T2)) { A.pruned_ok = false; W2 = W2in; C = Cin; idx = keepw; mwr_solve(L, H, W2, C, 0, nullptr, &mu); }
    // contact truncation at the final point: drop contacts with weight < tau * max while the bound stays > T2
    double mx = 0; for (double v : mu) mx = max(mx, v);
    vector<char> keep(C.size(), 1); long nk = C.size();
    for (double tau : {1e-1, 3e-2, 1e-2, 3e-3, 1e-3, 1e-4, 1e-5}) {
      vector<char> k2(C.size()); long n2 = 0; for (size_t ci = 0; ci < C.size(); ci++) { k2[ci] = mu[ci] >= tau * mx; n2 += k2[ci]; }
      if (dualb(W2, C, mu, k2) > T2) { keep = k2; nk = n2; break; }
    }
    A.contacts_used += nk;
    for (size_t ci = 0; ci < C.size(); ci++) if (keep[ci] && C[ci].w >= 0) used[mapin[idx[C[ci].w]]] = relu[mapin[idx[C[ci].w]]] = 1;
    vector<int> cm(W2.size()); for (size_t q = 0; q < W2.size(); q++) cm[q] = mapin[idx[q]];
    certs.push_back({W2, C}); certmap.push_back(cm); certch.push_back(curch);
  };
  vector<MWit> W2; vector<MCon> C; vector<int> map; vector<double> mu;
  cons({}, W2, C, map);
  double v0 = mwr_solve(L, H, W2, C, 1, nullptr, &mu);
  int nd = 0; for (size_t q = 0; q < W.size(); q++) if (W[q].nalt && !ban[q]) nd++;
  nd = min(nd, MWRDIS);
  bool ex = false;
  if (v0 > T2) { record(W2, C, map, mu); ex = true; }
  else if (nd > 0) {
    int solves = 0; vector<int> ch; vector<int> ar(ndis, 0); for (size_t q = 0; q < W.size(); q++) if (drank[q] >= 0) ar[drank[q]] = W[q].nalt;
    function<bool(int)> dfs = [&](int lev) -> bool {
      if (lev > 0) {
        if (++solves > MWRSOLVES) return false;
        A.dfs_nodes++;
        cons(ch, W2, C, map); mu.clear();
        if (mwr_solve(L, H, W2, C, 0, nullptr, &mu) > T2) { curch = ch; record(W2, C, map, mu); return true; }
        if (lev == nd) return false;
      }
      for (int a = 0; a < ar[lev]; a++) { ch.push_back(a); bool ok = dfs(lev + 1); ch.pop_back(); if (!ok) return false; }
      return true;
    };
    ex = dfs(0);
  }
  A.excl = ex;
  if (!ex) return false;
  // closure over dependencies
  vector<int> stk; for (size_t q = 0; q < W.size(); q++) if (used[q]) stk.push_back(q);
  while (!stk.empty()) { int q = stk.back(); stk.pop_back(); int d = W[q].dep; if (d >= 0 && !used[d]) { used[d] = 1; stk.push_back(d); } }
  for (size_t q = 0; q < W.size(); q++) if (used[q]) {
    auto& w = W[q];
    if (w.kind == 0) { A.used_side++; A.side_checks += w.cost; int nm = MWRNRP; for (int nr : {1, 2, 3}) if (nr < MWRNRP && MWRNRP % nr == 0 && mside_check(L, H, w, MWR_RLO, nr)) { nm = nr; break; } A.side_min += (long)nm * (P - 1); }
    else if (w.kind == 1) { A.used_tip++; A.tip_pieces += w.cost; if (w.dep == -2) { A.used_seg++; A.seg_checks += 8 * (P - 2); } }
    else if (w.kind == 2) { A.used_fix++; A.fix_checks += w.cost; }
  }
  if (REGPAD) {   // widen every used tip region by f * (width + 0.005), largest f in the list that keeps all certificates
    static const vector<double> F1 = {16.0, 8.0, 4.0, 2.0, 1.0, 0.5, 0.25, 0.1}, F2 = {1e6, 64.0, 32.0, 16.0, 8.0, 4.0, 2.0, 1.0, 0.5, 0.25, 0.1};   // S0011 regq: up to all of Q
    for (double f : (REGPAD >= 2 ? F2 : F1)) {
      auto padw = [&](MWit& w) { for (int z = 0; z < 2; z++) { double pd = f * (w.hi[z] - w.lo[z] + 0.005); w.lo[z] = max(0.0, w.lo[z] - pd); w.hi[z] = min(1.0, w.hi[z] + pd); } };
      bool ok = true; vector<vector<MWit>> nw;
      for (size_t c = 0; c < certs.size() && ok; c++) {
        vector<MWit> W3 = certs[c].first;
        for (size_t q = 0; q < W3.size(); q++) if (W3[q].kind == 1 && relu[certmap[c][q]]) padw(W3[q]);
        if (!(mwr_solve(L, H, W3, certs[c].second, 0) > T2)) ok = false; else nw.push_back(W3);
        if (ok) {   // S0013: the reduced certificate of the S0012 dump (relaxation-used witnesses, padded regions of W)
          vector<MWit> W4; vector<MCon> C4; vector<int> m4(certs[c].first.size(), -1);
          for (size_t q = 0; q < certs[c].first.size(); q++) { int qi = certmap[c][q]; if (!relu[qi]) continue;
            m4[q] = W4.size(); MWit w = certs[c].first[q]; MWit wp = W[qi]; if (wp.kind == 1) padw(wp);
            for (int z = 0; z < 2; z++) { w.lo[z] = wp.lo[z]; w.hi[z] = wp.hi[z]; } W4.push_back(w); }
          for (auto& cc : certs[c].second) { if (cc.w < 0) C4.push_back(cc); else if (m4[cc.w] >= 0) C4.push_back({cc.k, m4[cc.w]}); }
          if (!(mwr_solve(L, H, W4, C4, 1) > T2 + 1e-7)) ok = false;
        }
      }
      if (ok) { for (size_t q = 0; q < W.size(); q++) if (W[q].kind == 1 && relu[q]) padw(W[q]); for (size_t c = 0; c < certs.size(); c++) certs[c].first = nw[c]; A.regpad = f; break; }
    }
  }
  // baseline cost (no sharing, adaptive side pieces)
  { long a0 = TL_IN, a1 = TL_REG, a2 = TL_SEP, a3 = TIPLEAN_FAIL;
    for (size_t q = 0; q < W.size(); q++) if (used[q]) {
      if (REGPAD >= 2 && W[q].kind == 1 && !relu[q]) { W[q].lo[0] = W[q].lo[1] = 0; W[q].hi[0] = W[q].hi[1] = 1; }   // S0011: a tip used only as a meet source needs no region
      if (W[q].kind == 1) { MAudit::TipInfo ti; ti.key = bkey[q]; for (int m = 0; m < P; m++) ti.sep[m] = 0; ti.nalt = W[q].nown == 3 ? 1 : W[q].nalt;
        long c = (TIPLEAN ? tip_lean_cost(L, H, W[q], ti.sep) : W[q].cost) + (W[q].dep == -2 ? 8 * (P - 2) : 0);
        ti.cost = c; A.base_cost += c; A.tipcost.push_back({bkey[q], c}); A.tinfo.push_back(ti); }
      else A.base_cost += mw_cost(L, H, W[q]); }
    A.tl_in = TL_IN - a0; A.tl_reg = TL_REG - a1; A.tl_sep = TL_SEP - a2; A.tl_fail = TIPLEAN_FAIL - a3; }
  if (MDUMP_ON) {   // S0012 export
    string s; char buf[512];
    auto hx = [&](double v) { snprintf(buf, sizeof buf, " %a", v); s += buf; };
    s += "LEAF\nBOX"; for (int v = 0; v < N; v++) { hx(lo[v]); hx(hi[v]); } s += "\nRLO"; hx(MWR_RLO); s += "\nT2"; hx(T2);
    snprintf(buf, sizeof buf, "\nNW %zu\n", W.size()); s += buf;
    for (size_t q = 0; q < W.size(); q++) { const MWit& w = W[q];
      snprintf(buf, sizeof buf, "WIT %zu %d %d %d %d %d %d %d %d %d %d", q, w.kind, (int)ban[q], (int)used[q], (int)relu[q], drank[q], w.nown,
        w.own[0], w.nown > 1 ? w.own[1] : -1, w.nown > 2 ? w.own[2] : -1, w.nalt); s += buf;
      for (int a = 0; a < 4; a++) { snprintf(buf, sizeof buf, " %d", a < w.nalt ? w.alt[a] : -1); s += buf; }
      snprintf(buf, sizeof buf, " %d %d %d %d %d %d", w.dep, w.sd, w.dr, w.ti, w.tj, w.tsg); s += buf;
      hx(w.kl); hx(w.kh); hx(w.lo[0]); hx(w.lo[1]); hx(w.hi[0]); hx(w.hi[1]); s += "\n"; }
    snprintf(buf, sizeof buf, "NC %zu\n", certs.size()); s += buf;
    for (size_t c = 0; c < certs.size(); c++) {
      vector<MWit> W3; vector<MCon> C3; vector<int> m3(certs[c].first.size(), -1), wi;
      for (size_t q = 0; q < certs[c].first.size(); q++) { int qi = certmap[c][q]; if (!relu[qi]) continue;
        m3[q] = W3.size(); MWit w = certs[c].first[q]; for (int z = 0; z < 2; z++) { w.lo[z] = W[qi].lo[z]; w.hi[z] = W[qi].hi[z]; } W3.push_back(w); wi.push_back(qi); }
      for (auto& cc : certs[c].second) { if (cc.w < 0) C3.push_back(cc); else if (m3[cc.w] >= 0) C3.push_back({cc.k, m3[cc.w]}); }
      vector<double> mu; double v = mwr_solve(L, H, W3, C3, 1, nullptr, &mu);
      if (!(v > T2 + 1e-9)) MDUMP_BAD = true;
      snprintf(buf, sizeof buf, "CERT %zu %zu", c, certch[c].size()); s += buf; for (int a : certch[c]) { snprintf(buf, sizeof buf, " %d", a); s += buf; }
      s += "\nLB"; hx(v); snprintf(buf, sizeof buf, "\nCW %zu", wi.size()); s += buf; for (int a : wi) { snprintf(buf, sizeof buf, " %d", a); s += buf; }
      snprintf(buf, sizeof buf, "\nCC %zu", C3.size()); s += buf;
      for (size_t ci = 0; ci < C3.size(); ci++) { snprintf(buf, sizeof buf, " %d %d", C3[ci].k, C3[ci].w); s += buf; hx(ci < mu.size() ? mu[ci] : 0.0); }
      snprintf(buf, sizeof buf, "\nCX %zu", MWR_X.size()); s += buf; for (double x : MWR_X) hx(x); s += "\n";
    }
    s += "END\n";
    if (MREC) *MREC += s; else { lock_guard<mutex> g(MDUMPMX); fputs(s.c_str(), MDUMPF); fflush(MDUMPF); }
  }
  if (anc && proved) {
    // try to inherit every relaxation witness from its outermost (then innermost) ancestor with the same key
    int best = 0; vector<pair<int, int>> src(W.size(), {-1, -1});   // (ancestor index, witness index there)
    for (int mode = 1; mode <= 2 && !best; mode++) {
      vector<pair<int, int>> sr(W.size(), {-1, -1}); bool anym = false;
      for (size_t q = 0; q < W.size(); q++) if (relu[q]) {
        uint64_t key = mwkey(W[q]);
        for (int ai = 0; ai < (int)anc->size(); ai++) {
          int a = mode == 1 ? ai : (int)anc->size() - 1 - ai; const auto& AW = (*anc)[a].W;
          for (size_t z = 0; z < AW.size(); z++) if (mwkey(AW[z]) == key) { sr[q] = {a, (int)z}; break; }
          if (sr[q].first >= 0) break;
        }
        if (sr[q].first >= 0) anym = true;
      }
      if (!anym) break;
      bool ok = true;
      for (size_t c = 0; c < certs.size() && ok; c++) {
        vector<MWit> W3 = certs[c].first;
        for (size_t q = 0; q < W3.size(); q++) { auto s2 = sr[certmap[c][q]]; if (s2.first >= 0) { const MWit& aw = (*anc)[s2.first].W[s2.second]; for (int z = 0; z < 2; z++) { W3[q].lo[z] = aw.lo[z]; W3[q].hi[z] = aw.hi[z]; } } }
        if (!(mwr_solve(L, H, W3, certs[c].second, 0) > T2)) ok = false;
      }
      if (ok) { best = mode; src = sr; }
    }
    if (best == 1) A.sh_outer++; else if (best == 2) A.sh_inner++; else A.sh_none++;
    vector<char> own(W.size(), 0);
    for (size_t q = 0; q < W.size(); q++) if (relu[q]) {
      if (src[q].first >= 0) { const MAnc& an = (*anc)[src[q].first]; A.sh_new += mw_closure_cost(an.L, an.H, an.W, src[q].second, an.id, proved); }
      else { int z = q; while (z >= 0 && !own[z]) { own[z] = 1; z = W[z].dep; } }
    }
    for (size_t q = 0; q < W.size(); q++) if (own[q]) A.own_cost += mw_cost(L, H, W[q]);
  }
  return true;
}

// S0011: total certificate primitives of a leaf (witness checks + kept dual contacts + one per certificate)
static long atot(const MAudit& A) { return A.base_cost + A.contacts_used + A.ncert; }
static int OPTTRY = 8;   // candidates tried per round
// S0011: greedy improvement with two moves, ban a used tip (tipdrop=T) or replace a separation tree with more than
// ALTSEP leaves by an alternative disk (altsep=S); a move is kept when the leaf stays excluded and atot falls.
static bool mwr_audit_opt(const Vec& lo, const Vec& hi, MAudit& A) {
  MBAN.clear(); MALT.clear();
  if (!mwr_audit(lo, hi, A)) { MALT.clear(); return false; }
  for (int round = 0; round < 32; round++) {
    struct Cand { long gain; int type; uint64_t key; int m; };
    vector<Cand> cand;
    for (auto& t : A.tinfo) {
      if (TIPDROP && t.cost > TIPDROP && !MBAN.count(t.key)) cand.push_back({t.cost, 0, t.key, -1});
      if (ALTSEP && t.nalt < 4) for (int m = 0; m < P; m++) if (t.sep[m] > ALTSEP) cand.push_back({t.sep[m], 1, t.key, m});
    }
    if (cand.empty()) break;
    sort(cand.begin(), cand.end(), [](const Cand& a, const Cand& b) { return a.gain > b.gain; });
    bool any = false; int tried = 0;
    for (auto& c : cand) {
      if (++tried > OPTTRY) break;
      if (c.type == 0) MBAN.insert(c.key); else MALT[c.key] |= 1u << c.m;
      MAudit B;
      if (mwr_audit(lo, hi, B) && atot(B) < atot(A)) { B.dropped = A.dropped + (c.type == 0); A = B; any = true; break; }
      if (c.type == 0) MBAN.erase(c.key); else { MALT[c.key] &= ~(1u << c.m); if (!MALT[c.key]) MALT.erase(c.key); }
    }
    if (!any) break;
  }
  if (MREC) {   // S0013: the leaf counts only if its dump is a valid certificate (else the emitter splits the box)
    MAudit B; MDUMP_ON = true; MDUMP_BAD = false; string tmp; string* keep = MREC; MREC = &tmp;
    bool ok = mwr_audit(lo, hi, B); MDUMP_ON = false; MREC = keep;
    if (!ok || MDUMP_BAD) { MBAN.clear(); MALT.clear(); return false; }
    *MREC += tmp;
  }
  else if (MDUMPF && MDUMPC.fetch_add(1) < MDUMPN) { MAudit B; MDUMP_ON = true; mwr_audit(lo, hi, B); MDUMP_ON = false; }
  MBAN.clear(); MALT.clear();
  return true;
}
// S0010 option tipdrop=T: ban used tips whose Lean cost exceeds T (most expensive first) when the leaf is still
// excluded without them and the total witness cost falls.
static bool mwr_audit_drop(const Vec& lo, const Vec& hi, MAudit& A) {
  MBAN.clear();
  if (!mwr_audit(lo, hi, A)) return false;
  for (int round = 0; round < 16; round++) {
    vector<pair<long, uint64_t>> cand; for (auto& tc : A.tipcost) if (tc.second > TIPDROP && !MBAN.count(tc.first)) cand.push_back({tc.second, tc.first});
    if (cand.empty()) break;
    sort(cand.rbegin(), cand.rend());
    bool any = false;
    for (auto& c : cand) {
      MBAN.insert(c.second); MAudit B;
      if (mwr_audit(lo, hi, B) && B.base_cost < A.base_cost) { B.dropped = A.dropped + 1; A = B; any = true; break; }
      MBAN.erase(c.second);
    }
    if (!any) break;
  }
  MBAN.clear();
  return true;
}
