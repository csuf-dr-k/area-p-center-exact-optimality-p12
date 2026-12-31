#!/usr/bin/env python3
"""p = 12 port (discovery/port_export.py) of Research/ExactOptimalityP11/discovery/s13_export.py.

S0013: exact replay of engine instruction streams (loc12m commands `skel` and `emit`, option `safe`) and export
as Lean data for the far-field tree checker P12.runN (leaf/parts/T3_ntree.lean).

DISCOVERY TOOLING.  Every check here mirrors a Bool check of the Lean checker in exact rational arithmetic, only to
construct data that will pass; the verification is the Lean kernel check `runT ... = true` (decide +kernel).

A stream is the text of one unit: a skeleton (`ROOT`, instructions, `END`; frontier leaves `X j`) or one task
(`TASK id`, `ROOT`, instructions, `ENDTASK ...`).  Instructions (values in C99 hex floats):
  A k j v | C f j v px py | N k | W px py | P x1 y1 x2 y2 x3 y3 | E f | Y | Y2 | O | Z j | S q m | X j
  M  followed by an S0012 relaxation-leaf dump (LEAF ... END), exported with discovery/s12_export.py
Own code (2026-12-12).
"""
import json, math, os, sys, time
from fractions import Fraction as Fr
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import s12_export12 as X   # noqa: E402

THq = X.THq
SN = 625 * 2 ** 64
HN = 625 * 2 ** 63
TN = 409155354 * SN ** 2
TD = 10 ** 10
ANCHN = [(0, 0), (0, SN), (SN, 0), (SN, SN), (5805 * 2 ** 60, SN), (4195 * 2 ** 60, 0), (SN, 5805 * 2 ** 60),
         (6483 * 2 ** 60, 3517 * 2 ** 60), (0, 4195 * 2 ** 60), (3517 * 2 ** 60, 6483 * 2 ** 60)]   # P12.anchorN
assert all(Fr(a, SN) == q[0] and Fr(b, SN) == q[1] for (a, b), q in zip(ANCHN, X.ANCQ))


class Bad(Exception):
    pass


def hx(s):
    return Fr(float.fromhex(s))


def grid(x, mode):
    """Scaled natural for the exact value x: exact if on the 1/SN grid, else rounded ('dn', 'up', 'nr')."""
    y = x * SN
    if y.denominator == 1:
        return int(y)
    if mode == 'dn':
        return math.floor(y)
    if mode == 'up':
        return math.ceil(y)
    return round(y)


def nX(B, k): return B[2 * k]
def nY(B, k): return B[2 * k + 1]
def tsub(a, b): return a - b if a > b else 0
def gapN(I, J): return max(tsub(J[0], I[1]), tsub(I[0], J[1]))
def adN(a, b): return abs(a - b)
def bsepN(X_, Y_, MX, MY): return TN < TD * (gapN(X_, MX) ** 2 + gapN(Y_, MY) ** 2)


def setq(B, q, p):
    C = list(B)
    C[q] = p
    return C


def conOKN(B, f, ax, ay, j, v):
    if j == 0:
        return v <= ax and TN <= TD * ((ax - v) ** 2 + gapN((ay, ay), nY(B, f)) ** 2)
    if j == 1:
        return ax <= v and TN <= TD * ((v - ax) ** 2 + gapN((ay, ay), nY(B, f)) ** 2)
    if j == 2:
        return v <= ay and TN <= TD * ((ay - v) ** 2 + gapN((ax, ax), nX(B, f)) ** 2)
    return ay <= v and TN <= TD * ((v - ay) ** 2 + gapN((ax, ax), nX(B, f)) ** 2)


def conSetN(B, f, j, v):
    x, y = nX(B, f), nY(B, f)
    if j == 0:
        return setq(B, 2 * f, (max(x[0], v), x[1]))
    if j == 1:
        return setq(B, 2 * f, (x[0], min(x[1], v)))
    if j == 2:
        return setq(B, 2 * f + 1, (max(y[0], v), y[1]))
    return setq(B, 2 * f + 1, (y[0], min(y[1], v)))


def inQN(px, py): return 0 <= px <= SN and 0 <= py <= SN


def fixOKN(B, px, py, f):
    return inQN(px, py) and all(m == f or bsepN((px, px), (py, py), nX(B, m), nY(B, m)) for m in range(12))


def farOKN(B, k):
    if k >= 10:
        return False
    a = ANCHN[k]
    return bsepN((a[0], a[0]), (a[1], a[1]), nX(B, k), nY(B, k))


def uncOKN(B, px, py):
    return inQN(px, py) and all(bsepN((px, px), (py, py), nX(B, m), nY(B, m)) for m in range(12))


def pfarN(B, px, py):
    return inQN(px, py) and all(m >= 10 or bsepN((px, px), (py, py), nX(B, m), nY(B, m)) for m in range(12))


def psepN(x1, y1, x2, y2): return 4 * TN < TD * (adN(x1, x2) ** 2 + adN(y1, y2) ** 2)


def pigOKN(B, x1, y1, x2, y2, x3, y3):
    return (pfarN(B, x1, y1) and pfarN(B, x2, y2) and pfarN(B, x3, y3) and psepN(x1, y1, x2, y2)
            and psepN(x1, y1, x3, y3) and psepN(x2, y2, x3, y3))


def empOKN(B, f): return nX(B, f)[1] < nX(B, f)[0] or nY(B, f)[1] < nY(B, f)[0]
def kyOKN(B): return nX(B, 10)[1] < nY(B, 10)[0]
def ksOKN(B): return SN < nX(B, 10)[0] + nY(B, 10)[0]
def dmaxIN(I): return max(adN(I[0], HN) ** 2, adN(I[1], HN) ** 2)


def ordOKN(B):
    return dmaxIN(nX(B, 10)) + dmaxIN(nY(B, 10)) < gapN(nX(B, 11), (HN, HN)) ** 2 + gapN(nY(B, 11), (HN, HN)) ** 2


def nboxLE(A, B):
    return len(A) == len(B) and all(b[0] <= a[0] and a[1] <= b[1] for a, b in zip(A, B))


def rcLoN(a, l): return l == 0 or (l <= a and TN <= TD * (a - l) ** 2)
def rcHiN(a, h): return SN <= h or (a <= h and TN <= TD * (h - a) ** 2)


def rootOKN(B):
    if len(B) != 24:
        return False
    for k in range(12):
        x, y = nX(B, k), nY(B, k)
        if k < 10:
            a = ANCHN[k]
            if not (rcLoN(a[0], x[0]) and rcHiN(a[0], x[1]) and rcLoN(a[1], y[0]) and rcHiN(a[1], y[1])):
                return False
        elif k == 10:
            if not (x[0] == 0 and SN <= x[1] and y[0] == 0 and HN <= y[1]):
                return False
        elif not (x[0] == 0 and SN <= x[1] and y[0] == 0 and SN <= y[1]):
            return False
    return True


ACCN = None


def load_acc(path):
    """ACCN: the scaled acceptance boxes (Lean ACC, list index j = instruction `acc j`; discovery/acc12.py)."""
    global ACCN
    ACCN = [[tuple(p) for p in r['box']] for r in json.load(open(path))]


def toQB(B):
    return [(Fr(a, SN), Fr(b, SN)) for a, b in B]


def readboxN(t, stats):
    v = [hx(x) for x in t]
    B = []
    for i in range(24):
        lo, hi = grid(v[2 * i], 'dn'), grid(v[2 * i + 1], 'up')
        if Fr(lo, SN) != v[2 * i] or Fr(hi, SN) != v[2 * i + 1]:
            stats['round_box'] += 1
        B.append((lo, hi))
    return B


# --------------------------------------------------------------------------------------------- replay
def replay(lines, root=None):
    """Exact replay of one unit in scaled naturals (the semantics of P12.runN).  Returns dict(root, ins, mleaves,
    fronts, stats); `reg` indices: M leaves first (0..), frontier boxes after them (the caller adds the offset).
    `root`, if given, replaces the stream's ROOT box (a frontier box as replayed by the skeleton)."""
    st = {'round_box': 0, 'round_v': 0, 'round_pt': 0, 'mbox_diff': 0}
    ins, mleaves, fronts = [], [], []
    stk = []
    R0 = None
    i = 0

    def V(sx, mode):
        x = hx(sx)
        g = grid(x, mode)
        if Fr(g, SN) != x:
            st['round_v' if mode != 'nr' else 'round_pt'] += 1
        return g
    while i < len(lines):
        t = lines[i].split()
        i += 1
        if not t:
            continue
        k = t[0]
        if k in ('TASK', 'ENDTASK', 'END'):
            continue
        if k == 'ROOT':
            R0 = root if root is not None else readboxN(t[1:], st)
            stk = [R0]
            continue
        if k in ('FAILNODE', 'CAPPED') or k.startswith('UNSUPPORTED'):
            raise Bad(k)
        if not stk:
            raise Bad('stack empty at %s' % k)
        B = stk[-1]
        if k == 'A':
            kk, j = int(t[1]), int(t[2])
            v = V(t[3], 'dn' if j in (0, 2) else 'up')
            a = ANCHN[kk] if kk < 10 else None
            if not (kk < 10 and conOKN(B, kk, a[0], a[1], j, v)):
                raise Bad('A %s' % t[1:])
            stk[-1] = conSetN(B, kk, j, v)
            ins.append(('anc', kk, j, v))
        elif k == 'C':
            f, j = int(t[1]), int(t[2])
            v = V(t[3], 'dn' if j in (0, 2) else 'up')
            px, py = V(t[4], 'nr'), V(t[5], 'nr')
            if not fixOKN(B, px, py, f):
                raise Bad('C fix %s' % t[1:])
            if not conOKN(B, f, px, py, j, v):
                raise Bad('C con %s' % t[1:])
            stk[-1] = conSetN(B, f, j, v)
            ins.append(('own', f, j, v, px, py))
        elif k == 'N':
            kk = int(t[1])
            if not farOKN(B, kk):
                raise Bad('N')
            stk.pop()
            ins.append(('far', kk))
        elif k == 'W':
            px, py = V(t[1], 'nr'), V(t[2], 'nr')
            if not uncOKN(B, px, py):
                raise Bad('W')
            stk.pop()
            ins.append(('unc', px, py))
        elif k == 'P':
            v = [V(x, 'nr') for x in t[1:7]]
            if not pigOKN(B, *v):
                raise Bad('P')
            stk.pop()
            ins.append(('pig',) + tuple(v))
        elif k == 'E':
            f = int(t[1])
            if not empOKN(B, f):
                raise Bad('E')
            stk.pop()
            ins.append(('emp', f))
        elif k == 'Y':
            if not kyOKN(B):
                raise Bad('Y')
            stk.pop()
            ins.append(('ky',))
        elif k == 'Y2':
            if not ksOKN(B):
                raise Bad('Y2')
            stk.pop()
            ins.append(('ks',))
        elif k == 'O':
            if not ordOKN(B):
                raise Bad('O')
            stk.pop()
            ins.append(('ord',))
        elif k == 'Z':
            j = int(t[1])
            if not (0 <= j < len(ACCN) and nboxLE(B, ACCN[j])):
                raise Bad('Z %d' % j)
            stk.pop()
            ins.append(('acc', j))
        elif k == 'S':
            q = int(t[1])
            m = V(t[2], 'nr')
            stk.pop()
            stk.append(setq(B, q, (m, B[q][1])))   # upper part (processed second)
            stk.append(setq(B, q, (B[q][0], m)))   # lower part on top
            ins.append(('split', q, m))
        elif k == 'M':
            d = []
            while True:
                if i >= len(lines):
                    raise Bad('M dump truncated')
                d.append(lines[i])
                i += 1
                if lines[i - 1].split()[:1] == ['END']:
                    break
            if X.parse(d)[0]['box'] != toQB(B):
                st['mbox_diff'] += 1
            stk.pop()
            ins.append(('reg', len(mleaves)))
            mleaves.append((B, d))
        elif k == 'X':
            j = int(t[1])
            stk.pop()
            ins.append(('front', j))
            fronts.append((j, B))
        else:
            raise Bad('unknown %s' % k)
    if stk:
        raise Bad('stack not empty at end (%d)' % len(stk))
    if R0 is None:
        raise Bad('no root')
    return dict(root=R0, ins=ins, mleaves=mleaves, fronts=fronts, stats=st)


def export_m(arg):
    B, dumplines = arg
    L = X.parse(dumplines)[0]
    L['box'] = toQB(B)    # the exact box of the Lean checker
    try:
        Bq, steps, tree, st = X.export_leaf(L)
    except X.Fail as e:
        return None, str(e)
    return (B, steps, tree, st), None


# --------------------------------------------------------------------------------------------- Lean output
lq = X.lq


def lboxN(B):
    return '[%s]' % ', '.join('(%d, %d)' % p for p in B)


def lins(I, front_off):
    k = I[0]
    if k == 'anc':
        return '.anc %d %d %d' % I[1:]
    if k == 'own':
        return '.own %d %d %d %d %d' % I[1:]
    if k == 'far':
        return '.far %d' % I[1]
    if k == 'unc':
        return '.unc %d %d' % I[1:]
    if k == 'pig':
        return '.pig %d %d %d %d %d %d' % I[1:]
    if k == 'emp':
        return '.emp %d' % I[1]
    if k in ('ky', 'ks', 'ord'):
        return '.' + k
    if k == 'acc':
        return '.acc %d' % I[1]
    if k == 'split':
        return '.split %d %d' % I[1:]
    if k == 'reg':
        return '.reg %d' % I[1]
    if k == 'front':
        return '.reg %d' % (front_off + I[1])
    raise ValueError(k)


def forall_chain(names):
    s = 'List.forall_mem_nil _'
    for n in reversed(names):
        s = 'List.forall_mem_cons.2 ⟨%s,\n    %s⟩' % (n, s)
    return s


def mleaf_lean(nm, B, steps, tree, profile=False):
    body = X.lcert(tree)
    for stp in reversed(steps):
        body = 'Cert.step (%s) (%s)' % (X.lstep(stp), body)
    return ('def %sB : List (ℕ × ℕ) := %s\n\ndef %sC : Cert :=\n  %s\n\n'
            'set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n%stheorem %s_good : FGoodN NGoal %sB :=\n'
            '  fgoodN_of_leaf NGoal %sB %sC (by decide +kernel)\n\n'
            % (nm, lboxN(B), nm, body, 'set_option profiler true in\n' if profile else '', nm, nm, nm, nm))


def regs_lean(U, regs, goods, group=64):
    out, gnames = [], []
    for g in range(0, len(regs), group):
        gn = '%s_rg%d' % (U, g // group)
        out.append('def %s : List (List (ℕ × ℕ)) := [%s]\n\n' % (gn, ', '.join(regs[g:g + group])))
        out.append('theorem %s_good : ∀ R ∈ %s, FGoodN NGoal R :=\n  %s\n\n' % (gn, gn, forall_chain(goods[g:g + group])))
        gnames.append(gn)
    if gnames:
        out.append('def %s_regs : List (List (ℕ × ℕ)) := %s\n\n' % (U, ' ++ ('.join(gnames) + ')' * (len(gnames) - 1)))
        pf = '%s_good' % gnames[-1]
        for gn in reversed(gnames[:-1]):
            pf = 'List.forall_mem_append.2 ⟨%s_good, %s⟩' % (gn, pf)
        out.append('theorem %s_regs_good : ∀ R ∈ %s_regs, FGoodN NGoal R :=\n  %s\n\n' % (U, U, pf))
    else:
        out.append('def %s_regs : List (List (ℕ × ℕ)) := []\n\n' % U)
        out.append('theorem %s_regs_good : ∀ R ∈ %s_regs, FGoodN NGoal R := List.forall_mem_nil _\n\n' % (U, U))
    return ''.join(out)


def stream_lean(U, R, nM, rootname, chunk=400, profile=False):
    out = []
    ins = [lins(I, nM) for I in R['ins']]
    cn = []
    for c in range(0, max(1, len(ins)), chunk):
        n = '%s_i%d' % (U, c // chunk)
        out.append('def %s : List NIns := [\n  %s]\n\n' % (n, ',\n  '.join(ins[c:c + chunk])))
        cn.append(n)
    out.append('def %s_ins : List NIns := %s\n\n' % (U, ' ++ ('.join(cn) + ')' * (len(cn) - 1)))
    out.append('set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n%stheorem %s_ok : runN ACC %s_regs '
               '%s_ins [%s] = true := by\n  decide +kernel\n\n'
               % ('set_option profiler true in\n' if profile else '', U, U, U, rootname))
    out.append('theorem %s_good : FGoodN NGoal %s :=\n  runN_root NGoal ACC acc_goal %s_regs %s_regs_good '
               '%s_ins %s %s_ok\n\n' % (U, rootname, U, U, U, rootname, U))
    return ''.join(out)


def counts(R):
    c = {}
    for I in R['ins']:
        c[I[0]] = c.get(I[0], 0) + 1
    return c


def main():
    a = sys.argv[1:]
    load_acc(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'runs/acc/acc12.json'))
    if a[0] == 'test':   # s13_export.py test STREAM OUT.lean NAME [--profile] [--nproc N]
        stream, outf, U = a[1], a[2], a[3]
        profile = '--profile' in a
        nproc = int(a[a.index('--nproc') + 1]) if '--nproc' in a else 8
        t0 = time.time()
        R = replay(open(stream).read().splitlines())
        t1 = time.time()
        print('replay ok: %d instructions %s, %d M leaves, %d frontier, stats %s, %.1fs' % (
            len(R['ins']), json.dumps(counts(R)), len(R['mleaves']), len(R['fronts']), R['stats'], t1 - t0))
        with Pool(nproc) as pool:
            res = pool.map(export_m, R['mleaves'])
        fails = [(n, e) for n, (r, e) in enumerate(res) if r is None]
        print('M export: %d ok, %d fail %s, %.1fs' % (len(res) - len(fails), len(fails), fails[:5], time.time() - t1))
        if fails:
            sys.exit(2)
        mex = [r for r, e in res]
        imp = a[a.index('--import') + 1] if '--import' in a else 'P12Cert.Base'
        txt = [('import %s\n\n/-! p = 12 test unit (generated by discovery/s13_export12.py). -/\n\nnamespace P12\n\n' % imp) +
               'abbrev Lf : STree := STree.leaf\nabbrev Nd : ℕ → STree → STree → STree := STree.node\n\n']
        names = []
        for n, (B, steps, tree, st) in enumerate(mex):
            nm = '%sm%d' % (U, n)
            txt.append(mleaf_lean(nm, B, steps, tree, profile))
            names.append(nm)
        txt.append(regs_lean(U, ['%sB' % n for n in names], ['%s_good' % n for n in names]))
        txt.append('def %s_root : List (ℕ × ℕ) := %s\n\n' % (U, lboxN(R['root'])))
        txt.append(stream_lean(U, R, len(names), '%s_root' % U, profile=profile))
        txt.append('#print axioms %s_good\n\nend P12\n' % U)
        open(outf, 'w').write(''.join(txt))
        print('wrote', outf, sum(map(len, txt)), 'bytes')


if __name__ == '__main__':
    main()
