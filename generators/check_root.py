"""Independent exact (Fraction) check of the handoff root certificate data (my own code; not a proof)."""
import json, os, sys, time
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sysdef as S

def main():
    t0 = time.time()
    B0 = S.build(); eqs = B0['eqs']; N = S.N
    C = S.load('root_certificate.json')
    m = [Fr(v) for v in C['center']]; d = Fr(C['halfwidth'])
    B = [[Fr(v) for v in row] for row in C['inverse']]
    f = [S.peval(p, m) for p in eqs]
    J = [S.pgrad(p, m) for p in eqs]
    # M0 = I - B J
    BJ = [[sum(B[i][k] * J[k][l] for k in range(N) if J[k][l] != 0) for l in range(N)] for i in range(N)]
    M0rows = [sum(abs((1 if i == l else 0) - BJ[i][l]) for l in range(N)) for i in range(N)]
    # D_kl: sum over quadratic terms of |c|*([i=l]+[j=l]); row sums DS_k = sum_l D_kl
    DS = [sum(2 * abs(c) for mm, c in p.items() if len(mm) == 2) for p in eqs]
    qrows = [M0rows[i] + d * sum(abs(B[i][k]) * DS[k] for k in range(N)) for i in range(N)]
    q = max(qrows)
    eta = max(abs(sum(B[i][k] * f[k] for k in range(N))) for i in range(N))
    print('q =', float(q), ' eta =', float(eta), ' eta + q d < d:', eta + q * d < d, ' max DS', max(DS))
    # injectivity check: || I - J B ||_inf
    JB = [[sum(J[i][k] * B[k][l] for k in range(N) if J[i][k] != 0) for l in range(N)] for i in range(N)]
    qi = max(sum(abs((1 if i == l else 0) - JB[i][l]) for l in range(N)) for i in range(N))
    print('||I - J0 B|| =', float(qi))
    nnz = sum(1 for k in range(N) for l in range(N) if J[k][l] != 0)
    nterms = sum(len(p) for p in eqs)
    print('J0 nnz', nnz, ' total terms', nterms, ' time', time.time() - t0)
    lo = Fr('0.20227588920818008037'); hi = Fr('0.20227588920818008038')
    print('bracket:', lo ** 2 < m[12] - d, m[12] + d < hi ** 2)
    print('centers interior:', all(0 < m[i] - d and m[i] + d < 1 for i in range(12)))
    print('weights 1..20 positive:', all(m[i] - d > 0 for i in range(25, 45)), ' w0 box:', float(m[24] - d), float(m[24] + d))

main()
