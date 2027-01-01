"""Exact original-integer consistency checks, NOT an infinite-orbit proof."""
import sys
sys.set_int_max_str_digits(0)

def digits(x, w=0):
    a = list(map(int, str(x)[::-1]))
    return a + [0] * max(0, w - len(a))

def state(n):
    L = len(str(n))
    M = L - 1
    a = digits(n // 11, M)
    c = [0]
    nd = []
    assert n % 11 == 0 and len(a) == M
    for i in range(L):
        z = (a[i] if i < M else 0) + (a[i-1] if i else 0) + c[-1]
        c.append(z // 10)
        nd.append(z % 10)
    assert c[-1] == 0 and nd == digits(n)

    h = [a[M-1-i] + c[M-i] - c[M-i+1] for i in range(M)]
    u, d, b = [0], [], [0]
    assert all(0 <= x <= 9 for x in h)
    assert sum(x * 10**i for i, x in enumerate(h)) == int(str(n)[::-1]) // 11
    for i, (x, y) in enumerate(zip(a, h)):
        z = x + y + u[-1]
        u.append(z // 10)
        d.append(z % 10)
        b.append(u[-1] - c[M-i])
        assert d[-1] == a[i]+a[M-1-i]-9*c[M-i]+b[-2]-10*b[-1]

    W = [0]
    for i in range(1, M+1):
        W.append(W[-1] + u[M+1-i] - u[i])
    T = [b[i] + b[M-i] for i in range(M+1)]

    nn = n + int(str(n)[::-1])
    g = len(str(nn)) - L
    ap = digits(nn // 11, M+g)
    assert ap == d + ([b[-1]] if g else [])
    cp, e = [0], [0]
    for i in range(L+g):
        cp.append(((ap[i] if i<M+g else 0)+(ap[i-1] if i else 0)+cp[-1])//10)
    for i in range(L):
        e.append((nd[i]+nd[-1-i]+e[-1])//10)
    p = str(nn) == str(nn)[::-1]
    S = 0
    for i in range(M+1):
        if i:
            S += ap[i-1] - ap[-i]
        assert S == 9*W[i]-T[i]+(g*ap[M-i] if g else 0)
        if p:
            assert S == cp[M+g-i+1]

    for i in range(1,L+1):
        assert cp[i] == e[i]+c[i]+c[L+1-i]-(u[i] if i<=M else 0)-u[i-1]
    if p:
        assert all(x == 0 for x in W)
        if g:
            assert not any(cp) and ap == ap[::-1] and set(ap) <= {0,1}
    return nn, g, W, T, c, u, cp, e

if __name__ == "__main__":
    for n in range(11,300000,11):
        state(n)
    print("PASS", 299999//11, "consecutive multiples of 11")
    for r in range(1,101):
        for lo, hi, sign in [(1210,2090,1),(2090,1210,-1)]:
            n = int(str(hi)*r+str(lo)*r)
            nn,g,W,T,c,u,cp,e = state(n)
            nnn,g1,W1,T1,c1,u1,cp1,e1 = state(nn)
            assert not g and not g1 and nnn == int(str(nnn)[::-1])
            assert W[4*r] == sign*r
            assert all(sign*x >= 0 for x in W) and not any(W1)
            assert sum(c) == r and sum(cp) == 2*r and sum(cp1) == 4*r
            assert all(W[i] == W[len(W)-1-i] for i in range(len(W)))
    print("PASS 200 exact block-family instances, 400 original transitions")
