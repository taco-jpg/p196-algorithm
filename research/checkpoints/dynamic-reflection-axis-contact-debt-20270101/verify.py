from itertools import product


def step(n):
    ds = list(map(int, str(n)[::-1]))
    m = len(ds)
    q = [ds[i] + ds[-1-i] for i in range(m)]
    c, e = [0], []
    for x in q:
        v = x + c[-1]
        e.append(v % 10)
        c.append(v // 10)
    g = c[-1]
    if g:
        e.append(1)
    out = sum(x * 10**i for i, x in enumerate(e))
    assert out == n + int(str(n)[::-1])
    return q, c, g, [e[i] + e[-1-i] for i in range(len(e))], out


def seed(q):
    assert q == q[::-1] and q[0] > 0
    m = len(q)
    ds = [0] * m
    for i in range(m // 2):
        ds[i] = q[i] // 2
        ds[-1-i] = q[i] - ds[i]
    if m % 2:
        assert q[m // 2] % 2 == 0
        ds[m // 2] = q[m // 2] // 2
    return int(''.join(map(str, ds[::-1])))


def checks(n):
    q, c, g, p, out = step(n)
    m = len(q)
    counts = [0, 0, 0]
    for s in range(1, m):
        A = m-1-s
        D = [c[i]+c[i+s]-1 for i in range(A+2)]
        V = [c[i]-c[i+s] for i in range(A+2)]
        for i in range(A+1):
            if q[i]+q[i+s] == 18:
                assert D[i+1] == (D[i] if q[i] == 9 else 0)
            if q[i] == q[i+s]:
                assert V[i+1] == (V[i] if q[i] == 9 else 0)
        for i in range(g, A+1):
            j = A+g-i
            anti = q[i]+q[i+s] == 18 and q[j]+q[j+s] == 18
            match = q[i] == q[i+s] and q[j] == q[j+s]
            if anti:
                counts[0] += 1
                assert p[i]+p[i+s]-18 == D[i]+D[j]-10*(D[i+1]+D[j+1])
                if g and p[i]+p[i+s] == 18 and p[i] != 9:
                    assert D[i] == D[j] == 0
                if g and p[i] == p[i+s] and p[i] != 9:
                    assert p[i] in (0,18)
                    assert q[i] == q[i-1] == q[i+s] == q[i+s-1] == 9
            if match:
                counts[1] += 1
                assert p[i]-p[i+s] == V[i]-V[j]-10*(V[i+1]-V[j+1])
                if g and p[i] == p[i+s] and p[i] != 9:
                    assert V[i] == V[j] == 0
                if g and p[i]+p[i+s] == 18 and p[i] != 9:
                    assert {p[i],p[i+s]} == {0,18}
                    assert q[i] == q[i-1] == q[i+s] == q[i+s-1] == 9
        strict = [i for i in range(A+1) if q[i] != 9 or q[i+s] != 9]
        for a,b in zip(strict, strict[1:]):
            if 9 in (q[a],q[a+s],q[b],q[b+s]):
                continue
            if abs(q[a]-9) != abs(q[a+s]-9) or abs(q[b]-9) != abs(q[b+s]-9):
                continue
            if (q[a] == q[a+s]) == (q[b] == q[b+s]):
                continue
            for i in range(a+1, b+1 if g else b):
                assert (p[i]-p[i+s]) % 2 == 1
                counts[2] += 1
    return counts


def main():
    counts = [0,0,0]
    words = 0
    for k in range(1,6):
        for h in product((4,8,9,10,14), repeat=k):
            for mid in ((),(4,),(8,),(10,),(14,)):
                q = list(h+mid+h[::-1])
                n = seed(q)
                assert step(n)[0] == q
                counts = [x+y for x,y in zip(counts, checks(n))]
                words += 1
    assert words == 19525 and counts == [117395,166225,27004]
    print('actual symmetric words', words, 'anti/matched/contact checks', counts)
    for h in list(range(1,101))+[500]:
        u = [4,4]+[14,4,4,4]*(h-1)+[14,4,4]
        q = [x for v in u for x in (v,9)][:-1]
        raw,c,g,p,out = step(seed(q))
        assert raw == q and len(q) == 8*h+1 and not g
        assert set(p) <= {8,9,18}
        for j in range(h):
            a,b,s = 8*j,8*j+2,4
            assert q[a]+q[a+s] == 18 and q[b] == q[b+s] == 4
            assert q[a+1] == q[a+s+1] == 9
            assert p[a+1] % 2 != p[a+s+1] % 2
    print('unbounded-family formula checked h=1..100,500')
    for n,t,target in ((252574242,12,44990222209944),(555544545,14,49869844896894)):
        z = n
        for i in range(t):
            assert str(z) != str(z)[::-1]
            z += int(str(z)[::-1])
        assert z == target and str(z) == str(z)[::-1]
        print(n,'first palindrome at step',t,z)


if __name__ == '__main__':
    main()
