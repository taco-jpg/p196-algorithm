#!/usr/bin/env python3
"""Independent check of p16_m8_charge.cpp on its representative rows (one row per primitive cycle).

usage: python3 -I p16_m8_charge_check.py REPS.txt [M]

Re-implements the cyclic carry row map from scratch (carries are the least fixed point of the cyclic carry
maps, no anchor cell), re-derives every cycle's temporal period 16k, all cut states (L,H,Y), the exact
integer column equations and the mod-9 / mod-3 charge at every column and every time-16 phase start, and
prints the CHARGE and SUMMARY lines in exactly the format of the C++ program (so the two can be diffed).
Pure Python 3.8+, no packages.
"""
import sys
from collections import defaultdict

PER = 16


def main(path, M):
    def carries(v):
        assert any(x != 9 for x in v)
        a = [0] * M                      # carry into column i from below
        while True:
            n = [(v[(i - 1) % M] + a[(i - 1) % M]) // 10 for i in range(M)]
            if n == a:
                break
            a = n
        d = [0] * M                      # carry into column i from above
        while True:
            n = [(v[(i + 1) % M] + d[(i + 1) % M]) // 10 for i in range(M)]
            if n == d:
                break
            d = n
        return a, d

    def phi(v, g):
        a, d = carries(v)
        e = [(v[i] + a[i]) % 10 for i in range(M)]
        f = [(v[i] + d[i]) % 10 for i in range(M)]
        return [e[i] + (f[(i - 1) % M] if g else f[i]) for i in range(M)], a, d

    def symmetric(r):
        return any(all(r[j] == r[(ax - j) % M] for j in range(M)) for ax in range(M))

    def primitive(r):
        return all(any(r[i] != r[(i + dd) % M] for i in range(M)) for dd in range(1, M) if M % dd == 0)

    reps = []
    for line in open(path):
        w = line.split()
        k = int(w[0][2:])
        row = [int(x) for x in w[1][4:].split(",")]
        q9 = None if w[2] == "q9=-" else int(w[2][3:])
        reps.append((k, row, q9, int(w[3][3:])))

    S = defaultdict(lambda: dict(cycles=0, starts=0, edge=0, edge_bad=0, col_mismatch=0, row_bad=0,
                                 start_disagree=0, zero9=0, nonzero9=0, q9=[0] * 9, q3=[0] * 3))
    for k, row, rec9, rec3 in reps:
        P = PER * k
        d9 = (P % 6 == 0)
        st = S[k]
        st["cycles"] += 1
        lam9 = [pow(2, -t, 9) for t in range(P)]
        lam3 = [pow(2, -t, 3) for t in range(P)]
        rows, A, D = [row], [], []
        for t in range(P):
            nxt, a, d = phi(rows[-1], t & 1)
            rows.append(nxt)
            A.append(a)
            D.append(d)
        assert rows[P] == rows[0], "cycle does not close"
        assert all(rows[PER * j] != rows[0] for j in range(1, k)), "cycle shorter than k laps"
        st["row_bad"] += sum(1 for t in range(P) if not (symmetric(rows[t]) and primitive(rows[t])))
        L = [[A[t][c] for t in range(P)] for c in range(M)]
        H = [[(rows[t][c] + D[t][c]) // 10 for t in range(P)] for c in range(M)]
        Y = [[((rows[t][(c - 1) % M] + D[t][(c - 1) % M]) % 10 if t & 1 else 0) for t in range(P)] for c in range(M)]
        for c in range(M):
            c2 = (c + 1) % M
            for t in range(P):
                x, xn = rows[t][c], rows[t + 1][c]
                st["edge"] += 1
                if not t & 1:
                    bad = xn - 2 * x - L[c][t] - H[c2][t] + 10 * (L[c2][t] + H[c][t]) != 0
                else:
                    bad = (xn - x - L[c][t] - Y[c][t] + 10 * L[c2][t] != 0
                           or Y[c2][t] - x - H[c2][t] + 10 * H[c][t] != 0)
                st["edge_bad"] += bad
        Z = [[L[c][t] - H[c][t] + Y[c][t] for t in range(P)] for c in range(M)]   # Y is 0 at even t
        first9 = first3 = None
        for j in range(k):
            s = PER * j
            q9c = [sum(lam9[(t - s) % P] * Z[c][t] for t in range(P)) % 9 if d9 else None for c in range(M)]
            q3c = [sum(lam3[(t - s) % P] * Z[c][t] for t in range(P)) % 3 for c in range(M)]
            if len(set(q9c)) > 1 or len(set(q3c)) > 1:
                st["col_mismatch"] += 1
            st["starts"] += 1
            if d9:
                st["q9"][q9c[0]] += 1
            st["q3"][q3c[0]] += 1
            if j == 0:
                first9, first3 = q9c[0], q3c[0]
                assert (rec9 if d9 else None) == first9 and rec3 == first3, "charge differs from the C++ dump"
            else:
                if d9 and ((q9c[0] == 0) != (first9 == 0)):
                    st["start_disagree"] += 1
                if (q3c[0] == 0) != (first3 == 0):
                    st["start_disagree"] += 1
        if d9:
            st["zero9" if first9 == 0 else "nonzero9"] += 1

    tot_non9 = tot_9 = und9 = nonz3 = eb = cm = rb = sd = n = 0
    for k in sorted(S):
        st = S[k]
        P = PER * k
        d9 = (P % 6 == 0)
        head = (f"CHARGE M={M} k={k} P={P} cycles={st['cycles']} starts={st['starts']} edge_checks={st['edge']} "
                f"edge_bad={st['edge_bad']} col_mismatch={st['col_mismatch']} row_bad={st['row_bad']} "
                f"start_disagree={st['start_disagree']} ")
        q3 = "q3=[" + ",".join(map(str, st["q3"])) + "]"
        if d9:
            print(head + "q9=[" + ",".join(map(str, st["q9"])) + "] " + q3 +
                  f" cycles_q9_zero={st['zero9']} cycles_q9_nonzero={st['nonzero9']}")
            tot_9 += st["zero9"]
            tot_non9 += st["nonzero9"]
        else:
            print(head + "q9=undefined " + q3 + " cycles_q9_zero=0 cycles_q9_nonzero=0")
            und9 += st["cycles"]
        nonz3 += st["q3"][1] + st["q3"][2]
        eb += st["edge_bad"]
        cm += st["col_mismatch"]
        rb += st["row_bad"]
        sd += st["start_disagree"]
        n += st["cycles"]
    print(f"SUMMARY M={M} primitive_cycles={n} mod9_nonzero={tot_non9} mod9_zero={tot_9} mod9_undefined={und9} "
          f"mod3_nonzero_starts={nonz3} edge_bad={eb} col_mismatch={cm} row_bad={rb} start_disagree={sd}")


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 8)
