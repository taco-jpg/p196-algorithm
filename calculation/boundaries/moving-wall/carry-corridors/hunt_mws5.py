#!/usr/bin/env python3
"""Symmetry-reduced + K<=4 Boundary-SCC parallel Base-10 moving-wall hunter (mw_sat5 comoving).

Auto-compiles calculation/boundaries/moving-wall/carry-corridors/mw_sat5.cpp and band_left_cooldown.cpp into
/tmp/p196_mw_bin/ (keeping the git tree clean).

Usage:
  python3 calculation/boundaries/moving-wall/carry-corridors/hunt_mws5.py <lat> <N> <D> <Wcor> <timeout> [rU_list=auto] [bfilter=all] [source=report]

Examples:
  python3 calculation/boundaries/moving-wall/carry-corridors/hunt_mws5.py rec0 52 10 10 6
  python3 calculation/boundaries/moving-wall/carry-corridors/hunt_mws5.py W0 72 0 10 4
  python3 calculation/boundaries/moving-wall/carry-corridors/hunt_mws5.py rec0 104 20 10 4
"""
import glob
from pathlib import Path
import math
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = str(next(p for p in Path(__file__).resolve().parents if (p / "AGENTS.md").is_file() and (p / "lean").is_dir()))
BIN_DIR = os.environ.get("P196_MW_BIN_DIR", "/tmp/p196_mw_bin")


def ensure_binary(stem: str) -> str:
    os.makedirs(BIN_DIR, exist_ok=True)
    src = os.path.join(HERE, f"{stem}.cpp")
    exe = os.path.join(BIN_DIR, stem)
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.run(["g++", "-O3", "-std=c++17", "-o", exe, src], check=True)
    return exe


def compute_bg(b, V, clk):
    n = len(V)
    T = len(clk)
    rows = [list(V)]
    al_l, be_l, hi_l = [], [], []
    for t in range(T):
        x = rows[-1]
        st = next(i for i in range(n) if x[i] != b - 1)
        al = [0] * n
        a = 1 if x[st] >= b else 0
        for k in range(1, n):
            i = (st + k) % n
            al[i] = a
            a = 1 if x[i] + a >= b else 0
        al[st] = a
        be = [0] * n
        h = 1 if x[st] >= b else 0
        be[st] = h
        for k in range(1, n):
            i = (st - k) % n
            h = 1 if x[i] + h >= b else 0
            be[i] = h
        lo = [(x[c] + al[c]) % b for c in range(n)]
        hi = [(x[c] + be[(c + 1) % n]) % b for c in range(n)]
        g = clk[t]
        rows.append([lo[c] + hi[(c - g) % n] for c in range(n)])
        al_l.append(al)
        be_l.append(be)
        hi_l.append(hi)
    return rows, al_l, be_l, hi_l


def band_orbit(b, V0, clk_pat):
    P = len(clk_pat)
    rows = [tuple(V0)]
    cur = tuple(V0)
    for t in range(4000):
        x = cur
        n = len(x)
        st = next(i for i in range(n) if x[i] != b - 1)
        al = [0] * n
        a = 1 if x[st] >= b else 0
        for k in range(1, n):
            i = (st + k) % n
            al[i] = a
            a = 1 if x[i] + a >= b else 0
        al[st] = a
        be = [0] * n
        h = 1 if x[st] >= b else 0
        be[st] = h
        for k in range(1, n):
            i = (st - k) % n
            h = 1 if x[i] + h >= b else 0
            be[i] = h
        lo = [(x[c] + al[c]) % b for c in range(n)]
        hi = [(x[c] + be[(c + 1) % n]) % b for c in range(n)]
        g = clk_pat[t % P]
        cur = tuple(lo[c] + hi[(c - g) % n] for c in range(n))
        if (t + 1) % P == 0 and cur == rows[0]:
            break
        rows.append(cur)
    return rows


def load_lat(name):
    if name == "W0":
        return [5, 18, 4, 8, 1, 15, 4, 0, 5], "1000"
    elif name == "rec0":
        with open(os.path.join(HERE, "lat_b10_p8_0.txt")) as f:
            lines = [l.strip() for l in f if l.strip()]
        return list(map(int, lines[2 + int(lines[0].split()[1])].split())), "10"
    elif name == "rec2":
        with open(os.path.join(HERE, "lat_b10_p8_2.txt")) as f:
            lines = [l.strip() for l in f if l.strip()]
        return list(map(int, lines[2 + int(lines[0].split()[1])].split())), "10"
    raise ValueError(f"Unknown lattice: {name}")


def load_bands(clk_str, source):
    if source == "report":
        bands = []
        cur = False
        rep = os.path.join(
            REPO, "calculation/bands/periodic-bulk-census/main_check/report.out"
        )
        with open(rep) as f:
            for line in f:
                if line.startswith(f"clock {clk_str}:"):
                    cur = True
                elif line.startswith("clock "):
                    cur = False
                elif cur and line.strip().startswith("["):
                    mm = re.match(r"\s*\[([0-9, ]+)\]\s+T\s+(\d+)", line)
                    if mm:
                        bands.append(
                            (int(mm.group(2)), tuple(int(x) for x in mm.group(1).split(",")))
                        )
        return bands
    else:
        bands = []
        pat = os.path.join(
            REPO, f"calculation/bands/periodic-bulk-census/census/b{clk_str}_s*.txt"
        )
        for path in sorted(glob.glob(pat)):
            with open(path) as f:
                for line in f:
                    m = re.search(r"T=(\d+)\s+Trot=(\d+).*V=([0-9,]+)", line)
                    if m and int(m.group(1)) <= 400:
                        bands.append(
                            (int(m.group(1)), tuple(int(x) for x in m.group(3).split(",")))
                        )
        return bands


def band_alive_left(blc_exe, V, clk_str, D):
    vstr = ",".join(map(str, V))
    if D == 0:
        o = subprocess.check_output(
            [blc_exe, "stat", "10", vstr, clk_str, "5", "300000", "1"], text=True
        ).strip()
    else:
        G = 3 if clk_str == "10" else 7
        o = subprocess.check_output(
            [blc_exe, "cool", "10", vstr, clk_str, str(G), "5", "300000", "1", "1"],
            text=True,
        ).strip()
    return not o.split("\t")[-1].startswith("DEAD")


def run_job(job):
    mw5_exe, U_str, V_str, clk_str, N, D, Wcor, timeout, meta = job
    cmd = [
        mw5_exe, "comoving", "10", U_str, V_str, clk_str,
        str(N), str(D), str(Wcor), str(timeout), "minisat",
    ]
    o = subprocess.check_output(cmd, text=True).strip()
    toks = o.split()
    st = toks[1]
    J = [t[2:] for t in toks if t.startswith("J=")]
    tm = [t for t in toks if t.startswith("time=")][0]
    if st == "TIMEOUT":
        cmd2 = cmd[:-1] + ["cadical"]
        o2 = subprocess.check_output(cmd2, text=True).strip()
        toks2 = o2.split()
        if toks2[1] != "TIMEOUT":
            st = toks2[1]
            J = [t[2:] for t in toks2 if t.startswith("J=")]
            tm = [t for t in toks2 if t.startswith("time=")][0] + "(cad)"
    return st, tm, J[0] if J else "", meta


def main():
    if len(sys.argv) < 6:
        print(__doc__)
        sys.exit(2)
    lat_name = sys.argv[1]
    N = int(sys.argv[2])
    D = int(sys.argv[3])
    Wcor = int(sys.argv[4])
    timeout = int(sys.argv[5])
    rU_arg = sys.argv[6] if len(sys.argv) > 6 else "auto"
    bfilter = sys.argv[7] if len(sys.argv) > 7 else "all"
    source = sys.argv[8] if len(sys.argv) > 8 else "report"

    mw5_exe = ensure_binary("mw_sat5")
    blc_exe = ensure_binary("band_left_cooldown")

    U, clk_str = load_lat(lat_name)
    clk_pat = [int(c) for c in clk_str]
    P = len(clk_pat)
    clk = [clk_pat[t % P] for t in range(N)]
    bgU = compute_bg(10, U, clk)
    u = len(U)
    assert all(bgU[0][N][(k + D) % u] == U[k] for k in range(u)), "U phase lock failed!"

    u_val = []
    for rU in range(u):
        ru = 0
        for t in range(N):
            g = clk[t]
            ru = (2 * ru + bgU[1][t][rU] - bgU[2][t][rU] + g * bgU[3][t][(rU - 1) % u]) % 9
        du = sum(bgU[0][N][(rU + k) % u] for k in range(D)) % 9
        u_val.append((ru - du) % 9)
    g1 = math.gcd((1 - pow(2, N, 9)) % 9, 9)

    if rU_arg != "auto":
        rU_list = [int(x) for x in rU_arg.split(",")]
    elif lat_name == "W0":
        rU_list = [1, 2]
    elif lat_name == "rec0":
        rU_list = [0, 4, 5, 9] if D == 0 else [0, 2, 4, 6, 8]
    else:
        rU_list = list(range(0, u, 2))

    bfilter_set = None if bfilter == "all" else set(bfilter.split(";"))
    bands = load_bands(clk_str, source)
    jobs = []
    seen_V = set()
    kept_bands = []
    for _T, V0 in bands:
        vkey = ",".join(map(str, V0))
        if bfilter_set is not None and vkey not in bfilter_set:
            continue
        orb = band_orbit(10, V0, clk_pat)
        v = len(V0)
        Torb = len(orb)
        if not all(orb[N % Torb][(k + D) % v] == orb[0][k] for k in range(v)):
            continue
        if not band_alive_left(blc_exe, V0, clk_str, D):
            continue
        Trot = Torb
        for t in range(P, Torb + 1, P):
            rt = orb[t % Torb]
            if any(rt[k:] + rt[:k] == orb[0] for k in range(v)):
                Trot = t
                break
        taus = list(range(0, Trot, P))
        band_jobs = 0
        for tau in taus:
            Vt = list(orb[tau])
            canon = min(tuple(Vt[k:] + Vt[:k]) for k in range(v))
            if canon in seen_V:
                continue
            seen_V.add(canon)
            bgV = compute_bg(10, Vt, clk)
            v_val = []
            for rV in range(v):
                rv = 0
                for t in range(N):
                    g = clk[t]
                    rv = (2 * rv + bgV[1][t][rV] - bgV[2][t][rV] + g * bgV[3][t][(rV - 1) % v]) % 9
                dv = sum(bgV[0][0][(rV - D + k) % v] for k in range(D)) % 9
                v_val.append((rv - dv) % 9)
            for rU in rU_list:
                U_str = ",".join(map(str, U[rU:] + U[:rU]))
                for rV in range(v):
                    if (u_val[rU] - v_val[rV]) % g1 != 0:
                        continue
                    V_str = ",".join(map(str, Vt[rV:] + Vt[:rV]))
                    jobs.append(
                        (mw5_exe, U_str, V_str, clk_str, N, D, Wcor, timeout, (V0, tau, rU, rV))
                    )
                    band_jobs += 1
        if band_jobs > 0:
            kept_bands.append((V0, band_jobs, Trot))

    print(
        f"=== MWS5 COMOVING {lat_name} (N={N}, D={D}, Wcor={Wcor}, to={timeout}s, "
        f"rU={rU_list}, src={source}): {len(kept_bands)} bands, {len(jobs)} jobs ===",
        flush=True,
    )
    for V0, bj, tr in kept_bands:
        print(f"  band {V0} (Trot={tr}): {bj} jobs", flush=True)
    if timeout == 0:
        return
    t0 = time.time()
    n_sat = n_unsat = n_to = 0
    by_band = {}
    workers = max(1, min(os.cpu_count() or 2, 4))
    with ThreadPoolExecutor(max_workers=workers) as ex:
        for i, (st, tm, J, meta) in enumerate(ex.map(run_job, jobs), 1):
            V0, tau, rU, rV = meta
            by_band.setdefault(V0, [0, 0, 0])
            if st == "SAT":
                n_sat += 1
                by_band[V0][0] += 1
                print(
                    f"!!! JACKPOT SAT !!! {lat_name} N={N} D={D} Wcor={Wcor} {meta} {tm} J={J}",
                    flush=True,
                )
            elif st == "UNSAT":
                n_unsat += 1
                by_band[V0][1] += 1
            else:
                n_to += 1
                by_band[V0][2] += 1
            if i % 10 == 0 or i == len(jobs):
                print(
                    f"  [{i:4d}/{len(jobs)}] ({time.time()-t0:6.1f}s) "
                    f"SAT={n_sat} UNSAT={n_unsat} TO={n_to}",
                    flush=True,
                )
    print(
        f"SUMMARY {lat_name} COMOVING({Wcor}) ({N},{D}): "
        f"SAT={n_sat} UNSAT={n_unsat} TO={n_to} total={len(jobs)} time={time.time()-t0:.1f}s",
        flush=True,
    )
    for b, c in by_band.items():
        print(f"  {b}: SAT={c[0]} UNSAT={c[1]} TO={c[2]}", flush=True)


if __name__ == "__main__":
    main()
