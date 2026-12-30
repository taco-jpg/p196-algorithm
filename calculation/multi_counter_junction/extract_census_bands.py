#!/usr/bin/env python3
"""Extract all centre-bearing bands from round13 band_census report.out into mitm_seam batch format."""
import re
import sys


def main():
    if len(sys.argv) < 3 or sys.argv[1] not in ("1000", "10"):
        sys.stderr.write(f"Usage: {sys.argv[0]} (1000|10) OUT_FILE [REPORT_PATH]\n")
        sys.exit(1)
    target_clk = sys.argv[1]
    out_path = sys.argv[2]
    report_path = (
        sys.argv[3]
        if len(sys.argv) > 3
        else "calculation/decimal_frontier/band-centres/width-eight-census-and-erosion/main_check/report.out"
    )
    rows = []
    if target_clk == "10":
        # Include AgentN01's V48 right band (T=8, m=48) first
        v48 = (
            "14,12,7,14,17,3,12,15,4,10,16,3,12,7,14,11,8,10,6,3,13,18,0,10,"
            "16,13,16,5,13,10,1,4,4,8,6,5,11,10,5,12,18,6,11,5,14,2,10,5"
        )
        rows.append(("V48_N01_T8_m48", v48, "10101010"))

    mode = None
    idx = 0
    with open(report_path) as f:
        for line in f:
            if line.startswith("clock 1000:"):
                mode = "1000"
                continue
            if line.startswith("clock 10:"):
                mode = "10"
                continue
            if line.startswith("clock "):
                mode = "other"
                continue
            m = re.match(r"^\s+\[([0-9, ]+)\]\s+T\s+(\d+)\s+", line)
            if m and mode == target_clk:
                w = [int(x.strip()) for x in m.group(1).split(",")]
                T = int(m.group(2))
                w_str = ",".join(map(str, w))
                tag = f"c{target_clk}_{idx:03d}_T{T}_m{len(w)}_{w_str[:12]}"
                clk = target_clk * (T // len(target_clk))
                rows.append((tag, w_str, clk))
                idx += 1

    with open(out_path, "w") as out:
        for tag, w_str, clk in rows:
            out.write(f"{tag} {w_str} {clk}\n")
    print(f"Wrote {len(rows)} clock-{target_clk} bands to {out_path}")


if __name__ == "__main__":
    main()
