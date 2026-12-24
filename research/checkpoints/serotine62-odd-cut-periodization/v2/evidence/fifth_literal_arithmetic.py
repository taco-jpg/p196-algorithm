"""Exact arithmetic for one supplied twelve-row candidate; no candidate search.

This is computational evidence only.  Lean source is provided separately;
this script does not invoke Lean or establish kernel verification.
"""

import json
from pathlib import Path


STREAMS = {
    "u": [2, 4, 8, 16, 14, 10, 2, 4, 8, 16, 14, 10],
    "w": [11, 4, 8, 16, 14, 9, 0, 0, 0, 7, 15, 5],
    "z": [11, 4, 8, 16, 14, 10, 2, 2, 4, 4, 9, 5],
    "x": [11, 4, 8, 16, 14, 10, 2, 4, 8, 12, 5, 15],
    "b": [0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1],
    "v": [2, 8, 17, 11, 4, 9, 0, 3, 7, 9, 9, 11],
    "k": [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0],
    "n": [6, 11, 3, 12, 5, 11, 3, 11, 2, 10, 1, 2],
    "j": [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
    "m": [5, 10, 9, 0, 6, 0, 8, 0, 8, 10, 1, 10],
}


def at(name, time):
    return STREAMS[name][time % 12]


def high_n(u, v, w, z, x):
    return (v + (w + (z + (x + u // 10) // 10) // 10) // 10) // 10


def two_tail_stationary(high, u, z, x, w, k, zp, xp):
    """Original TwoTailStep, exactly specialized to target crop false."""
    c = u // 10
    d = (u + c) % 10
    a = (w + k) // 10
    b = (z + a) // 10
    e = (x + b) // 10
    return {
        "bounds": all(value <= 18 for value in (u, z, x, w, zp, xp)) and k <= 1,
        "bulk_equation": d + d == (u + e) % 10 + ((x + c) % 10 if high else d),
        "last_equation": xp == (x + b) % 10 + (
            (z + (x + c) // 10) % 10 if high else (x + c) % 10
        ),
        "second_equation": zp == (z + a) % 10 + (
            (w + (z + (x + c) // 10) // 10) % 10
            if high else (z + (x + c) // 10) % 10
        ),
    }


def three_tail_stationary(high, u, v, w, z, x, inlet, wp, zp, xp):
    """Original ThreeTailStep with the unchanged nested TwoTailStep."""
    c = u // 10
    k = (v + inlet) // 10
    hx = (x + c) // 10
    hz = (z + hx) // 10
    nested = two_tail_stationary(high, u, z, x, w, k, zp, xp)
    return {
        "bounds": v <= 18 and inlet <= 1 and wp <= 18,
        **{"two_" + key: value for key, value in nested.items()},
        "third_equation": wp == (w + k) % 10 + (
            (v + (w + hz) // 10) % 10 if high else (w + hz) % 10
        ),
    }


def four_tail_stationary(high, u, n, v, w, z, x, inlet, vp, wp, zp, xp):
    """Original FourTailStep with the unchanged nested ThreeTailStep."""
    c = u // 10
    beta = (n + inlet) // 10
    hx = (x + c) // 10
    hz = (z + hx) // 10
    hv = (w + hz) // 10
    hn = (v + hv) // 10
    nested = three_tail_stationary(high, u, v, w, z, x, beta, wp, zp, xp)
    return {
        "bounds": n <= 18 and inlet <= 1 and vp <= 18,
        **{"three_" + key: value for key, value in nested.items()},
        "fourth_equation": vp == (v + beta) % 10 + (
            (n + hn) % 10 if high else (v + hv) % 10
        ),
    }


def odd_guards(name, time):
    a, ap, app = (at(name, time + shift) for shift in (0, 1, 2))
    odd = time % 2 == 1
    high_trigger = odd and 10 <= a <= 14 and ap == 2 * max(a - 10, 0)
    low_trigger = odd and 4 <= a <= 8 and ap == 2 * a + 2
    high_conclusion = 2 * max(a - 10, 0) + 1 <= app
    low_conclusion = app <= 2 * a + 1
    return {
        "values": [a, ap, app],
        "high_trigger": high_trigger,
        "high_conclusion": high_conclusion,
        "high_guard": not high_trigger or high_conclusion,
        "low_trigger": low_trigger,
        "low_conclusion": low_conclusion,
        "low_guard": not low_trigger or low_conclusion,
    }


def row(time):
    current = {name: at(name, time) for name in STREAMS}
    nxt = {name: at(name, time + 1) for name in STREAMS}
    u, v, w, z, x = (current[name] for name in ("u", "v", "w", "z", "x"))
    n, j, m, k, b = (current[name] for name in ("n", "j", "m", "k", "b"))
    hn = high_n(u, v, w, z, x)
    high = time % 2 == 0
    original_fourth = four_tail_stationary(
        high, u, n, v, w, z, x, j, nxt["v"], nxt["w"], nxt["z"], nxt["x"]
    )
    guards_v = odd_guards("v", time)
    guards_n = odd_guards("n", time)
    fifth_rhs = (n + j) % 10 + (
        (m + (n + hn) // 10) % 10 if high else (n + hn) % 10
    )
    checks = {
        "fourth_state_bounds": v <= 18 and k <= 1,
        "b_quotient": b == (v + k) // 10,
        "fifth_state_bounds": n <= 18 and j <= 1,
        "k_quotient": k == (n + j) // 10,
        "sixth_edge_bound": m <= 18,
        "sixth_inlet_zero_bound": 0 <= 1,
        "j_quotient": j == (m + 0) // 10,
        "original_four_tail_step": all(original_fourth.values()),
        "fifth_stationary_equation": nxt["n"] == fifth_rhs,
        "fourth_high_odd_guard": guards_v["high_guard"],
        "fourth_low_odd_guard": guards_v["low_guard"],
        "fifth_high_odd_guard": guards_n["high_guard"],
        "fifth_low_odd_guard": guards_n["low_guard"],
    }
    return {
        "time": time,
        "next_phase": (time + 1) % 12,
        "next_two_phase": (time + 2) % 12,
        "high_alignment": high,
        "current": current,
        "highN": hn,
        "fifth_rhs": fifth_rhs,
        "fifth_target": nxt["n"],
        "original_four_tail_step_components": original_fourth,
        "fourth_odd_guards": guards_v,
        "fifth_odd_guards": guards_n,
        "checks": checks,
        "all_checks_pass": all(checks.values()),
    }


def main():
    assert all(len(stream) == 12 for stream in STREAMS.values())
    assert all(value >= 0 for stream in STREAMS.values() for value in stream)
    rows = [row(time) for time in range(12)]
    report = {
        "status": "exact_python_arithmetic_only_lean_verification_pending",
        "candidate_count": 1,
        "provenance": "GitHub issue481 comment8043791012; Serotine message1173",
        "physical_realization_asserted": False,
        "lean_invoked": False,
        "streams": STREAMS,
        "all_twelve_rows_pass": all(item["all_checks_pass"] for item in rows),
        "closing_edge_pass": rows[11]["checks"]["original_four_tail_step"]
            and rows[11]["checks"]["fifth_stationary_equation"],
        "closing_odd_guards_pass": all(
            rows[11]["checks"][key]
            for key in ("fourth_high_odd_guard", "fourth_low_odd_guard",
                        "fifth_high_odd_guard", "fifth_low_odd_guard")
        ),
        "rows": rows,
    }
    output = Path(__file__).with_suffix(".json")
    output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "output": str(output),
        "all_twelve_rows_pass": report["all_twelve_rows_pass"],
        "closing_edge_pass": report["closing_edge_pass"],
        "closing_odd_guards_pass": report["closing_odd_guards_pass"],
        "lean_invoked": False,
    }))
    assert report["all_twelve_rows_pass"], "The supplied candidate failed a row."


if __name__ == "__main__":
    main()
