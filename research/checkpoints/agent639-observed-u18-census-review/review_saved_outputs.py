#!/usr/bin/env python3
"""Check already archived census outputs. Never execute either census program."""
from datetime import datetime, timezone
from hashlib import sha1, sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
ARCHIVE = ROOT / "archive"
COMMIT = "dd8919dffa3899454662f5236922288e4ed3e952"
checks = []


def require(condition, label):
    if not condition:
        raise AssertionError(label)
    checks.append(label)


def pin(path):
    data = path.read_bytes()
    return {
        "bytes": len(data),
        "sha256": sha256(data).hexdigest(),
        "git_blob": sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def save(name, value):
    path = ROOT / name
    path.write_text(json.dumps(value, indent=2, ensure_ascii=True) + "\n")
    return {"path": name, **pin(path)}


acquisition = json.loads((ROOT / "ACQUISITION.json").read_text())
require(acquisition["commit"] == COMMIT, "exact archived commit")
for entry in acquisition["files"]:
    actual = pin(ARCHIVE / entry["path"])
    require(all(actual[k] == entry[k] for k in actual), "original bytes: " + entry["path"])

cpp_lines = (ARCHIVE / "census100000.txt").read_text().splitlines()
decimal = json.loads((ARCHIVE / "decimal100000.json").read_text())


def named_line(name):
    found = [line.split()[1:] for line in cpp_lines if line.split()[0] == name]
    require(len(found) == 1, "unique C++ output field: " + name)
    return found[0]


def cpp_total(name):
    tokens = named_line(name)
    require(len(tokens) == 1, "scalar C++ output field: " + name)
    return int(tokens[0])


def histogram(name):
    out = dict(tuple(map(int, token.split(":"))) for token in named_line(name))
    require(set(out) == set(range(19)), "complete C++ histogram: " + name)
    other = {i: int(decimal[name].get(str(i), 0)) for i in range(19)}
    require(out == other, "C++ and Decimal histogram agreement: " + name)
    return out


require(named_line("limit") == ["100000", "inclusive"], "C++ inclusive range")
require(decimal["inclusive_limit"] == 100000, "Decimal inclusive range")
require(cpp_total("final_width") == decimal["final_width"] == 41490, "common final width")
require(cpp_total("palindromes") == decimal["palindromes"] == 0, "common recorded palindrome count")
second = histogram("second_given_11")
third = histogram("third_given_11_7")
require(sum(second.values()) == cpp_total("head11_count") == 1035, "head-11 histogram total")
require(sum(third.values()) == second[7] == 41, "head-11 second-7 histogram total")
records = decimal["records"]
require(len(records) == cpp_total("U18_count") == third[18] == 3, "three U18 records")

cpp_matches = []
for line in cpp_lines:
    if line.startswith("match_t "):
        match = re.fullmatch(r"match_t (\d+) D (\d+),(\d+),(\d+)", line)
        require(match is not None, "C++ match-line syntax")
        values = list(map(int, match.groups()))
        cpp_matches.append((values[0], values[1:]))
require([record["age"] for record in records] == [27306, 28306, 74286], "saved record ages")

details = []
summaries = []
actual_matches = []
phase_count = 0
g_count = 0
low_d_count = 0
for record in records:
    age = record["age"]
    rows = record["rows"]
    require([row["offset"] for row in rows] == list(range(7)), f"seven consecutive saved rows at {age}")
    growth = [b["width"] - a["width"] for a, b in zip(rows, rows[1:])]
    require(growth == record["growth"] == [1, 0, 0, 1, 0, 0], f"saved width clock at {age}")
    phase_count += growth == [1, 0, 0, 1, 0, 0]
    require(rows[0]["prefix_20"][:3] == [11, 7, 18], f"U18 prefix at {age}")
    require(rows[3]["prefix_20"][:2] == [11, 9], f"G prefix at {age}")
    g_count += rows[3]["prefix_20"][:2] == [11, 9]
    require(all(x <= 9 for x in rows[6]["prefix_20"][:3]), f"D first three at {age}")
    low_d_count += all(x <= 9 for x in rows[6]["prefix_20"][:3])
    actual_matches.append((age, rows[6]["prefix_20"][:3]))
    local_rows = []
    for offset, row in enumerate(rows):
        head, tail, pairs = row["head_digits"], row["tail_digits"], row["prefix_20"]
        require(len(head) == len(tail) == 24 and head.isascii() and tail.isascii()
                and head.isdigit() and tail.isdigit() and head[0] != "0",
                f"decimal endpoint blocks {age}+{offset}")
        require(row["width"] > 48 and len(pairs) == 20, f"disjoint endpoint window {age}+{offset}")
        rebuilt = [int(head[i]) + int(tail[-1-i]) for i in range(20)]
        require(pairs == rebuilt, f"paired prefix from saved digits {age}+{offset}")
        first_high = next(i for i, value in enumerate(pairs) if value > 9)
        require(first_high == row["first_gt9"] and pairs[first_high] == row["first_gt9_value"],
                f"first high coefficient in saved endpoint window {age}+{offset}")
        low = [0]
        for value in pairs:
            low.append((value + low[-1]) // 10)
        high = None
        if offset < 6:
            next_row = rows[offset + 1]
            outer_carry = growth[offset]
            if outer_carry == 1:
                require(next_row["head_digits"][0] == "1", f"new leading carry digit {age}+{offset}")
            high = [outer_carry]
            for i, value in enumerate(pairs):
                require((value + low[i]) % 10 == int(next_row["tail_digits"][-1-i]),
                        f"saved low digit equation {age}+{offset} column {i}")
                incoming = int(next_row["head_digits"][outer_carry+i]) + 10 * high[-1] - value
                require(incoming in (0, 1), f"saved reflected carry equation {age}+{offset} column {i}")
                high.append(incoming)
        local_rows.append({
            "age": age + offset, "offset": offset, "width": row["width"],
            "pair_prefix_20": pairs,
            "low_carries_c0_through_c20": low,
            "reflected_carries_cL_through_cLminus20": high,
            "head_digits": head, "tail_digits": tail,
            "first_high_index": first_high, "first_high_value": pairs[first_high],
            "full_row_high_count_recorded_only": row["num_gt9"],
        })
    d = local_rows[6]
    j = d["first_high_index"]
    require(all(c == 0 for c in d["low_carries_c0_through_c20"][:j+1])
            and d["low_carries_c0_through_c20"][j+1] == 1,
            f"D first carry follows first high coefficient at {age}")
    summaries.append({
        "U_age": age, "U_width": rows[0]["width"], "clock": growth,
        "G_first_three": rows[3]["prefix_20"][:3],
        "D_age": age + 6, "D_width": rows[6]["width"],
        "D_first_three": rows[6]["prefix_20"][:3],
        "D_first_high_index": j, "D_first_high_value": d["first_high_value"],
        "D_full_row_high_count_recorded_only": rows[6]["num_gt9"],
    })
    details.append({"U_age": age, "rows": local_rows})

require(actual_matches == cpp_matches, "both saved outputs agree on all ages and D first-three values")
require(phase_count == cpp_total("phase100100_count") == 3, "common phase filter count")
require(g_count == cpp_total("G11_9_count") == 3, "common G filter count")
require(low_d_count == cpp_total("D_first3_small_count") == 3, "common D-first-three filter count")
require([(s["D_first_high_index"], s["D_first_high_value"]) for s in summaries]
        == [(7, 11), (8, 13), (5, 10)], "exact saved D obstruction positions")

detail_pin = save("LOCAL_WINDOW_DETAILS.json", {
    "status": "SAVED_ENDPOINT_WINDOW_CONSISTENCY_ONLY",
    "original_commit": COMMIT,
    "indexing": {
        "pairs": "a_i = d_i + d_(L-1-i), with decimal d_0 the units digit",
        "low_carries": "c_0 = 0; c_(i+1) = (a_i+c_i)//10",
        "reflected_carries": "c_L is the saved width growth; c_(L-1-i) = y_(L-1-i)+10*c_(L-i)-a_i",
        "final_rows": "No next-row block was archived for offset 6; its reflected carries are null.",
    },
    "records": details,
})

review_pin = save("SOURCE_OUTPUT_REVIEW639.json", {
    "status": "SOURCE_REVIEW_AND_SAVED_OUTPUT_CONSISTENCY_PASS",
    "observed_utc": datetime.now(timezone.utc).isoformat(),
    "reviewer": "Serotine639 / actual196_frontier",
    "original_commit": COMMIT,
    "original_prefix": "research/checkpoints/manager599-observed-u18-prefix-census",
    "original_archive": acquisition["source_archive"],
    "authorship": "Concurrent publication under manager599 identity. Neither the current root invocation nor this reviewer produced the archived census runs.",
    "source_review": {
        "cpp": "The least-significant-first decimal digit vector starts at [6,9,1]. Each update reads only the old vector and adds its reflected digits with binary carries. Inclusive counters stop at 100000; six extra updates supply the hit windows.",
        "decimal": "The independent program uses integer Decimal addition to a fixed-point string reversal. Precision 100010 exceeds the maximum width 100009 through age 100006, and Inexact and Rounded are trapped. Both census algorithms were read but not executed by this reviewer.",
        "pair_convention": "Both programs use symmetric digit sums, matching the Foundation column-sum convention on the recorded endpoint windows.",
    },
    "saved_output_agreement": {
        "inclusive_limit": 100000, "final_width": 41490,
        "recorded_palindromes": 0, "head11_count": 1035,
        "head11_second7_count": 41, "U18_count": 3,
        "matching_second_histogram": second, "matching_third_histogram": third,
        "matching_phase_G_and_D_first_three_counts": [phase_count, g_count, low_d_count],
    },
    "first_later_D_obstructions": summaries,
    "data_only_checks": {
        "successful_assertions": len(checks),
        "paired_endpoint_coefficients": 420,
        "saved_adjacent_transitions": 18,
        "low_digit_and_reflected_carry_equations": 720,
        "complete_orbit_recomputations": 0, "census_executions": 0,
        "compiler_calls": 0, "lean_calls": 0,
    },
    "limits": [
        "Computational evidence and saved-output consistency only; no kernel-verified actual196 occurrence or P196 verdict.",
        "The archive contains program sources and outputs, but no original binary pin or process launch/exit receipts. This review does not recreate missing execution custody.",
        "Only Decimal saved the later D coefficients. Their first-high positions are checked from its preserved digit endpoints, not from a second complete orbit run.",
        "The full-row high-coefficient counts remain recorded values; the complete interior decimal rows were not archived.",
        "The associated ObservedU18Prefix.lean.in remains uncompiled source-only; it is separate from the new arbitrary-width family proof.",
    ],
    "inputs": acquisition["files"],
    "review_script": pin(Path(__file__)),
    "local_windows": detail_pin,
})
print(json.dumps({"status": "PASS", "assertions": len(checks), "review": review_pin,
                  "local_windows": detail_pin, "obstructions": summaries}, indent=2))
