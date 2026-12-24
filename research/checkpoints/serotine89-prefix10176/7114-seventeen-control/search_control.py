#!/usr/bin/env python3
"""Bounded complete-word experiment; no universal mathematical conclusion.
W=7..18, C prefix(3,10,16,18,16), at most four free half entries.
Literal integer verification is separate from the paired-word filter.
No Lean/checker invocation, external access, or open-ended seed census.
"""
from itertools import product
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import time

ROOT = Path(__file__).resolve().parent
PREFIX = (3, 10, 16, 18, 16)
CLOCK = (0, 0, 1, 0, 1, 0, 0, 0)
HEADS = {0: PREFIX, 1: (7, 1, 14), 2: (14, 3, 9),
         3: (5, 8, 13), 4: (10, 17, 6, 17, 17)}
WIDTHS = tuple(range(7, 19))

def normalize(q):
    digits, carries, c = [], [0], 0
    for x in q:
        z = x + c
        digits.append(z % 10)
        c = z // 10
        carries.append(c)
    assert c in (0, 1)
    if c:
        digits.append(c)
    assert digits[-1] != 0
    return [x + y for x, y in zip(digits, reversed(digits))], digits, carries

def word_plan(width):
    q = [None] * width
    for i, x in enumerate(PREFIX):
        for j in (i, width - 1 - i):
            if q[j] is not None and q[j] != x:
                return None
            q[j] = x
    free = [i for i in range((width + 1) // 2) if q[i] is None]
    assert len(free) <= 4
    domains = [tuple(range(0, 19, 2)) if 2*i == width-1
               else tuple(range(19)) for i in free]
    if width % 2 and q[width//2] is not None and q[width//2] % 2:
        return None
    total = 1
    for domain in domains:
        total *= len(domain)
    return q, free, domains, total

def filtered_trajectory(initial):
    q = list(initial)
    pair_rows, emitted_rows = [q], []
    for t, bit in enumerate(CLOCK):
        if t in HEADS and tuple(q[:len(HEADS[t])]) != HEADS[t]:
            return None, "head_" + str(t)
        if t == 5 and q[1] != 9:
            return None, "post_s_second"
        nxt, digits, carries = normalize(q)
        if carries[-1] != bit:
            return None, "clock_" + str(t)
        emitted_rows.append(digits)
        pair_rows.append(nxt)
        q = nxt
    if emitted_rows[-1] != emitted_rows[-1][::-1]:
        return None, "final_not_palindrome"
    return (pair_rows, emitted_rows), None

def realize_digits(q, zero_eleven=True):
    """Finite residue DP over actual decimal digit pairs; no seed scan."""
    width = len(q)
    powers = [pow(10, i, 11) for i in range(width)]
    states = {0: []}
    for i in range(width // 2):
        j = width - 1 - i
        next_states = {}
        for residue in sorted(states):
            for hi in range(max(0, q[i]-9), min(9, q[i])+1):
                lo = q[i] - hi
                if j == width-1 and hi == 0:
                    continue
                r = (residue + lo*powers[i] + hi*powers[j]) % 11
                next_states.setdefault(r, states[residue] + [(i, lo, j, hi)])
        states = next_states
    center_digit, center_contribution = None, 0
    if width % 2:
        assert q[width//2] % 2 == 0
        center_digit = q[width//2] // 2
        center_contribution = center_digit * powers[width//2] % 11
    target = (-center_contribution) % 11
    if zero_eleven and target not in states:
        return None
    residue = target if target in states else min(states)
    digits = [0] * width
    for i, lo, j, hi in states[residue]:
        digits[i], digits[j] = lo, hi
    if center_digit is not None:
        digits[width//2] = center_digit
    assert digits[-1] > 0 and all(0 <= x <= 9 for x in digits)
    assert [x+y for x,y in zip(digits, reversed(digits))] == list(q)
    return digits

def literal_certificate(initial, filtered, seed_digits):
    seed = sum(x * 10**i for i,x in enumerate(seed_digits))
    assert seed % 3 != 0
    rows, n = [], seed
    for t in range(9):
        ds = list(map(int, reversed(str(n))))
        q = [x+y for x,y in zip(ds, reversed(ds))]
        _, _, carries = normalize(q)
        assert q == filtered[0][t]
        if t:
            assert ds == filtered[1][t-1]
        rows.append({"time":t, "value":str(n), "width":len(ds),
                     "digits_lsf":ds, "pairword":q, "carries":carries,
                     "mod3":n%3, "mod11":n%11,
                     "palindrome":str(n) == str(n)[::-1]})
        if t < 8:
            n = n + int(str(n)[::-1])
    assert rows[0]["digits_lsf"] == seed_digits
    assert tuple(rows[t]["carries"][-1] for t in range(8)) == CLOCK
    assert rows[-1]["palindrome"]
    assert all(row["mod3"] != 0 for row in rows)
    for t, head in HEADS.items():
        assert tuple(rows[t]["pairword"][:len(head)]) == head
    assert rows[5]["pairword"][1] == 9
    hits = [row["time"] for row in rows if row["palindrome"]]
    return {"seed":str(seed), "C_pairword":list(initial), "clock":list(CLOCK),
            "first_palindrome_time":min(hits), "final_palindrome":rows[-1]["value"],
            "all_rows_zero_mod11":all(row["mod11"] == 0 for row in rows),
            "all_rows_nonzero_mod3":True, "rows":rows}

def save_json(name, obj):
    path = ROOT / name
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(obj, indent=2) + "\n")
    temporary.replace(path)

def main():
    started = time.monotonic()
    plans = {w: word_plan(w) for w in WIDTHS}
    stats = {"status":"RUNNING", "formal_status":"COMPUTATIONAL_EXPERIMENT_ONLY",
             "script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             "started_utc":datetime.now(timezone.utc).isoformat(),
             "widths":list(WIDTHS), "fixed_prefix":list(PREFIX), "max_free_half_entries":4,
             "declared_domain_size":sum(p[3] for p in plans.values() if p),
             "visited":0, "complete_clock_final_palindrome_candidates":0,
             "rejections":{}, "width_records":[],
             "first_hit_policy":"record actual earliest; require final palindrome at8"}
    assert stats["declared_domain_size"] == 209963
    first_weak, chosen = None, None
    for width in WIDTHS:
        plan = plans[width]
        if plan is None:
            stats["width_records"].append({"width":width,"domain":0,"visited":0,
                "complete":True,"fixed_prefix_inconsistent":True})
            continue
        base, free, domains, total = plan
        record = {"width":width,"domain":total,"visited":0,"complete":False,
                  "free_half_positions":free}
        stats["width_records"].append(record)
        for ordinal, choices in enumerate(product(*domains)):
            q = base.copy()
            for i, x in zip(free, choices):
                q[i] = q[width-1-i] = x
            assert q == q[::-1] and all(0 <= x <= 18 for x in q)
            assert sum(q) % 2 == 0
            stats["visited"] += 1
            record["visited"] += 1
            if (sum(q)//2) % 3 == 0:
                reason = "all_realizations_zero_mod3"
                stats["rejections"][reason] = stats["rejections"].get(reason,0)+1
                continue
            filtered, reason = filtered_trajectory(q)
            if filtered is None:
                stats["rejections"][reason] = stats["rejections"].get(reason,0)+1
                continue
            stats["complete_clock_final_palindrome_candidates"] += 1
            digits = realize_digits(q, True)
            if digits is None:
                if first_weak is None:
                    first_weak = literal_certificate(q, filtered, realize_digits(q, False))
                    first_weak["word_ordinal_at_width"] = ordinal
                    save_json("witness_weak.json", first_weak)
                continue
            chosen = literal_certificate(q, filtered, digits)
            assert chosen["all_rows_zero_mod11"]
            chosen["word_ordinal_at_width"] = ordinal
            record["complete"] = record["visited"] == total
            break
        if chosen is not None:
            break
        record["complete"] = True
        stats["elapsed_seconds"] = time.monotonic() - started
        save_json("search_progress.json", stats)
    if chosen is None:
        chosen = first_weak
    stats["elapsed_seconds"] = time.monotonic() - started
    stats["finished_utc"] = datetime.now(timezone.utc).isoformat()
    if chosen is None:
        stats["status"] = "NO_CONTROL_WITHIN_DECLARED_FINITE_DOMAIN"
        stats["interpretation"] = "No theorem or universal exclusion follows from this finite experiment."
    else:
        stats["status"] = "FOUND_LITERAL_CONTROL"
        stats["seed"] = chosen["seed"]
        stats["first_palindrome_time"] = chosen["first_palindrome_time"]
        stats["all_rows_zero_mod11"] = chosen["all_rows_zero_mod11"]
        chosen["script_sha256"] = stats["script_sha256"]
        chosen["verification_status"] = "LITERAL_PYTHON_CHECKED_NOT_LEAN_ACCEPTED"
        save_json("witness.json", chosen)
    save_json("search_result.json", stats)
    print(json.dumps({k:stats.get(k) for k in ["status","visited","declared_domain_size",
        "complete_clock_final_palindrome_candidates","seed","first_palindrome_time",
        "all_rows_zero_mod11","elapsed_seconds"]}, indent=2))

if __name__ == "__main__":
    main()
