#!/usr/bin/env python3
"""Independent integer controls for X07GaugeReturnClosure.md.

No search transducer, SAT solver, symbolic stepper, or external library is used.
The report supplies the all-width proof. These controls check its formulas.
"""

import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def reverse(n):
    return int(str(n)[::-1])


def ordinary_step(n):
    return n + reverse(n)


def palindrome(n):
    return str(n) == str(n)[::-1]


def signed_word(h, q):
    digits = [int(c) for c in str(10**h - q).zfill(h)][::-1]
    require(len(digits) == h, ("complement width", h, q))
    return tuple(a - b for a, b in zip(digits, reversed(digits)))


def guard(h, q):
    return 0 < q < 10**h and q % 9 == 2


def quotient_from_actual_addition(h, q):
    require(guard(h, q), ("input guard", h, q))
    modulus = 10**h - 1
    actual = ordinary_step(modulus * q)
    quotient, remainder = divmod(actual, modulus)
    require(remainder == 0, ("factor lost on guarded input", h, q))
    return quotient


def next_exit(h, start):
    """Only used to validate exact endpoint formulas stated in the report."""
    q = start
    path = [q]
    while True:
        out = quotient_from_actual_addition(h, q)
        require(out > q, ("nonincreasing scalar step", h, q, out))
        path.append(out)
        if out >= 10**h:
            return path, signed_word(h, q), out - 10**h - 1
        q = out


def check_gauges():
    widths = list(range(6, 130)) + [256, 257]
    predecessor_widths = []
    for h in widths:
        H = 10**h
        q = 575 * 10**(h - 3) + 525
        A = int("424" + "9" * (h - 6) + "475")
        require(A + q == H, ("gauge digit string", h))
        require(guard(h, q), ("gauge guard", h))
        require(signed_word(h, q) == (1, 5) + (0,) * (h - 4) + (-5, -1),
                ("gauge signed word", h))
        require(q % 11 == (0 if h % 2 else 5), ("gauge residue", h))
        canonical = 9 * 10**(h - 1) - 52
        require(ordinary_step((H - 1) * q) == ordinary_step((H - 1) * canonical),
                ("same first ordinary integer", h))
        actual = (H - 1) * q
        for phase in range(6):
            require(not palindrome(actual), ("gauge palindrome", h, phase))
            if phase < 5:
                actual = ordinary_step(actual)
        expected = (10**(h + 1) - 1) * 11 * 10**(h - 1)
        require(actual == expected, ("gauge bridge endpoint", h))
        if h % 2 and h >= 9:
            p = 3425 * 10**(h - 4) - 5232
            B = int("6575" + "0" * (h - 8) + "5232")
            require(B + p == H, ("predecessor digit string", h))
            require(guard(h, p) and p % 11 == 0, ("predecessor guard/residue", h))
            require(quotient_from_actual_addition(h, p) == q,
                    ("actual predecessor", h))
            predecessor_widths.append(h)
    p7 = 1243946
    require(guard(7, p7) and p7 % 11 == 0, "width-seven predecessor guard")
    require(quotient_from_actual_addition(7, p7) == 5750525,
            "width-seven actual predecessor")
    return {"gauge_widths": widths, "predecessor_widths": [7] + predecessor_widths}


def check_endpoint_exits():
    common_widths = list(range(4, 130))
    for k in common_widths:
        X = 10**(k - 2)
        path, r, delta = next_exit(k, 11 * X)
        require(path == [11 * X, 11 * X + 99, 22 * X + 88,
                         44 * X + 66, 88 * X + 22, 176 * X - 66],
                ("common endpoint quotient path", k))
        require(r[:2] == (7, 6) and delta == 76 * X - 67,
                ("common next-exit condition", k))

    four_a_widths = [10 + 10 * m for m in range(13)]
    for k in four_a_widths:
        X = 10**(k - 2)
        path, r, delta = next_exit(k, 71 * X - 6)
        require(path == [71 * X - 6, 131 * X + 87], ("T4A quotient path", k))
        require(r[:2] == (4, -9) and delta == 31 * X + 86,
                ("T4A next-exit condition", k))

    four_b_widths = [14 + 22 * m for m in range(7)]
    for k in four_b_widths:
        X = 10**(k - 3)
        path, r, delta = next_exit(k, 221 * X - 12)
        require(path == [221 * X - 12, 431 * X + 966,
                         862 * X + 832, 1724 * X + 564],
                ("T4B quotient path", k))
        require(r[:2] == (7, 3) and delta == 724 * X + 563,
                ("T4B next-exit condition", k))

    # The T11 -> T3/T11 exclusions are already proved in Y13; no rerun here.
    # Only the new parity/residue obstruction to T4A/T4B/T5 is checked here.
    eleven_endpoint_widths = [28, 40, 60, 84, 86, 100, 128]
    for k in eleven_endpoint_widths:
        require(k % 2 == 0, ("T11 endpoint exponent parity", k))
        path, r, delta = next_exit(k, 17039)
        require(all(q % 11 == 0 for q in path), ("T11 scalar residue", k))
        require(signed_word(k, path[-2]) != (1, 5) + (0,) * (k - 4) + (-5, -1),
                ("T11 to even-width T5 obstruction", k))
    return {
        "common_endpoint_exponents": common_widths,
        "T4A_endpoint_exponents": four_a_widths,
        "T4B_endpoint_exponents": four_b_widths,
        "T11_endpoint_exponents_for_new_obstructions_only": eleven_endpoint_widths,
    }


def check_true_bridge_residue_reset():
    h = 9
    original = 993986903
    gauged = 993653903
    require(10**h - original == int("006013097"), "original A word")
    require(10**h - gauged == int("006346097"), "gauged A word")
    require(guard(h, gauged) and gauged % 11 == 0, "gauged T4A source charge")
    require(signed_word(h, original) == signed_word(h, gauged), "T4A gauge equality")
    require(ordinary_step((10**h - 1) * original) ==
            ordinary_step((10**h - 1) * gauged), "T4A identical first integer")
    actual = (10**h - 1) * gauged
    trajectory = [actual]
    for _ in range(4):
        actual = ordinary_step(actual)
        trajectory.append(actual)
    endpoint_quotient = 7099999994
    require(all(not palindrome(n) for n in trajectory), "T4A gauge palindrome")
    require(actual == (10**10 - 1) * endpoint_quotient, "T4A gauge endpoint")
    require(endpoint_quotient % 11 == 10, "actual quotient residue reset")
    return {"source_h": h, "source_q": gauged, "endpoint_h": 10,
            "endpoint_q": endpoint_quotient, "ordinary_integer_trajectory": trajectory}


def main():
    output = {
        "gauge_controls": check_gauges(),
        "new_compatibility_controls": check_endpoint_exits(),
        "actual_bridge_residue_reset": check_true_bridge_residue_reset(),
        "status": "PASS",
        "scope": "Formula controls only. All-width proofs are in the report; no decimal infinite orbit is claimed.",
    }
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
