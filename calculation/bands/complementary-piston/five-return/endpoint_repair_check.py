#!/usr/bin/env python3
"""Bounded symbolic repair check for the new T4A/T4B endpoints.

The polynomial arithmetic and template reversal are imported from the existing
N29 checker. Decimal block normalization is adapted from the private
P196_Continuation_2026-12-21 quotient_dynamics/symbolic_driver.py checkpoint.
This checks candidate bridge identities, not finite survival horizons.
"""

import argparse
import importlib.util
import json
from fractions import Fraction
from math import isqrt, lcm
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def decimal_denominator_exponent(n):
    twos = fives = 0
    while n % 2 == 0:
        n //= 2
        twos += 1
    while n % 5 == 0:
        n //= 5
        fives += 1
    require(n == 1, "nondecimal rational coefficient")
    return max(twos, fives)


def decimal_template(P, gc):
    """Exact ordinary decimal expansion for every r >= returned threshold."""
    degree = max(P)
    require(degree == 2 and P[degree] > 0, "expected positive quadratic")
    require(P.get(0, Fraction()).denominator == 1, "nonintegral constant")
    shift = max((decimal_denominator_exponent(c.denominator) + i - 1) // i
                for i, c in P.items() if i)
    coefficients = [int(P.get(i, 0) * 10**(shift * i)) for i in range(degree + 1)]
    blocks = []
    threshold = shift + 1
    for i in range(degree):
        coefficient = coefficients[i]
        if coefficient < 0:
            n = -coefficient - 1
            word = str(n) if n else ""
            word = "".join(str(9 - int(c)) for c in word)
            repeated = "9"
            coefficients[i + 1] -= 1
        else:
            word = str(coefficient) if coefficient else ""
            repeated = "0"
        threshold = max(threshold, shift + len(word) + 1)
        blocks.append([{"rep": repeated, "a": 1, "c": -shift - len(word)}]
                      + ([{"lit": word}] if word else []))
    require(coefficients[degree] >= 0, "invalid leading coefficient")
    template = ([{"lit": str(coefficients[degree])}] if coefficients[degree] else [])
    template += sum(reversed(blocks), [])
    require(gc.pvalue(template) == P, "decimal template polynomial mismatch")
    gc.validate_counts(template, threshold)
    return template, threshold


def power_ten_exponent(z):
    if z <= 0:
        return None
    numerator, denominator = z.numerator, z.denominator
    up = down = 0
    while numerator > 1 and numerator % 10 == 0:
        numerator //= 10
        up += 1
    while denominator > 1 and denominator % 10 == 0:
        denominator //= 10
        down += 1
    return up - down if numerator == denominator == 1 else None


def affine_repunit_shifts(P):
    """Every integer j with (10**j X - 1) dividing P in Q[X]."""
    denominator = lcm(*(c.denominator for c in P.values()))
    c2, c1, c0 = [int(P.get(i, 0) * denominator) for i in (2, 1, 0)]
    # At X=1/z, clearing z**2 gives c0*z**2+c1*z+c2=0.
    roots = []
    if c0 == 0:
        if c1:
            roots = [Fraction(-c2, c1)]
    else:
        discriminant = c1 * c1 - 4 * c0 * c2
        if discriminant >= 0:
            root = isqrt(discriminant)
            if root * root == discriminant:
                roots = [Fraction(-c1 + root, 2 * c0),
                         Fraction(-c1 - root, 2 * c0)]
    return sorted(set(j for z in roots if (j := power_ten_exponent(z)) is not None))


def doubled_repunit_shift(P):
    """Every possible j with P proportional to (10**j X**2 - 1)."""
    if P.get(1, 0) or P.get(0, 0) >= 0:
        return None
    return power_ten_exponent(P[2] / -P[0])


def normalized(P):
    leading = P[2]
    decimal_order = len(str(leading.numerator)) - len(str(leading.denominator))
    if Fraction(10)**decimal_order > leading:
        decimal_order -= 1
    shift = decimal_order // 2
    return tuple(sorted((i, c * Fraction(10)**(-shift * i))
                        for i, c in P.items())), shift


def root_controls():
    require(power_ten_exponent(Fraction(1, 1000)) == -3, "negative shift control")
    require(power_ten_exponent(Fraction(1000, 11)) is None, "nonpower control")
    test = {2: Fraction(71000), 1: Fraction(-6071), 0: Fraction(6)}
    require(affine_repunit_shifts(test) == [3], "positive affine factor control")
    test = {2: Fraction(1703900), 0: Fraction(-17039)}
    require(doubled_repunit_shift(test) == 2, "positive quadratic factor control")
    require(affine_repunit_shifts(test) == [1], "nested factor control")
    require(affine_repunit_shifts({2: Fraction(1), 0: Fraction(-2)}) == [],
            "irrational root control")


def run(gc, name, d, a, b):
    steps = 80
    P = {2: Fraction(10**d * a), 1: Fraction(10**d * b - a), 0: Fraction(-b)}
    maximum_threshold = 1
    factor_hits = []
    recurrences = []
    seen = {}
    reversal_controls = 0
    for t in range(steps + 1):
        key, shift = normalized(P)
        if key in seen:
            earlier_t, earlier_shift = seen[key]
            recurrences.append({"earlier_t": earlier_t, "t": t,
                                "parameter_gain": shift - earlier_shift})
        else:
            seen[key] = (t, shift)
        linear = affine_repunit_shifts(P)
        doubled = doubled_repunit_shift(P)
        if t and (any(j > d for j in linear) or doubled is not None):
            factor_hits.append({"t": t,
                                "larger_affine_shifts": [j for j in linear if j > d],
                                "doubled_shift": doubled})
        template, rmin = decimal_template(P, gc)
        maximum_threshold = max(maximum_threshold, rmin)
        R = gc.pvalue(gc.reverse_template(template))
        for r in (maximum_threshold, maximum_threshold + 1):
            n = gc.eval_poly(P, 10**r)
            require(n.denominator == 1, (name, t, r, "integrality control"))
            require(int(str(int(n))[::-1]) == gc.eval_poly(R, 10**r),
                    (name, t, r, "ordinary reversal control"))
            reversal_controls += 1
        if t < steps:
            P = gc.add(P, R)
    return {
        "family": name,
        "initial_polynomial": f"(10^{d} X-1)({a} X+({b}))",
        "X": "10^r",
        "post_endpoint_additions_checked": [1, steps],
        "symbolic_states": steps + 1,
        "all_integer_affine_shifts_j_greater_than": d,
        "all_integer_quadratic_shifts": True,
        "new_factor_hits": factor_hits,
        "normalized_recurrences": recurrences,
        "common_sufficient_rmin": maximum_threshold,
        "original_family_mmin_for_common_threshold": 6 if name == "T4A" else 2,
        "ordinary_integer_reversal_controls": reversal_controls,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, default=next(p for p in Path(__file__).resolve().parents if (p / "AGENTS.md").is_file() and (p / "lean").is_dir()))
    args = parser.parse_args()
    source = args.repo / "calculation/certificates/geometric-words/affine-packets/geometric_checker.py"
    spec = importlib.util.spec_from_file_location("existing_N29_geometric_checker", source)
    gc = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gc)
    root_controls()
    output = {
        "label": "COMPUTED bounded symbolic candidate test; full renewal remains UNDECIDED",
        "source_dependency": "calculation/certificates/geometric-words/affine-packets/geometric_checker.py",
        "candidate_factors": ["10^j X-1, every integer j>d", "10^j X^2-1, every integer j"],
        "factor_method": "Exact rational quadratic roots via integer discriminant; exact coefficient ratio for quadratic factors. No finite j cutoff.",
        "scope": "Eventual large-r carry branch, through 80 additions after each specified endpoint. No exclusion of arbitrary return exponents, h-dependent return times, small-r carry branches, other endpoint families, or decimal Lychrel numbers.",
        "families": [run(gc, "T4A", 2, 71, -6), run(gc, "T4B", 3, 221, -12)],
    }
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
