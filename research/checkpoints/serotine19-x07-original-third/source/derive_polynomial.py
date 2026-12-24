"""Exact symbolic evaluation of the two original third-step templates.

This is source-preparation arithmetic, not a Lean verification or orbit census.
The output denominator is retained. No divisor search is performed.
"""
from fractions import Fraction
from math import lcm
from pathlib import Path
import json

FAMILIES = {
    "A": {"head": [15,13,5,13,5],
          "period": [13,5,13,5,4,14,13,5,13,5],
          "tail": [13,5,13,4], "mid": 8},
    "B": {"head": [11,9,0,18,0,18,0], "period": [18,0]*11,
          "tail": [18,0,18,0,17,18], "mid": 16},
}

def value(word):
    return sum(d * 10**i for i, d in enumerate(word))

def exact_family(data):
    head, period, tail = data["head"], data["period"], data["tail"]
    p, l, q = len(head), len(period), len(tail)
    e, raw_d = p+q, 10**l-1
    lo0 = value(head)-Fraction(10**p*value(period),raw_d)
    lo1 = Fraction(10**p*value(period),raw_d)+10**p*value(tail)
    hi0 = value(tail[::-1])-Fraction(10**q*value(period[::-1]),raw_d)
    hi1 = Fraction(10**q*value(period[::-1]),raw_d)+10**q*value(head[::-1])
    coeff = [10*hi1/10**e,lo1/10**e+data["mid"]+10*hi0,lo0]
    den = lcm(*(a.denominator for a in coeff))
    nums = [int(a*den) for a in coeff]
    bound = max(map(abs,nums))
    threshold, r = 64*bound*bound, 0
    while 10**r <= threshold:
        r += 1
    return {**data, "source_width": {"constant": e, "m_coefficient": l},
            "variable": "X=10^h", "denominator": den,
            "coefficients_descending": nums,
            "geometric_forward": str(Fraction(value(period), raw_d)),
            "geometric_reverse": str(Fraction(value(period[::-1]), raw_d)),
            "rigidity_bound": bound, "rigidity_minimum_h": r}

out = {name: exact_family(data) for name, data in FAMILIES.items()}
out["A"]["unique_affine_factor"] = {
    "linear_factor": "10*X-1",
    "other_factor": [1652892561,-541781450],
    "denominator_modulus": 41,
    "denominator_remainder": 1010101010 % 41,
    "power_period_remainder": pow(10,10,41),
    "power_source_remainder": pow(10,9,41),
    "other_factor_remainder": (1652892561*pow(10,9,41)-541781450)%41}
out["A"]["small_leaves"] = []
for m in [0,1]:
    h = 9+10*m
    a,b,c = out["A"]["coefficients_descending"]
    numerator = a*10**(2*h)+b*10**h+c
    denominator = out["A"]["denominator"]
    assert numerator % denominator == 0
    n = numerator//denominator
    out["A"]["small_leaves"].append({"m":m,"h":h,"third_value":n,
        "finite_exponents": [h+1,len(str(n))-1],
        "size_tail_starts":len(str(n))})
out["B"]["affine_root_at_ten"] = 13110+10*87769-100*88900
Path(__file__).with_name("exact-polynomials.json").write_text(
    json.dumps(out,indent=2)+"\n")
