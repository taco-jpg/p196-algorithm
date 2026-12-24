import json
F = sum(10 ** (8 * j) for j in range(11))
n = 46165 * F
actual = 196
for _ in range(167):
    actual += int(str(actual)[::-1])
rows = []
for k in range(7):
    digits = str(n)
    rows.append({"k": k, "n": str(n), "width": len(digits), "mod99": n % 99,
                 "actual196_mod99": actual % 99, "palindrome": digits == digits[::-1],
                 "coarse_bounds": 167+k+11 <= 4*len(digits) and 2*len(digits) <= 167+k+7})
    n += int(digits[::-1])
    actual += int(str(actual)[::-1])
print(json.dumps({"status": "single_fixed_arithmetic_check_not_Lean_acceptance", "factor": str(F),
                  "factor_mod11": F % 11, "factor_mod9": F % 9, "trace": rows}, indent=2))
