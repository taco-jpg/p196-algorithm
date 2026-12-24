#!/usr/bin/env python3
"""Fixed computational validation of the proposed head117 necessary matrix.

Scope: exactly 684 two-column folded-boundary records, the 207 admissible
physical rows of widths 1/2/3, and four named ordinary integer controls.
No search over the actual196 orbit, no SAT solver, no Lean/native checker.
These computations are evidence only, not Lean-verified theorems.
"""
from pathlib import Path
from itertools import product
import hashlib
import json

ROOT = Path(__file__).resolve().parent
INTERFACE = ROOT.parent / "Interface.lean.txt"
API = ROOT.parents[1] / "prior119_review/api_sources/LychrelDigitSums.lean.txt"
INTERFACE_SHA = "9ccc491e135d80d08ba44df4664cd33077037256a515b2f932535a1fd5b88350"
API_SHA = "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"
assert hashlib.sha256(INTERFACE.read_bytes()).hexdigest() == INTERFACE_SHA
assert hashlib.sha256(API.read_bytes()).hexdigest() == API_SHA

def carry_digits(row):
    # carry q 0 = 0; carry q (i+1) = (q i + carry q i) / 10.
    carries = [0]
    emitted = []
    for q in row:
        emitted.append((q + carries[-1]) % 10)
        carries.append((q + carries[-1]) // 10)
    return carries, emitted

def step(row):
    carries, emitted = carry_digits(row)
    # nextWidth and extended are used only on their physical output interval.
    digits = emitted if carries[-1] == 0 else emitted + [carries[-1]]
    result = [digits[i] + digits[len(digits)-1-i] for i in range(len(digits))]
    return result, carries

def admissible(row):
    length = len(row)
    return (
        length > 0 and row[0] > 0
        and all(0 <= q <= 18 for q in row)
        and row == row[::-1]
        and all(row[i] % 2 == 0 for i in range(length) if i == length-1-i)
    )

def history(row):
    rows = [list(row)]
    carries = []
    for _ in range(3):
        following, c = step(rows[-1])
        assert admissible(following)
        carries.append(c)
        rows.append(following)
    return {"rows": rows, "widths": list(map(len, rows)),
            "terminal_carries": [c[-1] for c in carries],
            "full_carries": carries}

def head117(row):
    # q1 is read only when index 1 is a physical column.
    return len(row) >= 2 and row[0] == 11 and row[1] == 7

def matrix_branch(h):
    s, u, r, q = h["rows"]
    A, B, C, W = h["widths"]
    cs, cu, cr = h["terminal_carries"]
    common = (
        A >= 3 and W >= 4 and B == A and C == W
        and cs == 0 and cr == 0
        and r[:2] == [5,13] and q[:2] == [11,7]
    )
    if not common:
        return None
    if cu == 0 and s[:2] == [1,8] and u[:2] == [2,16] and W == A:
        return "000"
    if cu == 1 and s[:2] == [7,4] and u[:2] == [14,8] and W == A+1:
        return "010_second4"
    if cu == 1 and s[:2] == [7,8] and u[:2] == [14,17] and W == A+1:
        return "010_second8"
    return None

# Fixed folded boundary equations for a physical source width at least two.
# For width two/three, overlapping carry positions impose more equalities.
# Those are not silently assumed here: this is a relaxation containing every
# physical boundary record. The complete small-width rows are checked below.
boundary = []
for x, y, k in product(range(1,19), range(19), [0,1]):
    a = x // 10                         # carry 1
    b = (y + a) // 10                   # carry 2
    h = (y + k) // 10                   # carry (L-1)
    c = (x + h) // 10                   # carry L
    assert all(v in [0,1] for v in [a,b,h,k,c])
    if c == 0:
        out = [x % 10 + (x+h) % 10, (y+a) % 10 + (y+k) % 10]
    else:
        out = [x % 10 + 1, (y+a) % 10 + (x+h) % 10]
    boundary.append({"head":[x,y], "carry1":a, "carry2":b,
                     "carryLminus2":k, "carryLminus1":h,
                     "terminal_carry":c, "output_head":out})
assert len(boundary) == 684
r_inverse = [z for z in boundary if z["output_head"] == [11,7]]
u_inverse = [z for z in boundary if z["output_head"] == [5,13]]
chains = []
for rr in r_inverse:
    for uu in boundary:
        if uu["output_head"] != rr["head"]:
            continue
        for ss in boundary:
            # Initial nongrowth is the existing head117 premise/conclusion
            # consumed by the proposed matrix proof, not re-proved here.
            if ss["terminal_carry"] == 0 and ss["output_head"] == uu["head"]:
                chains.append({"S":ss,"U":uu,"R":rr,"Q_head":[11,7]})
projected = sorted({
    (z["S"]["terminal_carry"], z["U"]["terminal_carry"], z["R"]["terminal_carry"],
     *z["S"]["head"], *z["U"]["head"], *z["R"]["head"])
    for z in chains
})
expected_projected = sorted([
    (0,0,0,1,8,2,16,5,13),
    (0,1,0,7,4,14,8,5,13),
    (0,1,0,7,8,14,17,5,13),
])
assert projected == expected_projected

# Every physical admissible source row at each of the three fixed small widths.
small_inputs = (
    [[x] for x in range(2,19,2)]
    + [[x,x] for x in range(1,19)]
    + [[x,y,x] for x in range(1,19) for y in range(0,19,2)]
)
assert len(small_inputs) == 207
small_results = []
for row in small_inputs:
    assert admissible(row)
    h = history(row)
    qualifies = head117(h["rows"][3])
    branch = matrix_branch(h) if qualifies else None
    assert not qualifies or branch is not None
    small_results.append({"input":row,**h,"final_head117":qualifies,
                          "matrix_branch":branch})

# Four exact named ordinary controls, never claimed to lie on orbit 196.
control_specs = [
    (1440, "000", "provided ordinary first-branch control"),
    (324, "010_second4", "provided ordinary second-branch control"),
    (789100, None, "provided pair-row [7,8,10,10,8,7] proposal; it does not reach head117"),
    (789200, "010_second8", "fixed replacement pair-row [7,8,11,11,8,7]"),
]
controls = []
for n, expected_branch, label in control_specs:
    integers = [n]
    digit_rows = []
    pair_rows = []
    for t in range(4):
        digits = [int(c) for c in str(integers[-1])[::-1]]
        digit_rows.append(digits)
        pair_rows.append([digits[i]+digits[-1-i] for i in range(len(digits))])
        if t < 3:
            integers.append(integers[-1]+int(str(integers[-1])[::-1]))
    h = history(pair_rows[0])
    assert pair_rows == h["rows"], "Original integer reverse-add vs carry emission"
    got = matrix_branch(h) if head117(h["rows"][-1]) else None
    assert got == expected_branch
    controls.append({"n":n,"label":label,"ordinary_control_only":True,
                     "actual196_membership_claimed":False,
                     "integers":integers,"digits_little_endian":digit_rows,
                     **h,"final_head117":head117(h["rows"][-1]),
                     "matrix_branch":got})
assert controls[2]["rows"][0] == [7,8,10,10,8,7]
assert controls[2]["rows"][-1][:2] == [11,6]
assert controls[3]["rows"][0] == [7,8,11,11,8,7]

result = {
    "schema":"p196-fixed-head117-matrix-validation-v1",
    "status":"COMPUTATIONAL_VALIDATION_ONLY_NOT_LEAN_ACCEPTANCE",
    "interface_sha256":INTERFACE_SHA,
    "original_api_sha256":API_SHA,
    "finite_boundary_scope":{
        "records":len(boundary),"x_values":"1..18","y_values":"0..18",
        "carry_Lminus2_values":[0,1],"neutral9_excluded":False,
        "records_with_x9":sum(z["head"][0] == 9 for z in boundary),
        "records_with_y9":sum(z["head"][1] == 9 for z in boundary),
        "physical_width_precondition":">=2",
        "logical_limit":"Necessary folded-boundary relaxation; not an existence/realization claim. Initial source nongrowth is explicitly assumed from the earlier head117 result.",
        "boundary_records":boundary,
        "last_inverse_records":r_inverse,
        "middle_inverse_records":u_inverse,
        "three_step_chains_given_initial_nongrowth":chains,
        "projected_matrix_rows":projected,
    },
    "small_width_scope":{
        "source_widths":[1,2,3],"total_inputs":len(small_inputs),
        "counts":{str(w):sum(len(z["input"]) == w for z in small_results) for w in [1,2,3]},
        "qualifying_counts":{str(w):sum(len(z["input"]) == w and z["final_head117"] for z in small_results) for w in [1,2,3]},
        "all_qualifying_histories_match_matrix":True,
        "off_width_q1_reads":0,
        "records":small_results,
    },
    "fixed_ordinary_controls":controls,
    "findings":[
        "The finite folded-boundary relaxation yields exactly the three proposed head/carry rows, conditional on initial nongrowth.",
        "Every qualifying physical width1/2/3 history satisfies the proposed matrix.",
        "The suggested pair row [7,8,10,10,8,7] reaches final head (11,6), not (11,7).",
        "The fixed pair row [7,8,11,11,8,7], realized by ordinary n=789200, reaches the third proposed branch."
    ],
    "new_lean_results":0,"native_invocations":0,"sat_calls":0,
    "actual196_orbit_searches":0,
}
target = ROOT / "validation_results.json"
target.write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n")
b = target.read_bytes()
print(json.dumps({
    "status":result["status"],"path":str(target),"bytes":len(b),
    "sha256":hashlib.sha256(b).hexdigest(),
    "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),
    "boundary_records":len(boundary),"projected_rows":projected,
    "small_width_counts":result["small_width_scope"]["counts"],
    "small_width_qualifying_counts":result["small_width_scope"]["qualifying_counts"],
    "controls":[{"n":z["n"],"integers":z["integers"],"widths":z["widths"],
                "terminal_carries":z["terminal_carries"],
                "head_pairs":[r[:2] for r in z["rows"]],
                "branch":z["matrix_branch"]} for z in controls],
},ensure_ascii=False,indent=2))

