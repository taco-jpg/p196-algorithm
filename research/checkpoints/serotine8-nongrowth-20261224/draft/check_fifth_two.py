#!/usr/bin/env python3
"""One new fixed input of the existing SevenColumn.noOverflowPred definition.

This is a direct translation of the accepted finite recurrence, not a new
inverse algorithm or a whole-word realizability certificate. It evaluates
only the previously unevaluated [18,1,1,1,2] input. Lean remains authoritative.
"""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
out = HERE/'fifth_two_inverse_evaluation.json'
if out.exists():
    raise SystemExit('Existing result preserved; this fixed input must not be reevaluated.')
SOURCE = HERE.parent/'standalone_oddblock_staging/preflight/accepted_imports/gate32/lean/P196/Agent104P620Witness/PrefixInverse.lean'
raw = SOURCE.read_bytes()
assert hashlib.sha256(raw).hexdigest() == '0a93622752fa22cf6c8de2efc8500dc313498d59831bb0e5381b3b351e0ab03e'
visits = [0] * 6

def existing_no_overflow_pred(values, x, y, depth=0):
    visits[depth] += 1
    if not values:
        return [[]]
    v, *tail = values
    result = []
    for a in range(19):
        for z in range(2):
            if (a + z) // 10 == y and v == (a + x) % 10 + (a + z) % 10:
                result.extend([[a] + s for s in existing_no_overflow_pred(tail, (a+x)//10, z, depth+1)])
    return result

input_prefix = [18, 1, 1, 1, 2]
result = existing_no_overflow_pred(input_prefix, 0, 0)
record = dict(schema='p196-single-new-fifth-two-inverse-evaluation-v1',
    source_sha256=hashlib.sha256(raw).hexdigest(), input=input_prefix,
    actual_outer_ports=[0,0], result=result, recursion_visits_by_depth=visits,
    input_evaluations=1, old_input_reevaluations=0, lean_processes=0,
    status='COMPUTATIONAL_EVIDENCE_ONLY_LEAN_CERTIFICATE_PENDING',
    qualification='Exact local inverse list only; full physical binding is supplied separately by the accepted actual_noOverflow API and the pending two-edge theorem.')
out.write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record))
