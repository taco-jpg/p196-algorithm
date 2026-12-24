#!/usr/bin/env python3
"""Prepare a separate source candidate; never execute Lean or alter live Count."""
from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
live = root / 'lean_env/P196/NeutralNineCap/TransparentFourthSccCount.lean'
live_object = live.with_suffix('.olean')
sha = lambda b: hashlib.sha256(b).hexdigest()
source_bytes = live.read_bytes()
object_bytes = live_object.read_bytes()
assert sha(source_bytes) == '3a6709065770a4c2d66bb1675eb77281b46831d766bc6919cea2731c445ef6f1'
assert sha(object_bytes) == 'c96b365f6459369f4a37fb8348922ef0fff3dab807a28c1c50d7a15dd78b45f8'
source = source_bytes.decode()
old = root.parent / 'fourth_count/lean_env/P196/NeutralNineCap'
candidate = root / 'count_split_candidate'
base = candidate / 'lean_env/P196/NeutralNineCap'
base.mkdir(parents=True, exist_ok=True)

namespace = 'NeutralNineCap.TransparentFourthSccCount'
prefix = 'P196.NeutralNineCap.TransparentFourthSccCount'
options = '''set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
'''
opening = f'namespace {namespace}\nopen NeutralNineCap.TransparentFourthScc NeutralNineCap.TransparentFourthCountSplit\n'+options
ending = f'end {namespace}\n'
algebra_body = source[source.index(f'namespace {namespace}'):
                      source.index('/-- Only the two changed nineteen-element filters')]
algebra = '''import P196.NeutralNineCap.TransparentFourthSccData
import P196.NeutralNineCap.TransparentFourthCountBase
'''+algebra_body+'''#print axioms unchanged_pair
#print axioms unchanged_row
'''+ending
(base/'TransparentFourthSccCountAlgebra.lean').write_text(algebra)

for suffix,a,x,value in [('Pair49',4,9,5),('Pair108',10,8,6)]:
    name = f'scc_pair{a}{x}'
    text = f'import {prefix}Algebra\n'+opening
    text += f'theorem {name} : sccCountPair {a} {x} = {value} := by decide\n'
    text += f'#print axioms {name}\n'+ending
    (base/f'TransparentFourthSccCount{suffix}.lean').write_text(text)

pair_reuse = []
for a,x0,pair_suffix,new_total in [(4,9,'Pair49',5),(10,8,'Pair108',41)]:
    old_module = f'P196.NeutralNineCap.TransparentFourthCountRow{a:02d}'
    old_path = old/f'TransparentFourthCountRow{a:02d}.lean'
    old_text = old_path.read_text()
    found = re.findall(r'private theorem pair(\d+) : countPair (\d+) (\d+) = (\d+) := by decide',old_text)
    assert len(found) == 19
    values = {}
    for x_name,a_text,x_text,value in found:
        assert int(a_text) == a and int(x_name) == int(x_text)
        values[int(x_text)] = int(value)
    text = f'import {prefix}{pair_suffix}\nimport {old_module}\nimport Lean.PrivateName\n'+opening
    proof_names = []
    for x in range(19):
        if x == x0:
            proof_names.append(f'scc_pair{a}{x}')
            continue
        macro = f'sccReuseOld{a}Pair{x}'
        lifted = f'liftedPair{a}_{x}'
        text += f'''macro "{macro}" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `{old_module}
    `NeutralNineCap.TransparentFourthCountSplit.pair{x}))
private theorem {lifted} : sccCountPair {a} {x} = {values[x]} :=
  (unchanged_pair {a} {x} (by decide) (by decide)).trans {macro}
'''
        proof_names.append(lifted)
        pair_reuse.append({'a':a,'x':x,'value':values[x],
                           'old_module':old_module,'old_private_name':f'NeutralNineCap.TransparentFourthCountSplit.pair{x}',
                           'old_source_sha256':sha(old_path.read_bytes())})
    text += f'''theorem scc_row{a} : sccCountRow {a} = {new_total} := by
  unfold sccCountRow
  rw [range19]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    {','.join(proof_names)}] <;> decide
#print axioms scc_row{a}
'''+ending
    (base/f'TransparentFourthSccCountRow{a}.lean').write_text(text)

final = f'''import {prefix}Row4
import {prefix}Row10
import P196.NeutralNineCap.TransparentFourthCountSplit
'''+opening
lifted_rows = []
row_reuse = []
for a in range(19):
    if a in (4,10):
        lifted_rows.append(f'scc_row{a}')
        continue
    old_path = old/f'TransparentFourthCountRow{a:02d}.lean'
    match = re.search(rf'theorem row{a} : countRow {a} = (\d+) := by',old_path.read_text())
    assert match is not None
    value = int(match.group(1))
    final += f'''private theorem liftedRow{a} : sccCountRow {a} = {value} :=
  (unchanged_row {a} (by decide) (by decide)).trans row{a}
'''
    lifted_rows.append(f'liftedRow{a}')
    row_reuse.append({'a':a,'value':value,'old_endpoint':f'NeutralNineCap.TransparentFourthCountSplit.row{a}',
                      'old_source_sha256':sha(old_path.read_bytes())})
old_rows = [f'row{a}' for a in range(19)]
final += f'''
/-- Reuse accepted old rows before any finishing arithmetic. -/
theorem scc_fourth_counts : (List.range 19 |>.map sccCountRow).sum = 998 := by
  have hdelta : (List.range 19 |>.map sccCountRow).sum + 7 =
      (List.range 19 |>.map countRow).sum := by
    simp only [range19,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      {','.join(lifted_rows)},
      {','.join(old_rows)}] <;> decide
  exact Nat.add_right_cancel
    (show (List.range 19 |>.map sccCountRow).sum + 7 = 998 + 7 from
      hdelta.trans fourth_counts)

#print axioms scc_fourth_counts
'''+ending
(base/'TransparentFourthSccCount.lean').write_text(final)

manifest = {}
for p in sorted(base.glob('*.lean')):
    b = p.read_bytes()
    manifest[str(p.relative_to(candidate))] = {'sha256':sha(b),'bytes':len(b),'status':'SOURCE_ONLY_UNCOMPILED'}
(candidate/'SOURCE_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
status = {'status':'SEPARATE_CANDIDATE_SOURCE_ONLY',
 'live_source_unchanged':sha(live.read_bytes())==sha(source_bytes),
 'live_object_unchanged':sha(live_object.read_bytes())==sha(object_bytes),
 'live_source_sha256':sha(source_bytes),'live_object_sha256':sha(object_bytes),
 'old_failed_attempt01_preserved':True,'new_Lean_execution':False,'new_graph_query':False,
 'definitions_and_public_statement_names_preserved':True,
 'old_unaffected_pair_theorems_reused':pair_reuse,'old_row_theorems_reused':row_reuse,
 'old_total_endpoint':'NeutralNineCap.TransparentFourthCountSplit.fourth_counts',
 'new_finite_evaluations_planned':['sccCountPair4,9=5','sccCountPair10,8=6'],
 'finishing_arithmetic':'No omega on concrete count expressions. Existing pair/row equalities rewrite each term to a literal before decide. Final cancellation uses the original1005 theorem.',
 'compile_order':[prefix+'Algebra',prefix+'Pair49',prefix+'Pair108',prefix+'Row4',prefix+'Row10',prefix],
 'source_manifest_sha256':sha((candidate/'SOURCE_MANIFEST.json').read_bytes())}
(candidate/'CANDIDATE_STATUS.json').write_text(json.dumps(status,indent=2)+'\n')
print(json.dumps({'candidate':str(candidate),'modules':len(manifest),
                  'source_manifest_sha256':status['source_manifest_sha256'],
                  'live_source_unchanged':status['live_source_unchanged'],
                  'live_object_unchanged':status['live_object_unchanged'],
                  'reused_old_pair_proofs':len(pair_reuse),'reused_old_row_proofs':len(row_reuse)},indent=2))
