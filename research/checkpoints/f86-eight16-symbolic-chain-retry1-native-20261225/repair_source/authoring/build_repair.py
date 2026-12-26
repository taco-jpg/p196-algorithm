from pathlib import Path
import json,hashlib,re
P=Path('/home/agent/root_eight18_original_51878673235/original/r64-eight18-native')
O=Path('/home/agent/root_eight18_proof_repair1_source');O.mkdir(exist_ok=True)
old=(P/'lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineEighteen.lean').read_text()
groups=[
 {'name':'normalize finite high-row carry before Presburger arithmetic','before':'  rcases hy with rfl | rfl\n  all_goals rcases bit_cases l hl with rfl | rfl\n  all_goals rcases bit_cases h hh with rfl | rfl\n  all_goals omega\n','after':'  rcases hy with rfl | rfl\n  · have hy0 : (6 + l) / 10 = 0 := by omega\n    rw [hy0, Nat.add_zero] at he\n    omega\n  · have hy1 : (15 + l) / 10 = 1 := by omega\n    rw [hy1] at he\n    omega\n'},
 {'name':'expose local B definition for exact growing-step rewrite','before':'  have hB10 : 8 ≤ B 10 ∧ B 10 ≤ 10 := by\n    rw [hB10eq]\n','after':'  have hB10 : 8 ≤ B 10 ∧ B 10 ≤ 10 := by\n    change 8 ≤ nextColumns q L (9 + 1) ∧ nextColumns q L (9 + 1) ≤ 10\n    rw [hB10eq]\n'},
 {'name':'expose local C definition for exact no-growth rewrite','before':'  have hC8 : C 8 ≤ 3 := by\n    have h := ng_step B (L + 1) 8 hi8g hB h0\n    rw [hBHigh9] at h\n    rw [h]\n','after':'  have hC8 : C 8 ≤ 3 := by\n    have h := ng_step B (L + 1) 8 hi8g hB h0\n    rw [hBHigh9] at h\n    change nextColumns B (L + 1) 8 ≤ 3\n    rw [h]\n'},
 {'name':'normalize final carry addition of zero','before':'    rw [low_step C 9, hC9, hCLow9]\n','after':'    rw [low_step C 9, hC9, hCLow9, Nat.add_zero]\n'}]
source=old
for g in groups:
 assert source.count(g['before'])==1,g['name'];source=source.replace(g['before'],g['after'],1)
inverse=source
for g in reversed(groups):
 assert inverse.count(g['after'])==1,g['name'];inverse=inverse.replace(g['after'],g['before'],1)
assert inverse==old
def sp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def decls(s):
 matches=list(re.finditer(r'(?m)^(?:private |protected )?(?:theorem|lemma|def|structure|abbrev)\s+([^\s(:]+)',s));return [(m.group(1),s[m.start():matches[i+1].start() if i+1<len(matches) else len(s)]) for i,m in enumerate(matches)]
original=dict(decls(old));current=dict(decls(source));assert set(original)==set(current)
changed=[n for n in original if original[n]!=current[n]];assert set(changed)=={'a9_cases','future_seven_impossible'}
for n in original:assert original[n].split(':=',1)[0]==current[n].split(':=',1)[0]
marker='theorem actual196_0001000_ten_eight_four_nine_eighteen';assert source[source.index(marker):]==old[old.index(marker):]
audit=(P/'lean/Audits/OuterElevenTenEightFourNineEighteen.lean').read_bytes()
(O/'OuterElevenTenEightFourNineEighteen.lean.txt').write_text(source);(O/'ImportedAudit.lean.txt').write_bytes(audit);(O/'ORIGINAL_SOURCE.lean.txt').write_text(old)
report={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED_PROOF_REPAIR','source':sp(source.encode()),'original':sp(old.encode()),'audit':sp(audit),'exact_groups':groups,'complete_inverse':True,'changed_private_proofs':changed,'all_declaration_headers_unchanged':True,'full_public_suffix_unchanged':True,'original_binders':17,'original_premises':14,'all_other_options_imports_types_proofs_unchanged':True,'actual_original_run':51878673235,'actual_original_head':'ff6f283d306c7d9238b07f48b8d02eb3476851ba','actual_compile_returncode':1,'faults':[83,426,444,461],'qualification':'The original compile recovered using sorryAx and is rejected. No original object/replay/audit/endpoint was accepted. These four proof-body edits address reported constraints and folded local definitions, but current Lean compilation remains pending. No finite model was rerun.','Lean_processes':0,'model_evaluations':0,'provider_acquisitions':0}
(O/'PROOF_DELTA.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n');print(json.dumps({k:v for k,v in report.items() if k in ['status','source','audit','changed_private_proofs','full_public_suffix_unchanged']}))
