from pathlib import Path
import json,hashlib,difflib,re,shutil
base=Path('/workspace/scratch/4b38b451f007/nonfull_b_backward_run51712209722/evidence')
out=Path('/tmp/p196-r13-boundary-spec-native-repair-v1')
out.mkdir(parents=True,exist_ok=True)
H=lambda b:hashlib.sha256(b).hexdigest()
def put(name,b):
 b=b.encode() if isinstance(b,str) else b
 f=out/name;f.parent.mkdir(parents=True,exist_ok=True)
 if f.exists():assert f.read_bytes()==b,str(f)
 else:
  with f.open('xb') as w:w.write(b)
 return {'path':name,'bytes':len(b),'sha256':H(b)}
old=(base/'frozen_packet/sources/P196Research13/BThirteenthBackwardBoundarySpec.lean.txt').read_bytes()
audit=(base/'frozen_packet/audits/P196Research13.BThirteenthBackwardBoundarySpec.ImportedAudit.lean.txt').read_bytes()
assert H(old)=='2e895ecd1e919ad23a1ff4fd2d63ef0844663d080a72d34eb496b2357525ad6d'
assert H(audit)=='500b8ba2f2515537233438184736e891ec40180bb5f4d5cb7fa5e3baf51c6f8d'
changes=[
("      refine ⟨s.delay.toNat,List.mem_range.mpr (by omega),?_⟩\n      omega","      refine ⟨s.delay.toNat,List.mem_range.mpr (by omega),?_⟩\n      exact Int.toNat_of_nonneg hb.1"),
("  · simp only [if_pos rfl]\n\ntheorem typed_flush_physical","  · simp\n\ntheorem typed_flush_physical")]
s=old.decode();new=s
for a,b in changes:
 assert new.count(a)==1
 new=new.replace(a,b)
rev=new
for a,b in changes:
 assert rev.count(b)==1
 rev=rev.replace(b,a)
assert rev==s
assert H(new.encode())=='eed14b0538d7d8a645607db75e6d7970fa16b6848cf35b505ff95747f95a464a'
def headers(t):
 return [(m.group(1),t[m.start():t.index(':=',m.end())]) for m in re.finditer(r'^theorem (\w+)',t,re.M)]
assert headers(s)==headers(new) and len(headers(new))==7
assert not re.search(r'\b(sorry|admit|native_decide)\b|^axiom\s',new,re.M)
records=[put('original/BThirteenthBackwardBoundarySpec.lean.txt',old),put('BThirteenthBackwardBoundarySpec.lean.txt',new),put('BThirteenthBackwardBoundarySpec.ImportedAudit.lean.txt',audit)]
for name,sha in [('logs/00_P196Research13.BThirteenthBackwardBoundarySpec_compile.log','97bc4b1056c1e5cb7b7733ded80283714e9494c85040109514bb47cd5e902180'),('receipt.json','1a04d49eaa0c7112874db374fd93948bd27f7615e0ce28baf69dcf4d8e17be11')]:
 b=(base/name).read_bytes();assert H(b)==sha
 records.append(put('actual_failure/'+name,b))
log=(base/'logs/00_P196Research13.BThirteenthBackwardBoundarySpec_compile.log').read_text()
assert ':71:6: error: omega could not prove' in log and ':110:2: error: unsolved goals' in log
assert '(if True then some (norm s, x) else none) = some (norm s, x)' in log
diff=''.join(difflib.unified_diff(s.splitlines(True),new.splitlines(True),fromfile='original/BThirteenthBackwardBoundarySpec.lean.txt',tofile='BThirteenthBackwardBoundarySpec.lean.txt'))
records.append(put('proof_only.diff',diff))
api={'url':'https://raw.githubusercontent.com/leanprover/lean4/v4.19.0/src/Init/Data/Int/Order.lean','full_source_sha256':'d0a57379bbf246a0b10898b8d72d9f6da0a0da593980c62f90b24c90221e696d','start_line':572,'excerpt':'theorem toNat_of_nonneg {a : Int} (h : 0 ≤ a) : (toNat a : Int) = a := by\n  rw [toNat_eq_max, Int.max_eq_left h]\n'}
records.append(put('official_lean419_int_api.json',json.dumps(api,ensure_ascii=False,indent=2)+'\n'))
receipt={'schema':'p196-actual-native-error-source-repair-v1','status':'SOURCE_REPAIR_NATIVE_PENDING','actual_failed_run':51712209722,'artifact_id':17820040548,'artifact_sha256':'ff282309aea4b870c09c4a11ae60308021cb49cdda0ea43e540ab89794a13686','original_source_sha256':H(old),'candidate_source_sha256':H(new.encode()),'full_seven_type_audit_sha256':H(audit),'checks':{'exact_two_proof_body_substitutions':True,'all_seven_complete_headers_identical':True,'imports_definitions_other_proofs_identical':True,'full_audit_bytes_identical':True,'actual_log_receipt_exact':True,'official_lean419_api_read':True,'native_processes':0,'accepted_modules':0},'theorems':[n for n,_ in headers(new)],'records':records,'notes':['Original failed module has no accepted object. Its sorryAx output is failure evidence only.','The candidate has not been compiled or replayed; full native gates remain required.']}
put('source_repair_receipt.json',json.dumps(receipt,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'output':str(out),'source_sha256':H(new.encode()),'audit_sha256':H(audit),'receipt_sha256':H((out/'source_repair_receipt.json').read_bytes()),'diff':diff,'workspace_free':shutil.disk_usage('/workspace/scratch/4b38b451f007').free,'tmp_free':shutil.disk_usage('/tmp').free},ensure_ascii=False))
