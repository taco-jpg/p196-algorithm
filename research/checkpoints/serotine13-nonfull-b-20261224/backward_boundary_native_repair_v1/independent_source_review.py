"""Review the two observed Lean errors without executing Lean or any search."""
from pathlib import Path
import datetime,hashlib,json,re
p=Path(__file__).resolve().parent
def sha(x):return hashlib.sha256(x.read_bytes()).hexdigest()
old=p/'original/BThirteenthBackwardBoundarySpec.lean.txt'
new=p/'BThirteenthBackwardBoundarySpec.lean.txt'
audit=p/'BThirteenthBackwardBoundarySpec.ImportedAudit.lean.txt'
log=p/'actual_failure/logs/00_P196Research13.BThirteenthBackwardBoundarySpec_compile.log'
assert sha(old)=='2e895ecd1e919ad23a1ff4fd2d63ef0844663d080a72d34eb496b2357525ad6d'
assert sha(new)=='eed14b0538d7d8a645607db75e6d7970fa16b6848cf35b505ff95747f95a464a'
assert sha(audit)=='500b8ba2f2515537233438184736e891ec40180bb5f4d5cb7fa5e3baf51c6f8d'
assert sha(log)=='97bc4b1056c1e5cb7b7733ded80283714e9494c85040109514bb47cd5e902180'
s=old.read_text();t=new.read_text()
x='      refine \u27e8s.delay.toNat,List.mem_range.mpr (by omega),?_\u27e9\n      omega\n'
y='      refine \u27e8s.delay.toNat,List.mem_range.mpr (by omega),?_\u27e9\n      exact Int.toNat_of_nonneg hb.1\n'
assert s.count(x)==1 and s.count('  \u00b7 simp only [if_pos rfl]\n')==1
assert s.replace(x,y,1).replace('  \u00b7 simp only [if_pos rfl]\n','  \u00b7 simp\n',1)==t
headers=lambda z:re.findall(r'^theorem .*?(?= := by|\n  \|)',z,re.M|re.S)
assert headers(s)==headers(t) and len(headers(t))==7
api=json.loads((p/'official_lean419_int_api.json').read_text())
assert 'theorem toNat_of_nonneg {a : Int} (h : 0 \u2264 a) : (toNat a : Int) = a' in api['excerpt']
assert 'e := Int.ofNat s.delay.toNat' in log.read_text()
assert '(if True then some (norm s, x) else none) = some (norm s, x)' in log.read_text()
r={'status':'OBSERVED_TWO_ERROR_PROOF_LOCAL_REPAIR_SOURCE_REVIEW_PASS_NATIVE_PENDING',
 'reviewer':'/root/frontier_audit','researcher':137,'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'source_sha256':sha(new),'original_source_sha256':sha(old),'full7audit_sha256':sha(audit),
 'actual_failed_log_sha256':sha(log),'actual_failed_receipt_sha256':sha(p/'actual_failure/receipt.json'),
 'review_script_sha256':sha(Path(__file__)),
 'api_source':api,
 'conclusions':[
  'The first actual goal is Int.ofNat(delay.toNat)=delay; nonnegativity hb.1 exactly supplies the official theorem, with the natural cast definitionally equal to Int.ofNat.',
  'The second actual goal is an if True equality; unrestricted simp normalizes the condition and closes reflexivity without adding a premise.',
  'Exactly two proof-body substitutions; all7 full headers, imports, finite definitions and other proofs are byte-identical.',
  'Original sorryAx diagnostics remain failed elaboration evidence, not accepted axioms or a checked result.'
 ],'native_processes':0,'physical_queries':0,'accepted_targets':0}
(p/'independent_source_review.json').write_text(json.dumps(r,sort_keys=True,indent=2)+'\n')
print(json.dumps({'status':r['status'],'receipt_sha256':sha(p/'independent_source_review.json')}))
