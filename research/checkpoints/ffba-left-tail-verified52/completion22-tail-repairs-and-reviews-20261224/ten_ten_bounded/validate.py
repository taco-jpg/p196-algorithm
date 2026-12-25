from pathlib import Path
import hashlib,json,re,shutil
src=Path('/tmp/p196_ten_ten_bounded_repair_1805b39f')
orig=Path('/workspace/scratch/ffba608bf883/provenance/completion22_terminal_51696466392/failures/P196.UniformCapLeftTailDynamics.RootEightPhaseFiveTenTenArithmetic')
out=Path('/tmp/p196_ten_ten_bounded_static_review_abe104d9');out.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
meta=json.loads((src/'repair.json').read_text())
a=(orig/'source.lean').read_bytes();b=(src/'RootEightPhaseFiveTenTenArithmetic.lean').read_bytes()
assert sha(a)==meta['old_source_sha256'] and sha(b)==meta['new_source_sha256']
for n,k in [('source.lean','old_source_sha256'),('receipt.json','original_receipt_sha256'),('compile.log','original_log_sha256')]:
 assert (orig/n).read_bytes()==(src/'history_1805b39f'/n).read_bytes()
 assert sha((orig/n).read_bytes())==meta[k]
old=a.decode();new=b.decode()
heads=lambda t:dict(re.findall(r'(?m)^((?:private )?theorem\s+(\w+)[\s\S]*?)(?= :=)',t))
def hd(t):
 return {m.group(1):m.group(0) for m in re.finditer(r'(?m)^(?:private )?theorem\s+(\w+)[\s\S]*?(?= :=)',t)}
oh,nh=hd(old),hd(new)
assert len(oh)==5 and all(nh[k]==v for k,v in oh.items())
for pat in [r'(?m)^import .+$',r'(?m)^set_option .+$']:assert re.findall(pat,old)==re.findall(pat,new)
for marker in ['abbrev TenTenState','private abbrev LatePorts']:
 def section(t):
  p=t.index(marker);q=t.index('\nprivate theorem',p);return t[p:q]
 assert section(old)==section(new)
p='theorem ten_ten_state'
assert old[old.index(p):]==new[new.index(p):]
for f,n in [(src/'RootEightPhaseFiveTenTenArithmetic.lean','successor.lean'),(orig/'source.lean','original_source.lean.txt'),(orig/'receipt.json','original_receipt.json'),(orig/'compile.log','original_compile.log'),(src/'proof_only.diff','proof_only.diff'),(src/'repair.json','author_repair.json')]:shutil.copyfile(f,out/n)
result={'status':'PASS_EXACT_DATA_ONLY_COMPARISON','source_sha256':sha(b),'source_bytes':len(b),'original_source_sha256':sha(a),'original_receipt_sha256':meta['original_receipt_sha256'],'original_compile_log_sha256':meta['original_log_sha256'],'all_original_theorem_headers_unchanged':5,'new_private_theorems':sorted(set(nh)-set(oh)),'both_abbreviations_unchanged':True,'imports_options_unchanged':True,'public_proof_suffix_byte_identical':True,'compiler_calls':0,'checker_calls':0,'finite_enumerations':0,'source_edits':0}
(out/'validation.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
