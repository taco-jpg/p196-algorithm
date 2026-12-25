from pathlib import Path
import hashlib,json,re,difflib
base=Path("/workspace/scratch/ffba608bf883/provenance/completion27_second_pullback_reverse_bound_repair")
old=(base/'original/RootEightPhaseFourteenSecondPullback.lean.txt').read_text()
new=(base/'RootEightPhaseFourteenSecondPullback.lean').read_text()
before="        (by simpa [bounded] using hRcons)"
after="        (fun y hy => hRcons y (List.mem_reverse.mp hy))"
assert old.count(before)==1 and new==old.replace(before,after,1)
assert new.replace(after,before,1)==old
headers=lambda s: re.findall(r'(?ms)^(?:private )?theorem .*?:= by',s)
assert headers(old)==headers(new) and len(headers(old))==4
imports=lambda s: re.findall(r'^import (.+)$',s,re.M)
options=lambda s: re.findall(r'^set_option (.+)$',s,re.M)
assert imports(old)==imports(new) and options(old)==options(new)
assert re.findall(r'^#print axioms (.+)$',old,re.M)==re.findall(r'^#print axioms (.+)$',new,re.M)
assert not re.search(r'(?m)\b(?:sorry|admit|axiom|native_decide)\b',new)
source_sha=lambda s: hashlib.sha256(s.encode()).hexdigest()
receipt=(base/'original/receipt.json').read_bytes()
log=(base/'original/compile.log').read_bytes()
assert hashlib.sha256(receipt).hexdigest()=='746168c21b894b0ea1652aa736d16f0e7ca001fa6d577909a74c3853d6cee9b2'
assert hashlib.sha256(log).hexdigest()=='c9d391b1716c96133d41b5fcb284ab52d21243baa6ad23e336c5fb9d75b9b1cb'
rr=json.loads(receipt)
assert rr['source_sha256']==source_sha(old) and rr['passed'] is False and len(rr['steps'])==1
assert rr['steps'][0]['log_sha256']==hashlib.sha256(log).hexdigest() and rr['steps'][0]['exit_code']==1
diff=''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='original/RootEightPhaseFourteenSecondPullback.lean.txt',tofile='RootEightPhaseFourteenSecondPullback.lean'))
(base/'proof_only.diff').write_text(diff)
record={'schema':'p196-completion27-second-pullback-proof-repair/v1','status':'SOURCE_ONLY_INDEPENDENT_REVIEW_AND_OWN_PROOF_PENDING','module':'P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenSecondPullback','original_run':51725989712,'original_source_sha256':source_sha(old),'original_source_bytes':len(old.encode()),'successor_source_sha256':source_sha(new),'successor_source_bytes':len(new.encode()),'original_receipt_sha256':hashlib.sha256(receipt).hexdigest(),'original_log_sha256':hashlib.sha256(log).hexdigest(),'original_compile_exit_code':1,'original_compile_seconds':rr['steps'][0]['seconds'],'original_replay_executed':False,'exact_delta':{'before':before,'after':after,'replacement_count':1,'reason':'The actual reversed-cons boundedness argument was simplified into a different conjunction/forall shape. Explicit List.mem_reverse.mp transports each member into the original bounded(r::R) hypothesis.'},'all_declaration_headers_unchanged':True,'declaration_header_count':4,'public_endpoint_count':1,'public_endpoints':['UniformCapLeftTailDynamics.PhaseFourteenSecondPullback.phase14_head_fourteen_second_pullback'],'imports_unchanged':True,'options_unchanged':True,'all_other_source_bytes_unchanged':True,'limits_unchanged':True,'original_evidence_read':'Exactly the three failed source/receipt/log text members from the sole locally preserved original27 ZIP; no extra download or full intake.','compiler_calls':0,'checker_calls':0,'accepted_replays':0,'numeric_queries':0,'source_state_not_accepted':True}
(base/'repair.json').write_text(json.dumps(record,indent=2)+'\n')
out={'schema':'p196-completion27-second-pullback-data-validation/v1','status':'PASS_EXACT_ONE_SITE_DELTA_AND_ORIGINAL_FAILURE_BINDING','all_headers_imports_options_other_bytes_unchanged':True,'compiler_calls':0,'checker_calls':0,'numeric_queries':0,'accepted_object_reads':0,'original_archive_text_members_read':3,'full_archive_rescan':False,'new_source':{'sha256':source_sha(new),'bytes':len(new.encode())},'diff_sha256':source_sha(diff),'repair_sha256':hashlib.sha256((base/'repair.json').read_bytes()).hexdigest()}
(base/'data_validation.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
