from pathlib import Path
import re,json,hashlib,difflib
base=Path('/tmp/p196_completion25_source_preparation/frozen/source_text/P196/UniformCapLeftTailDynamics')
newbase=Path('/tmp/p196_completion25_root_repairs')
ev=Path('/tmp/p196_completion25_terminal_51714347724/failures')
out=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
records=[]
for name,pin in [('RootEightPhaseTenFourteenPrefix','78ad6aa68d1e4013481dfcd7cb5a4c12a0a40cc2c72d5d02c38910ff882cd119'),('RootEightPhaseFourteenEnds','10a5b3ff8d32a7f305353e9406da0ee63eda2910f41b2ce311c1263ebe8a0399')]:
    module='P196.UniformCapLeftTailDynamics.'+name
    p=out/name;p.mkdir(exist_ok=True)
    old=(base/(name+'.lean.txt')).read_bytes()
    new=(newbase/(name+'.lean')).read_bytes()
    assert sha(new)==pin
    assert old==(newbase/'original'/(name+'.lean')).read_bytes()
    assert old==(ev/name/'source.lean').read_bytes()
    rr=(ev/name/'receipt.json').read_bytes();rec=json.loads(rr)
    log=(ev/name/'compile.log').read_bytes();st=rec['steps'][0]
    assert sha(old)==rec['source_sha256'] and sha(log)==st['log_sha256']
    assert st['exit_code']==1 and len(rec['steps'])==1
    if name=='RootEightPhaseTenFourteenPrefix':
        extra='  have hmod : exitCarry S 1%10=exitCarry S 1 := Nat.mod_eq_of_lt (by omega)\n  have hdiv : exitCarry S 1/10=0 := Nat.div_eq_of_lt (by omega)\n'
        s=new.decode();assert s.count(extra)==1;s=s.replace(extra,'')
        assert s.count('hcq,hcm,hmod,hdiv,List.append_assoc,Nat.add_comm')==1
        s=s.replace('hcq,hcm,hmod,hdiv,List.append_assoc,Nat.add_comm','hcq,hcm,List.append_assoc,Nat.add_comm')
        assert s.encode()==old
        conclusion='The original hc gives exitCarry S1<=1. The new mod_lt/div_lt facts simplify all three original residue/quotient goals at hraw; no window, collar, or carry premise changes.'
    else:
        s=new.decode()
        a='hU u (by change u∈U; rw [hs]; simp)'
        b='hU x (by change x∈U; rw [hs]; simp [hx])'
        assert s.count(a)==s.count(b)==1
        s=s.replace(a,'hU u (by rw [hs]; simp)').replace(b,'hU x (by rw [hs]; simp [hx])')
        assert s.encode()==old
        conclusion='The local U is definitionally aligned V00. Explicit change exposes exactly that same U in each membership goal before hs rewrites it to u::B; the head bound and tail bound then follow from the original hU.'
    headers=lambda s:re.findall(r'(?ms)^(?:private )?theorem\s+.*?\s:=\sby',s)
    assert headers(old.decode())==headers(new.decode())
    for rx in [r'(?m)^import .+$',r'(?m)^set_option .+$',r'(?m)^#print axioms .+$']:
        assert re.findall(rx,old.decode())==re.findall(rx,new.decode())
    (p/'source.before.lean.txt').write_bytes(old)
    (p/'source.after.lean.txt').write_bytes(new)
    (p/'original_receipt.json').write_bytes(rr)
    (p/'original_compile.log').write_bytes(log)
    diff=''.join(difflib.unified_diff(old.decode().splitlines(True),new.decode().splitlines(True),fromfile='before',tofile='after'))
    (p/'proof_only.diff').write_text(diff)
    records.append({'module':module,'original_source_sha256':sha(old),'successor_source_sha256':sha(new),'successor_bytes':len(new),'original_receipt_sha256':sha(rr),'original_compile_log_sha256':sha(log),'original_compile_exit':1,'original_replay_executed':False,'headers_unchanged':True,'theorem_header_count':len(headers(new.decode())),'imports_options_and_audited_endpoints_unchanged':True,'exact_inverse_delta_reconstructs_original':True,'finding':conclusion})
validation={'schema':'p196-completion25-root-repair-delta-data-validation/v1','status':'PASS_METADATA_ONLY','records':records,'original_run':51714347724,'original_job':159865672109,'original_artifact_extracted_source_receipt_log_sha256_matched':True,'source_edits':0,'compiler_calls':0,'checker_calls':0,'numeric_queries':0}
(out/'data_validation.json').write_text(json.dumps(validation,indent=2,sort_keys=True)+'\n')
review={'schema':'p196-completion25-root-repairs-independent-static-review/v1','status':'PASS_STATIC_EXACT_DELTAS_AND_MATHEMATICAL_TRANSPORT_ALL_NEW_GATES_PENDING','reviewer':'left_tail_research','records':records,'scope':'Only the two actual Completion25 failed proof sites and their exact original diagnostics. Existing statement/import/resource contracts remain unchanged.','original_run':51714347724,'original_job':159865672109,'data_validation_sha256':sha((out/'data_validation.json').read_bytes()),'validation_script_sha256':sha(Path(__file__).read_bytes()),'unchanged_limits':{'wall_seconds':1200,'cpu_seconds':1200,'address_space_bytes':8589934592,'lean_threads':1},'findings':[],'compiler_calls':0,'official_checker_calls':0,'queries':0,'accepted_modules_reselected':0,'source_edits_by_reviewer':0,'successor_compilation_not_claimed':True,'p196_decided':False}
(out/'review.json').write_text(json.dumps(review,indent=2,sort_keys=True)+'\n')
print(json.dumps({'review_path':str(out/'review.json'),'review_sha256':sha((out/'review.json').read_bytes()),'review_bytes':len((out/'review.json').read_bytes()),'validation_sha256':sha((out/'data_validation.json').read_bytes()),'records':records},indent=2))
