from pathlib import Path
import json, hashlib, re

ROOT=Path('/workspace/scratch/audit-five-rows49-mod-normalization-source-0001')
OUT=ROOT/'packet';OUT.mkdir(parents=True,exist_ok=False)
OLD=Path('/workspace/scratch/audit-seventeen-one-return40-five-rows49-0001/packet')
FAILED=Path('/workspace/scratch/audit-seventeen-one-return40-five-rows49-first-native-0001')
SOURCE='SeventeenOneU26OneReturn40FiveRows49.lean'
AUDIT='SeventeenOneU26OneReturn40FiveRows49Audit.lean'
records=[]
def check(name,value):
    records.append({'name':name,'pass':bool(value)})
    assert value,name
def pin(b):
    if isinstance(b,str):b=b.encode()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def put(n,b):
    q=OUT/n;q.parent.mkdir(parents=True,exist_ok=True)
    q.write_bytes(b.encode() if isinstance(b,str) else b)
def js(n,x):put(n,json.dumps(x,ensure_ascii=False,indent=2)+'\n')
old=(OLD/SOURCE).read_text();audit=(OLD/AUDIT).read_text()
before='      have t13 : t ≤ 13 := by omega'
after='''      have t13 : t ≤ 13 := by
        have uMod : u % 10 = u - 10 := by
          rw [Nat.mod_eq_sub_mod u10,
            Nat.mod_eq_of_lt (by omega : u - 10 < 10)]
        have ua10 : 10 ≤ u + a := by omega
        have uaMod : (u + a) % 10 = u + a - 10 := by
          rw [Nat.mod_eq_sub_mod ua10,
            Nat.mod_eq_of_lt (by omega : u + a - 10 < 10)]
        rw [uMod,uaMod] at et
        omega'''
ops=[dict(name='explicit_two_remainder_normalization',before=before,after=after),dict(name='explicit_Nat_transitivity',before='(lower.trans upper)',after='(Nat.le_trans lower upper)')]
new=old
for op in ops:
    check(op['name']+'_unique_before',new.count(op['before'])==1)
    new=new.replace(op['before'],op['after'],1)
    check(op['name']+'_unique_after',new.count(op['after'])==1)
inverse=new
for op in reversed(ops):inverse=inverse.replace(op['after'],op['before'],1)
check('whole_inverse_exact',inverse==old)
check('exact_failed_source',pin(old)['sha256']=='571626f95d477486e37cfe9b250efcea1f31cb712843022a7c28535662e6bce9')
check('exact_unchanged_audit',pin(audit)['sha256']=='01bdde30792ad86a064fdd8ee1e9c52b9b5766c596b0bb1ebfedfc0adc4e53dd')
def declarations(s):
    ms=list(re.finditer(r'(?m)^(?:private )?theorem ([A-Za-z0-9_]+)',s));out={}
    for i,m in enumerate(ms):
        end=ms[i+1].start() if i+1<len(ms) else len(s)
        span=s[m.start():end];cut=span.index(':=')
        out[m.group(1)]={'header':span[:cut],'whole':span}
    return out
od=declarations(old);nd=declarations(new)
check('same_eight_declaration_names',list(od)==list(nd) and len(nd)==8)
for name in od:check('header_exact_'+name,od[name]['header']==nd[name]['header'])
changed={'low01_high111_lower','same_one_ten_predecessor_high111_impossible'}
for name in od:
    if name not in changed:check('whole_unchanged_'+name,od[name]['whole']==nd[name]['whole'])
check('same_imports',re.findall(r'(?m)^import .+$',old)==re.findall(r'(?m)^import .+$',new))
check('no_new_proof_escape',not re.search(r'\b(?:sorry|admit)\b|(?m:^\s*(?:axiom|unsafe)\b)',new))
public=json.loads((OLD/'PUBLIC_TYPES.json').read_text())
for e in public['public_endpoints']:
    check('full_public_header_'+e['name'],e['complete_source_header'] in new)
    check('full_literal_header_'+e['name'],e['complete_literal_audit_header'] in audit)
check('generic21_actual50_counts',[e['argument_count'] for e in public['public_endpoints']]==[21,50])
check('no_added_caller_premise',public['new_actual_caller_premises']==0)
run=json.loads((FAILED/'LEAN_VERIFICATION.json').read_text())
check('actual_failed_compile_only',run['status']=='FAILED' and run['native_processes_started']==1 and len(run['stages'])==1 and run['stages'][0]['returncode']==1 and run['stages'][0]['object'] is None)
check('full_cumulative_cost',run['all_column50_seconds']=='626.9355831249926')
public['source']=pin(new);public['literal_audit']=pin(audit)
put(SOURCE,new);put(AUDIT,audit);js('PUBLIC_TYPES.json',public)
js('SOURCE_DELTA.json',dict(schema=1,before_source=pin(old),after_source=pin(new),unchanged_audit=pin(audit),operations=ops,whole_inverse_exact=True,changed_declarations=sorted(changed),new_caller_premises=0))
js('INTERFACE_RETENTION.json',dict(schema=1,headers={n:od[n]['header'] for n in od},unchanged_whole_declarations=[n for n in od if n not in changed],generic21=True,actual50=True,late_guards=12,complete_parent_conclusion_retained=True,entire_actual_consumer_proof_exact=True,literal_audit_byte_exact=True))
js('SOURCE_SCOPE.json',dict(schema=1,status='SOURCE_ONLY_UNCOMPILED_CORRECTION',task='p196-f86-u26-one-sevenrows49-column50-continuation',owner='Root468 / bowen',basis_fence=3,failed_source='d00b80709804ddf1d7ca45959fca5299459dce95',failure='183a00d443e5d0da5b6274808b35ca673a0170ec',failure_readback='e634f0c922cccf27f65b0b9e22d677a79e7cf257',historical_source_review='03aee5f5e67077beb6d2b31cf0be049eae32cf69',current_independent_review=None,correction='Normalize both remainders only inside the t<=13 proof; use the existing explicit Nat.le_trans API at the generic contradiction.',new_caller_premises=0,source_native_executions=0,prior_column50_seconds='626.9355831249926',cost_reset=False,next_native_authority=None,P196='UNDECIDED'))
apis=[]
specs=[('Init/Data/Nat/Div/Basic.lean','theorem mod_eq_of_lt',267,272),('Init/Data/Nat/Div/Basic.lean','theorem mod_eq_sub_mod',286,290),('Init/Prelude.lean','protected theorem Nat.le_trans',1793,1796)]
for path,name,start,end in specs:
    p=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/src/lean')/path;b=p.read_bytes();lines=b.decode().splitlines();text='\n'.join(lines[start-1:end-1])+'\n'
    check('exact_primary_header_'+name,text.startswith(name))
    apis.append(dict(name=name,provider=str(p),provider_fingerprint=pin(b),complete_declaration=text,provider_full_text_grafted=False))
js('CORE_API_BINDINGS.json',dict(schema=1,primary_apis=apis,extra_imports=0))
for oldname,newname in [(SOURCE,'reference/BeforeSource.lean'),(AUDIT,'reference/BeforeAudit.lean'),('PUBLIC_TYPES.json','reference/BeforePublicTypes.json')]:put(newname,(OLD/oldname).read_bytes())
put('reference/HistoricalIndependentSourceReview.json',Path('/workspace/scratch/cap-five-rows49-independent-review-0001/packet/INDEPENDENT_SOURCE_REVIEW.json').read_bytes())
for oldname,newname in [('01_compile.log','failure/Compile.log'),('LEAN_VERIFICATION.json','failure/LEAN_VERIFICATION.json'),('FAILURE_PUBLICATION_COMPLETE.json','failure/PUBLICATION_COMPLETE.json')]:put(newname,(FAILED/oldname).read_bytes())
js('AUTHOR_DATA_REPORT.json',dict(schema=1,status='PASS',records=records,passed=len(records),failed=0,old18_or121_suite_reruns=0,native_executions=0))
put('BUILD_REPAIR.py',Path(__file__).read_bytes())
rows=[dict(path=p.relative_to(OUT).as_posix(),**pin(p.read_bytes())) for p in sorted(OUT.rglob('*')) if p.is_file()]
(ROOT/'PACKET_MANIFEST.json').write_text(json.dumps(dict(schema=1,files=rows),indent=2)+'\n')
(ROOT/'PUBLICATION_EXPORT.json').write_text(json.dumps({r['path']:(OUT/r['path']).read_text() for r in rows},ensure_ascii=False,separators=(',',':')))
print(json.dumps(dict(status='PASS_SOURCE_ONLY',records=len(records),files=len(rows),source=pin(new),audit=pin(audit),native_executions=0)))
