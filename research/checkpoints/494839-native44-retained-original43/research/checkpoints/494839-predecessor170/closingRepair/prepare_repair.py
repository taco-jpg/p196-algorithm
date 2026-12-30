from pathlib import Path
import copy, hashlib, json, re, shutil
ROOT=Path('/workspace/scratch/494839441414')
OUT=ROOT/'frontier_phase79_closing_repair'
OLD=ROOT/'frontier_phase79_closing_carry'
def pin(raw):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
def save(path,value):
    b=(json.dumps(value,ensure_ascii=False,indent=2)+'\n').encode();path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(b);return pin(b)
checks=[]
def check(label,condition,detail=None):
    checks.append({'id':label,'pass':bool(condition),'detail':detail});assert condition,label
old=(OUT/'history/Terminal79ClosingCarry.lean.txt').read_text()
new=(OUT/'source/Terminal79ClosingCarry.lean.txt').read_text()
inv=json.loads((OUT/'WHOLE_SOURCE_INVERSE.json').read_text())
check('exact-original-pin',pin(old.encode())==inv['before'])
check('exact-current-pin',pin(new.encode())==inv['after'])
check('exact-original-author-source',(OLD/'source/Terminal79ClosingCarry.lean.txt').read_text()==old)
o=inv['operations'][0];check('single-region',len(inv['operations'])==1 and old.count(o['before'])==1 and new.count(o['after'])==1)
check('whole-forward',old.replace(o['before'],o['after'])==new)
check('whole-inverse',new.replace(o['after'],o['before'])==old)
api0=json.loads((OLD/'COMPLETE_API.json').read_text());api=copy.deepcopy(api0)
current_records=[];comparison=[]
for d in api0['own']:
    full=d['full'];check('original-full-declaration-'+d['name'],full in old)
    change=d['name']=='caps_phase79_heads_and_carry'
    fresh=full.replace(o['before'],o['after']) if change else full
    check('current-full-declaration-'+d['name'],fresh in new)
    typ,body=fresh.split(d['delimiter'],1)
    check('exact-declaration-type-'+d['name'],typ==d['type'])
    if not change:check('unchanged-complete-body-'+d['name'],body==d['body'])
    else:check('only-observed-branch-replaced',d['body'].replace(o['before'],o['after'])==body)
    r=copy.deepcopy(d);r.update({'source':pin(new.encode()),'full':fresh,'type':typ,'body':body,
        'start_byte':len(new[:new.index(fresh)].encode()),
        'end_byte':len(new[:new.index(fresh)].encode())+len(fresh.encode()),
        'full_pin':pin(fresh.encode()),'type_pin':pin(typ.encode()),'body_pin':pin(body.encode())})
    current_records.append(r);comparison.append({'name':d['name'],'before':d,'after':r,'type_exact':True,'body_changed':change})
api['own']=current_records;api['status']='PROOF_REPAIR_SOURCE_ONLY_NOT_INVOKED'
api['repair_history']={'original_source':inv['before'],'current_source':inv['after'],
 'whole_inverse':pin((OUT/'WHOLE_SOURCE_INVERSE.json').read_bytes()),
 'original_complete_api':pin((OLD/'COMPLETE_API.json').read_bytes()),'prior_called_apis_unchanged':True}
check('all-called-apis-exact',api['called']==api0['called'])
check('all-structure-fields-exact',api['structure_fields']==api0['structure_fields'])
check('all-standard-library-names-exact',api['standard_library_names']==api0['standard_library_names'])
for key,pattern in [('imports',r'^import .+$'),('opens',r'^open .+$'),('options',r'^set_option .+$'),('prints',r'^#print axioms .+$')]:
    check('exact-'+key,re.findall(pattern,new,re.M)==re.findall(pattern,old,re.M))
check('three-public-prints',len(re.findall(r'^#print axioms .+$',new,re.M))==3)
check('no-placeholder-or-native-evaluator',not re.search(r'\b(sorry|admit|native_decide|unsafe)\b',new))
check('explicit-actual-carry-normalization','change 17=8+(8+headHigh (b+79) (rows.getD (b+79) []))%10 at he' in new)
check('rewrite-before-arithmetic','rewrite [hz] at he\n      omega' in new)
check('only-one-general-simp-removed',old.count('simp [hz] at he')==1 and 'simp [hz] at he' not in new)
diag=(OUT/'history/ORIGINAL_STDOUT.txt').read_bytes()
check('exact-original-diagnostic',pin(diag)['git_blob']=='3812f7b1d73cfe1ae774d57405de6780f7e1bbf0')
check('diagnostic-original-location',b'Terminal79ClosingCarry.lean:49:4: error: unsolved goals' in diag)
check('diagnostic-actual-alias-mismatch',b'rows[b + 79]?.getD []' in diag and b'hz : headHigh (b + 79) (rows.getD (b + 79) []) = 0' in diag)
result=json.loads((OUT/'history/NATIVE4_RESULT.json').read_text())
row=next(x for x in result['subjects'] if x['module']=='P196.W20ScalarT240.Terminal79ClosingCarry')
check('native-result-source',row['source']==inv['before'])
check('native-original-status',row['status']=='LOCAL_COMPILE_FAILED' and row['execution']['returncode']==1)
check('native-original-stdout',row['execution']['stdout']==pin(diag))
check('native-original-empty-stderr',row['execution']['stderr']['bytes']==0)
check('native-original-elapsed',row['execution']['elapsed_seconds']==0.756024921000062)
api_pin=save(OUT/'COMPLETE_API.json',api)
types_pin=save(OUT/'PUBLIC_TYPES.json',{'schema':'p196-closing-carry-repair-public-types-v1',
 'module':'P196.W20ScalarT240.Terminal79ClosingCarry','source':inv['after'],
 'declarations':[{'name':r['name'],'private':r['private'],'type':r['type'],'type_pin':r['type_pin']} for r in current_records],
 'prints':re.findall(r'^#print axioms (.+)$',new,re.M),'all_types_exact':True})
comparison_pin=save(OUT/'AUTHOR_COMPARISON.json',{'schema':'p196-closing-carry-proof-repair-author-comparison-v1',
 'before':inv['before'],'after':inv['after'],'checks':checks,'check_count':len(checks),'all_pass':all(c['pass'] for c in checks),
 'complete_declarations':comparison,'all_prior_called_apis_exact':True,
 'ground_obligation':'Under hz=0, the explicitly normalized he is17=8+(8+0)%10, hence17=16. omega closes this contradictory arithmetic hypothesis.',
 'native_invocations':0,'model_invocations':0,'original_proof_replays':0})
for name in ['INDEX.json','HANDOFF.json','COMPLETE_API.json','SOURCE_STATUS.json']:
    dst=OUT/'history/original-author'/name;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(OLD/name,dst)
manifest={'schema':'p196-terminal79-closing-proof-repair-manifest-v1','status':'FROZEN_PROOF_ONLY_REPAIR_PEER_AND_NATIVE_PENDING',
 'module':'P196.W20ScalarT240.Terminal79ClosingCarry','source':inv['after'],'original_source':inv['before'],
 'complete_api':api_pin,'public_types':types_pin,'author_comparison':comparison_pin,
 'original_observed_outcome':row,'original_result':pin((OUT/'history/NATIVE4_RESULT.json').read_bytes()),
 'original_custody_handoff':pin((OUT/'history/NATIVE4_HANDOFF.json').read_bytes()),
 'original_source_peer_history':'The original source-only peer remains historical; the native normalization defect supersedes its no-blocker conclusion for this proof body.',
 'scope':'Only the zero-carry contradiction proof changes. Actual source/target rows, physical seam, all public types and all imported primitives remain exact.',
 'current_native_status':'NOT_INVOKED_CORRECTED_SOURCE','independent_peer_status':'PENDING_PARENT_REVIEW',
 'canonical_acceptance':False,'source_edits':1,'compiler_invocations':0,'old_successful_finite_group_replays':0}
manifest_pin=save(OUT/'MANIFEST.json',manifest)
entries=[]
for p in sorted(OUT.rglob('*')):
    relative=str(p.relative_to(OUT))
    if p.is_file() and relative not in ['INDEX.json','HANDOFF.json','PUBLICATION.json','UPLOAD_BUNDLE.json']:
        entries.append({'path':relative,**pin(p.read_bytes())})
assert {'history/original-author/INDEX.json','history/original-author/HANDOFF.json'} <= {e['path'] for e in entries}
for e in json.loads((OLD/'INDEX.json').read_text())['files']:
    entries.append({**e,'path':'history/original-author/files/'+e['path'],'retained_exact_alias':True})
index_pin=save(OUT/'INDEX.json',{'schema':'p196-terminal79-closing-proof-repair-index-v1','files':entries,
 'manifest':manifest_pin,'original_author_packet_preserved':True})
handoff_pin=save(OUT/'HANDOFF.json',{'schema':'p196-terminal79-closing-proof-repair-handoff-v1',
 'status':manifest['status'],'source':inv['after'],'manifest':manifest_pin,'index':index_pin,
 'complete_api':api_pin,'public_types':types_pin,'author_comparison':comparison_pin,
 'whole_inverse':pin((OUT/'WHOLE_SOURCE_INVERSE.json').read_bytes()),'check_count':len(checks),
 'original_outcome':'LOCAL_COMPILE_FAILED_RC1','corrected_source_status':'NOT_INVOKED','files':len(entries)})
print(json.dumps({'source':inv['after'],'api':api_pin,'types':types_pin,'comparison':comparison_pin,
 'manifest':manifest_pin,'index':index_pin,'handoff':handoff_pin,'checks':len(checks),'files':len(entries)}))
