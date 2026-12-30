from pathlib import Path
import copy
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
OLD = ROOT.parent / 'frontier_terminal65_negative_certificate'
OBSERVED_OTHER = ROOT.parent / 'root_native195_repairs/diagnostics/Terminal22TenOneEightEighteenNextColumnStep30.stdout.txt'
checks = []

def pin(raw):
    if isinstance(raw,str): raw=raw.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}

def check(name,ok,**detail):
    checks.append({'name':name,'pass':bool(ok),**detail})
    if not ok: raise AssertionError(name)

def put(name,value):
    p=ROOT/name;p.parent.mkdir(parents=True,exist_ok=True)
    raw=value.encode() if isinstance(value,str) else (json.dumps(value,ensure_ascii=False,indent=2)+'\n').encode()
    p.write_bytes(raw)
    return {'path':name,**pin(raw)}

def verify(raw,record):
    return pin(raw)=={k:record[k] for k in ['git_blob','bytes','sha256']}

def declarations(t):
    starts=list(re.finditer(r'^(def|abbrev|theorem) ([A-Za-z0-9_]+)\b',t,re.M))
    cmds=list(re.finditer(r'^(?:/--|def |abbrev |theorem |#print |end |namespace |open |set_option |import )',t,re.M))
    out=[]
    for m in starts:
        end=next((a.start() for a in cmds if a.start()>m.start()),len(t))
        full=t[m.start():end].rstrip()
        i=full.index(':= by' if m.group(1)=='theorem' else ':=')
        ty=full[:i].rstrip();body=full[i+2:].strip()
        out.append({'kind':m.group(1),'name':m.group(2),'type':ty,'body':body,'full':full,
                    'type_pin':pin(ty),'body_pin':pin(body),'full_pin':pin(full)})
    return out

old_index=json.loads((OLD/'SOURCE_INDEX.json').read_text())
old_file_index=json.loads((OLD/'FILE_INDEX.json').read_text())
old_api=json.loads((OLD/'PUBLIC_API.json').read_text())
check('exact original source index',pin((OLD/'SOURCE_INDEX.json').read_bytes())['git_blob']=='b297dc0fe7f796a124c0614f6a3ce4c0d2b9bb9e')
check('exact original packet index',pin((OLD/'FILE_INDEX.json').read_bytes())['git_blob']=='0cad724614ff3d2ac26fb13d0f32be746b7d04f8')
check('exact original public API',pin((OLD/'PUBLIC_API.json').read_bytes())['git_blob']=='2ed22f1979ab9806146bb72fe01da1ff025fdf17')
check('exact prior static peer',pin((ROOT/'reference/PRIOR_FINITE_REVIEW.json').read_bytes())['git_blob']=='795184cf0f18ce5d2316a4fea5270a72b48eb197')
check('exact prior complete peer index',pin((ROOT/'reference/PRIOR_FINITE_REVIEW_INDEX.json').read_bytes())['git_blob']=='da51e9fb6479660d28f68211d96ccc9a7139b9ae')
for n in ['SOURCE_INDEX.json','PUBLIC_API.json','FILE_INDEX.json','HANDOFF.json','MANIFEST.json','IMPORTS_AND_PRINTS.json']:
    put('history/old-author/'+n,(OLD/n).read_text())
put('reference/Native195_Step30.stdout.txt',OBSERVED_OTHER.read_text())
check('exact observed diagnostic belongs only to Native195',pin(OBSERVED_OTHER.read_bytes())['git_blob']=='dfcafd28b684e13a27d2740d54eefcfe060c27b2')

changed=[];current_rows=[];decl_rows=[];assembly_apis=[];unchanged=[];tree_pins=[];literal_pins=[]
current_texts={};old_texts={};parts=0
for row in old_index['files']:
    t=(OLD/row['path']).read_text()
    check('full original source '+row['module'],verify(t,row))
    old_texts[row['module']]=t
    put('history/old-author/'+row['path'],t)
    ds=declarations(t)
    relevant=[d for d in ds if re.fullmatch(r'groupStep\d+_\d+|step\d+',d['name'])]
    local_changes=[];new=t
    for d in relevant:
        calls=re.findall(r'(?:partStep\d+_\d+|groupStep\d+_\d+) c',d['body'])
        if len(calls)>=3:
            matches=re.findall(r'  simp only \[[^\n]*List\.all_append, Bool\.and_eq_true\]',d['body'])
            check(row['module']+': one unnormalized assembly site',len(matches)==1)
            before=matches[0];after=before[:-1]+', and_assoc]'
            check(row['module']+': unique full-file repair site',new.count(before)==1)
            new=new.replace(before,after,1)
            local_changes.append({'declaration':d['name'],'old':before,'new':after,'ordered_same_carry_calls':calls,
                                  'native_observation':'NO_ORIGINAL_NATIVE65_DIAGNOSTIC_OR_OUTCOME_OBSERVED'})
        else:
            unchanged.append({'module':row['module'],'declaration':d['name'],'calls':len(calls),
                              'reason':'One or two obligations do not have an association mismatch; no repair applied.'})
    check(row['module']+': at most one assembly change',len(local_changes)<=1)
    inverse=new
    for e in reversed(local_changes):
        check(row['module']+': unique inverse site',inverse.count(e['new'])==1)
        inverse=inverse.replace(e['new'],e['old'],1)
    check(row['module']+': complete whole-source inverse',inverse==t)
    current_texts[row['module']]=new
    nr=copy.deepcopy(row)
    nr.update(pin(new))
    nr['previous_source']={k:row[k] for k in ['git_blob','bytes','sha256']}
    nr['historical_source_status']=row['status']
    nr['status']='PROOF_REPAIR_NOT_INVOKED' if local_changes else 'UNCHANGED_ORIGINAL_STATUS_NOT_RECLASSIFIED'
    nr.pop('remote_full_readback',None)
    current_rows.append(nr)
    put(row['path'],new)
    nds=declarations(new)
    check(row['module']+': complete declaration order',[(x['kind'],x['name']) for x in ds]==[(x['kind'],x['name']) for x in nds])
    for a,b in zip(ds,nds):
        check(row['module']+':'+a['name']+': complete type exact',a['type']==b['type'])
        expected=a['body']
        for e in local_changes: expected=expected.replace(e['old'],e['new'])
        check(row['module']+':'+a['name']+': complete body exact except permitted repair',expected==b['body'])
        is_changed=a['full']!=b['full']
        decl_rows.append({'module':row['module'],'name':a['name'],'kind':a['kind'],
                          'old_full':a['full_pin'],'new_full':b['full_pin'],
                          'type':a['type'],'type_pin':a['type_pin'],'old_body':a['body_pin'],'new_body':b['body_pin'],
                          'changed':is_changed})
        if is_changed:
            assembly_apis.append({'module':row['module'],'original':a,'current':b})
        if a['kind']!='theorem':literal_pins.append({'module':row['module'],'name':a['name'],'old':a['full_pin'],'new':b['full_pin']})
        if a['name'].startswith('partStep'):parts+=1
    for label,pat in [('imports',r'^import .+$'),('prints',r'^#print axioms .+$'),('scope',r'^(?:open|namespace|end) .+$'),('options',r'^set_option .+$')]:
        check(row['module']+': exact '+label,re.findall(pat,new,re.M)==re.findall(pat,t,re.M))
    check(row['module']+': no proof escape introduced',not re.search(r'\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b',new,re.M))
    if local_changes:
        changed.append({'module':row['module'],'path':row['path'],'old':pin(t),'new':pin(new),
                        'edits':local_changes,'whole_forward_exact':True,'whole_inverse_exact':True})
    if row['kind']=='phase_tree':tree_pins.append({'module':row['module'],'pin':pin(t),'unchanged':new==t})

check('exact source count',len(current_rows)==63)
check('minimal38 changed sources',len(changed)==38)
check('exact33 group and5 phase-step repairs',sum('Group' in r['module'] for r in changed)==33 and [r['module'].rsplit('Step',1)[1] for r in changed if 'Step' in r['module']]==['56','57','58','59','60'])
check('all640 declaration types preserved',len(decl_rows)==640 and sum(r['changed'] for r in decl_rows)==38)
check('all258 leaf proofs retained',parts==258)
check('all13 physical tree bodies retained',len(tree_pins)==13 and all(r['unchanged'] for r in tree_pins))
check('all319 print commands retained',sum(len(re.findall(r'^#print axioms ',t,re.M)) for t in current_texts.values())==319)
check('all old source files still unchanged',all((OLD/r['path']).read_text()==old_texts[r['module']] for r in old_index['files']))

new_index={
 'schema':'p196-terminal65-finite-proof-only-overlay-source-index-v1',
 'status':'SOURCE_ONLY_OVERLAY_PENDING_PEER_AND_NATIVE_NO_ACTIVE_COHORT_CHANGE',
 'namespace':old_index['namespace'],'source_count':63,'repaired_sources':38,'unchanged_sources':25,
 'source_bytes':sum(r['bytes'] for r in current_rows),'build_order':old_index['build_order'],'files':current_rows,
 'prior_source_index':pin((OLD/'SOURCE_INDEX.json').read_bytes()),
 'prior_packet_index':pin((OLD/'FILE_INDEX.json').read_bytes()),
 'original_generator':old_index['generator'],'original_generation_boundary':old_index['generation_boundary'],
 'original_extraction':old_index['extraction'],'original_extraction_transport':old_index['extraction_transport'],
 'repair_constructor':pin(Path(__file__).read_bytes()),'Lean_invocations':0,'query_calls':0,
 'qualification':'This is a separate proof-only source overlay. All old source/custody/native status records remain historical and unchanged. No active Native65 source, controller, configuration, object or reference is modified.'}
source_index=put('SOURCE_INDEX.json',new_index)
new_api=copy.deepcopy(old_api)
new_api['schema']='p196-terminal65-finite-reassociated-public-api-v1'
new_api['source_index']={k:v for k,v in source_index.items() if k!='path'}
new_api['status']='SOURCE_ONLY_OVERLAY_PENDING_PEER_AND_NATIVE'
public_edits=[]
for a in new_api['declarations']:
    matching=[d for d in declarations(current_texts[a['module']]) if d['name']==a['name']]
    check('public API exact source declaration '+a['name'],len(matching)==1)
    d=matching[0]
    check('public API full type exact '+a['name'],a['type']==d['type'] and a['type_pin']==d['type_pin'])
    if a['full']!=d['full']:
        public_edits.append(a['name'])
        for k in ['full','body','full_pin','body_pin']: a[k]=d[k]
    check('public API current complete body '+a['name'],a['full']==d['full'] and a['body']==d['body'])
check('onlyfive public assembly bodies updated',public_edits==['step56','step57','step58','step59','step60'])
new_api['historical_actual_wrapper_qualification']='The actual_wrapper field is preserved verbatim from the original author API; this overlay does not change or re-admit that historical source.'
api=put('PUBLIC_API.json',new_api)
changed_api=put('CHANGED_ASSEMBLY_API.json',{'schema':'p196-terminal65-proof-repair-full-assembly-api-v1','count':38,'declarations':assembly_apis})
inv=put('WHOLE_SOURCE_INVERSES.json',{'schema':'p196-terminal65-proof-repair-whole-inverse-v1','operations':changed,'operation_count':38,'all_complete_forward_and_inverse_exact':True})
comparison=put('AUTHOR_COMPARISON.json',{
 'schema':'p196-terminal65-proof-repair-author-comparison-v1','status':'PASS_STATIC_FULL_SOURCE_AND_INVERSE',
 'checks':checks,'check_count':len(checks),'declaration_comparisons':decl_rows,
 'complete_changed_assembly_comparisons':assembly_apis,'unchanged_small_assemblies':unchanged,
 'literal_definitions_unchanged':literal_pins,'all_phase_trees':tree_pins,
 'counts':{'sources':63,'changed_sources':38,'unchanged_sources':25,'all_declarations':640,'changed_declarations':38,
           'unchanged_declarations':602,'leaf_theorems':258,'phase_trees':13,'prints':319,'public_types':40},
 'observed_vs_inferred':{'Native195_Step30':{'diagnostic':pin(OBSERVED_OTHER.read_bytes()),'observed':'left-associated conjunction versus right-nested And constructor'},
   'Native65_originals':{'diagnostic_observed':False,'process_outcome_observed':False,'finding':'same exact source pattern with at least three obligations; static inference only'}},
 'actions':{'new_query':0,'old_query_replay':0,'finite_arithmetic_evaluation':0,'Lean_invocation':0,'old_generator_invocation':0,
            'active_Native65_modification':0,'original_artifact_acquisition':0}})
finding=put('FINDING.json',{
 'schema':'p196-terminal65-source-inferred-append-association-finding-v1',
 'classification':'STATIC_SOURCE_DEFECT_INFERRED_FROM_EXACT_NATIVE195_DIAGNOSTIC_NOT_NATIVE65_OBSERVATION',
 'reason':'Unparenthesized source append chains produce a left-associated conjunction under List.all_append and Bool.and_eq_true. The existing angle-bracket proof terms assemble a right-associated conjunction. The minimal proof-only addition and_assoc normalizes the goal without changing any leaf obligation.',
 'repaired_group_count':33,'repaired_phase_steps':[56,57,58,59,60],
 'unchanged_group_names':['groupStep60_006','groupStep62_001','groupStep63_001'],
 'unchanged_phase_steps':[53,54,55,61,62,63,64],
 'prior_author_source_index':pin((OLD/'SOURCE_INDEX.json').read_bytes()),
 'prior_static_peer':pin((ROOT/'reference/PRIOR_FINITE_REVIEW.json').read_bytes()),
 'prior_peer_qualification':'The prior full source/data peer did not detect this elaboration issue. Its unchanged saved-data and literal-source checks are retained; its unqualified assembly-source conclusion is superseded by this explicit finding until the repaired sources receive independent review and native verification.',
 'new_status':'REPAIRED_SOURCE_NOT_INVOKED','Native65_source_and_execution_unchanged':True})
manifest=put('MANIFEST.json',{
 'schema':'p196-terminal65-proof-only-reassociation-overlay-v1',
 'status':'SOURCE_COMPLETE_PENDING_INDEPENDENT_REPAIR_PEER_AND_NATIVE',
 'source_index':{k:v for k,v in source_index.items() if k!='path'},'public_api':{k:v for k,v in api.items() if k!='path'},
 'changed_assembly_api':{k:v for k,v in changed_api.items() if k!='path'},'whole_inverse':{k:v for k,v in inv.items() if k!='path'},
 'author_comparison':{k:v for k,v in comparison.items() if k!='path'},'finding':{k:v for k,v in finding.items() if k!='path'},
 'counts':{'sources':63,'repaired':38,'unchanged':25,'theorem_type_changes':0,'literal_definition_changes':0,'prints':319},
 'source_constructor':pin(Path(__file__).read_bytes()),
 'preserved_original_packet':{'index':pin((OLD/'FILE_INDEX.json').read_bytes()),'handoff':pin((OLD/'HANDOFF.json').read_bytes()),'paths':117},
 'preserved_original_peer':{'review':pin((ROOT/'reference/PRIOR_FINITE_REVIEW.json').read_bytes()),'index':pin((ROOT/'reference/PRIOR_FINITE_REVIEW_INDEX.json').read_bytes())},
 'cohort_qualification':'No active Native65 modification, no new compile cohort, no object replacement or prior-outcome claim.',
 'native_status':'NOT_INVOKED','query_calls':0,'finite_or_old_generator_evaluations':0})

files=[{**x,'path':'history/old-author/'+x['path']} for x in old_file_index['files']]
files += [{'path':'history/old-author/FILE_INDEX.json',**pin((OLD/'FILE_INDEX.json').read_bytes())},
          {'path':'history/old-author/HANDOFF.json',**pin((OLD/'HANDOFF.json').read_bytes())}]
seen={x['path'] for x in files}
for p in sorted(ROOT.rglob('*')):
    rel=p.relative_to(ROOT).as_posix()
    if p.is_file() and rel not in {'FILE_INDEX.json','HANDOFF.json','PUBLICATION.json','UPLOAD_PLAN.json'} and rel not in seen:
        files.append({'path':rel,**pin(p.read_bytes())});seen.add(rel)
file_index=put('FILE_INDEX.json',{'schema':'p196-terminal65-proof-only-overlay-file-index-v1','files':files,'file_count':len(files),
 'original117_paths_preserved':True,'qualification':'Historical data and certificate descriptors are retained by exact immutable aliases, without rereading or re-evaluating the old data. All 63 original source texts were hash-checked locally; the new publication receipt records exact new-source readbacks.'})
handoff=put('HANDOFF.json',{'schema':'p196-terminal65-proof-only-overlay-handoff-v1','status':'SOURCE_COMPLETE_PENDING_INDEPENDENT_REPAIR_PEER_AND_NATIVE',
 'manifest':{k:v for k,v in manifest.items() if k!='path'},'index':{k:v for k,v in file_index.items() if k!='path'},
 'source_index':{k:v for k,v in source_index.items() if k!='path'},'public_api':{k:v for k,v in api.items() if k!='path'},
 'comparison':{k:v for k,v in comparison.items() if k!='path'},'whole_inverse':{k:v for k,v in inv.items() if k!='path'},
 'counts':{'sources':63,'changed_sources':38,'public_types':40,'prints':319,'static_checks':len(checks)},
 'original_observation':'Native65 diagnostics and final process outcomes remain unobserved in this task. The exact Native195 diagnostic motivates the static pattern repair only.',
 'local_directory':str(ROOT),'active_Native65_change':False,'native_and_finite_invocations':0})
upload=[]
for x in files+[file_index,handoff]:
    p=ROOT/x['path']
    if p.is_file() and not x['path'].startswith('history/old-author/'):
        upload.append(x)
put('UPLOAD_PLAN.json',{'schema':'p196-terminal65-proof-only-overlay-upload-plan-v1','files':upload,'count':len(upload)})
print(json.dumps({'source_index':source_index,'manifest':manifest,'file_index':file_index,'handoff':handoff,
 'public_api':api,'changed_api':changed_api,'comparison':comparison,'whole_inverse':inv,
 'checks':len(checks),'changed_sources':len(changed),'upload_files':len(upload),'indexed_paths':len(files)}))
