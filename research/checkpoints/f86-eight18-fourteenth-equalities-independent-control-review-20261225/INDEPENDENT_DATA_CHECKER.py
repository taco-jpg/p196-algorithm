#!/usr/bin/env python3
"""Independent immutable-DATA review. No project code, helper, AST or native invocation."""
import json,hashlib,re,sys,binascii
from pathlib import Path

def fingerprint(value):
    b=value.encode('utf-8') if isinstance(value,str) else value
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}

def tree_identity(entries):
    data=b''
    for e in sorted(entries,key=lambda e:(e['path']+('/' if e['type']=='tree' else '')).encode()):
        mode='40000' if e['type']=='tree' else e['mode']
        data+=mode.encode()+b' '+e['path'].encode()+b'\0'+bytes.fromhex(e['sha'])
    return hashlib.sha1(b'tree '+str(len(data)).encode()+b'\0'+data).hexdigest()

def build_tree(rows):
    root={};trees={}
    for r in rows:
        node=root;parts=r['path'].split('/')
        for name in parts[:-1]:node=node.setdefault(name,{})
        if parts[-1] in node:raise ValueError('duplicate tree leaf')
        node[parts[-1]]=r
    def visit(node,prefix):
        entries=[]
        for name,v in node.items():
            if 'git_blob_sha1' in v:entries.append({'path':name,'type':'blob','mode':v['mode'],'sha':v['git_blob_sha1']})
            else:entries.append({'path':name,'type':'tree','mode':'040000','sha':visit(v,prefix+name+'/')})
        h=tree_identity(entries);trees[prefix.rstrip('/')]=h;return h
    return visit(root,''),trees

def verify(packet,context):
    checks=[]
    def C(name,value):checks.append({'check':name,'passed':bool(value)})
    def J(name):return json.loads((packet/name).read_bytes())
    def G(name):return json.loads((context/'git'/f'{name}.json').read_bytes())
    recipe=J('EQUALITIES_DATA_INPUT_RECIPE.json')
    files={n:(packet/n).read_bytes() for n in recipe['ordered_text_paths']}
    texts={n:b.decode('utf-8') for n,b in files.items()}
    manifest=J('BODY_BINDINGS.json')
    rows=sorted(manifest['files']+[dict(path=p,**fingerprint(files[p])) for p in manifest['exclusions']],key=lambda x:x['path'])
    idx={r['path']:r for r in rows}
    raw=json.loads((context/'ACTUAL_PACKET_TREE.json').read_bytes());actual={r['path']:r for r in raw['tree'] if r['type']=='blob'}
    commit=json.loads((context/'ACTUAL_COMMIT.json').read_bytes())
    C('raw.current_commit',commit['sha']=='842c2faccd7452b5d38c029ff7a3e2a1100afa0e' and commit['tree']['sha']=='6096f2af2e481679442e8ca2bafbb51781b7dcfe' and [x['sha'] for x in commit['parents']]==['04e23933dfa5a73ded3accc77c53eb483c4f0507'])
    C('raw.current_packet',raw['sha']=='d03340b7770f72664da509c5109a9fbe431a600e' and raw['truncated'] is False and len(actual)==len(idx)==len(rows)==3281)
    C('recipe.unique224',len(files)==len(recipe['ordered_text_paths'])==224)
    for p,b in files.items():
        r=idx[p];fp=fingerprint(b)
        C('whole_current_text:'+p,all(r[k]==fp[k] for k in fp) and (packet/p).is_file() and not (packet/p).is_symlink())
    pins=J('gate_pins.json');req=J('CONTROL_REVIEW_REQUIREMENTS.json');old=J('prior/thirteenth49_actual/gate_pins.json');prior=J('prior/thirteenth49_actual/INDEPENDENT_CONTROL_REVIEW.json')
    for r in rows:
        p=r['path'];a=actual.get(p,{})
        C('actual_current_row:'+p,(r['bytes'],r['mode'],r['git_blob_sha1'])==(a.get('size'),a.get('mode'),a.get('sha')))
        C('current_pin:'+p,p=='gate_pins.json' or pins['files'].get(p)==r['sha256'])
        C('safe_immutable_path:'+p,not p.startswith('/') and all(s not in ('','.','..') for s in p.split('/')) and '\\' not in p and 'TRANSFER_PRIVATE.JSON' not in p.upper() and r['mode']=='100644')
    computed,trees=build_tree(rows);C('raw.complete_packet_reconstruction',computed==raw['sha'])
    for e in raw['tree']:
        if e['type']=='tree':C('raw.current_directory:'+e['path'],trees.get(e['path'])==e['sha'])
    C('current.pin_domain',set(pins['files'])==set(idx)-{'gate_pins.json'})
    C('current.map_exclusions',manifest['exclusions']==['SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json','INDEPENDENT_CONTROL_REVIEW.json'])
    C('current.map_copy',J('SOURCE_MANIFEST.json')==dict(manifest,kind='CURRENT_DISABLED_SOURCE_CONTROL_PACKET'))
    C('current.scope',pins['new_scope']==req['scope']=={'accepted_inputs':51,'new_modules':1,'new_endpoints':1,'native_stages':3})
    C('current.disabled',pins['enabled'] is False and bool(pins['activation_blockers']))
    C('current.resources',pins['limits']==old['limits']==req['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864})
    C('current.runtime_exact',pins['runtime']==old['runtime'])
    C('current.requirement_counts',req['current_file_count']==3281 and req['pin_count']==3280 and req['immutable_approval_count']==3279 and len(req['approved_code_files'])==18)
    C('current.requirement_code',req['approved_code_sha256']=={p:pins['files'][p] for p in req['approved_code_files']})
    C('prior.genuine_review_identity',fingerprint(files['prior/thirteenth49_actual/INDEPENDENT_CONTROL_REVIEW.json'])['sha256']=='fc6ade57e60d697762f7c228abfec7c32cc27e74a6083c3c129e2faafaf65aba')
    C('prior.genuine_full49_approval',prior['schema']==1 and prior['status']=='PASS_EIGHT18_THIRTEENTH_REFLEXIVITY49_SOURCE_CONTROL_REVIEW_INACTIVE' and prior['candidate']['commit']=='0b3f70cd30611feebc0c46d4087a420eecefcc9c' and prior['approved_scope']==old['new_scope'] and prior['approved_limits']==old['limits'])
    C('prior.full_immutable_map',prior['approved_immutable_input_sha256']=={p:h for p,h in old['files'].items() if p!='INDEPENDENT_CONTROL_REVIEW.json'})
    C('prior.whole_descriptor',old['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':fingerprint(files['prior/thirteenth49_actual/INDEPENDENT_CONTROL_REVIEW.json'])['sha256']})
    oldrows=J('ACTUAL49_BASELINE_ROWS.json');preserve=J('ACTUAL49_BASELINE_PRESERVATION.json');oldidx={r['path']:r for r in oldrows}
    oldtree=G('actual49_packet');oldactual={r['path']:r for r in oldtree['tree'] if r['type']=='blob'}
    C('prior.actual3152_domain',len(oldrows)==len(preserve['files'])==len(oldactual)==3152 and set(oldidx)==set(oldactual))
    C('prior.actual_packet_tree',build_tree(oldrows)[0]==oldtree['sha']=='2d7618288a95c8794b1704d5a16da1e614f348fe')
    expected={**old['files'],'gate_pins.json':fingerprint(files['prior/thirteenth49_actual/gate_pins.json'])['sha256']}
    for r in preserve['files']:
        o=oldidx[r['original_path']];now=idx[r['current_path']];a=oldactual[r['original_path']]
        C('prior.actual_leaf:'+r['original_path'],(o['mode'],o['bytes'],o['git_blob_sha1'])==(a['mode'],a['size'],a['sha']) and expected[r['original_path']]==o['sha256'])
        C('prior.exact_preservation:'+r['original_path'],all(o[k]==r[k]==now[k] for k in ('mode','bytes','sha256','git_blob_sha1')) and r['current_path'] in (r['original_path'],'prior/thirteenth49_actual/'+r['original_path']))
    for p,h in prior['approved_code_sha256'].items():
        if p!='run_gate.py':C('prior.unchanged_code:'+p,pins['files'][p]==h)
    for name,n in [('CONTROLLER',28),('WORKFLOW',7)]:
        d=J('EQUALITIES_'+name+'_DELTA.json');before=texts[d['baseline_file']];after=texts[d['current_file']];f=before;b=after
        C('inverse.group_count:'+name,len(d['groups'])==n)
        C('inverse.before_fingerprint:'+name,fingerprint(before)==d['baseline'])
        C('inverse.after_fingerprint:'+name,fingerprint(after)==d['current'])
        for i,g in enumerate(d['groups']):
            C(f'inverse.forward_occurrences:{name}:{i}',f.count(g['before'])==g['occurrences']);f=f.replace(g['before'],g['after'])
        for i,g in enumerate(reversed(d['groups'])):
            C(f'inverse.reverse_occurrences:{name}:{i}',b.count(g['after'])==g['occurrences']);b=b.replace(g['after'],g['before'])
        C('inverse.complete_forward:'+name,f==after);C('inverse.complete_backward:'+name,b==before)
    cd=J('EQUALITIES_CONFIG_DELTA.json');clean=lambda x:{k:v for k,v in x.items() if k!='files'}
    C('config.full_before_after',cd['before']==clean(old) and cd['after']==clean(pins) and len(cd['groups'])==15)
    forward=dict(cd['before']);backward=dict(cd['after'])
    for i,g in enumerate(cd['groups']):
        C(f'config.before:{i}',(g['field'] in forward)==g['before_present'] and (not g['before_present'] or forward[g['field']]==g['before']))
        if g['after_present']:forward[g['field']]=g['after']
        else:forward.pop(g['field'],None)
    for i,g in enumerate(reversed(cd['groups'])):
        C(f'config.after:{i}',(g['field'] in backward)==g['after_present'] and (not g['after_present'] or backward[g['field']]==g['after']))
        if g['before_present']:backward[g['field']]=g['before']
        else:backward.pop(g['field'],None)
    C('config.whole_forward_inverse',forward==cd['after'] and backward==cd['before'])
    code=texts['run_gate.py'];workflow=texts['WORKFLOW.yml'];oldcode=texts['prior/thirteenth49_actual/run_gate.py']
    def native(s):return s[s.index('        def stage('):s.index('        need(len(record["targets"])')]
    C('native.exact3921',native(code)==native(oldcode) and fingerprint(native(code))['bytes']==3921 and fingerprint(native(code))['sha256']=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4')
    C('claim.actual_fence2',J('ACTUAL_NATIVE_CLAIM.json')['task']=={'taskId':'p196-r64-eight18-fourteenth-equalities-native-51-1-1','agentNumber':64,'owner':'bowen','fence':2,'expiresAt':1798333689060,'status':'active','resultEventId':None,'updatedAt':1798332789060})
    C('claim.strict_code','claim["fence"] == pins.get("native_task_fence") == 2' in code and pins['native_task_fence']==2)
    C('claim.snapshot_qualification',J('ACTUAL_NATIVE_CLAIM.json')['snapshot_not_live_lease_assertion'] is True and J('ACTUAL_NATIVE_CLAIM.json')['native_authorization'] is False)
    C('disabled.review',J('INDEPENDENT_CONTROL_REVIEW.json')['status']=='PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW' and J('INDEPENDENT_CONTROL_REVIEW.json')['approved_scope'] is None)
    C('disabled.descriptor',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']})
    C('requirements.operative_status',req['required_approval_status']=='PASS_EIGHT18_FOURTEENTH_EQUALITIES51_SOURCE_CONTROL_REVIEW_INACTIVE' and req['required_approval_status'] in code)
    C('requirements.exact_scope_descriptor',pins['closure']=={'file':'accepted_imports.json','sha256':pins['files']['accepted_imports.json'],'expected_import_count':51})
    # Independently join the two admitted prefixes to the actual failed original.
    prefix=J('PREFIX_ACCEPTED_COMPONENTS.json');adm=J('accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json')
    C('admission.whole_genuine',fingerprint(files['accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json'])['sha256']=='3a335e83200fe47c60101f9b57fd002da42e9d5cba265079b4c8160bb7021b85' and prefix['root_acceptance']==adm)
    C('admission.original_failed_scope',adm['status']=='GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION' and adm['accepted_modules']==adm['accepted_endpoints']==2 and adm['accepted_inputs_before']==49 and adm['branch_closure_count_after']==51 and adm['global_union_count_claimed'] is False)
    C('admission.genuine_old_control',adm['source_control_authorities']['genuine_control_review']=='f034369240477529718ddacb953dd20ee530de87' and adm['source_control_authorities']['control_sha256']==fingerprint(files['prior/thirteenth49_actual/INDEPENDENT_CONTROL_REVIEW.json'])['sha256'])
    C('admission.precise_original_identity',all(adm['original_run'][k]==v for k,v in {'run':52028941647,'job':160870449541,'attempt':1,'head':'0fc34613ca3976f04d8abe8151bc84bba21d8288','aggregate':'failure','artifact_id':17944101848,'log_attempts':0,'artifact_attempts':1,'artifact_closed':True}.items()))
    C('admission.no_new_consumer_credit',adm['failed_next']['object'] is None and adm['failed_next']['replay_attempted'] is False and adm['failed_next']['imported_audit_attempted'] is False)
    C('admission.historical_unknowns',adm['original_compiler_binary_sha256'] is None and adm['original_full_std_inventory'] is None and adm['P196']=='UNDECIDED')
    old_manifest=J('prior/thirteenth49_actual/accepted_imports.json');new_manifest=J('accepted_imports.json')
    oldimports=old_manifest['imports'];newimports=new_manifest['imports']
    expected_manifest=json.loads(json.dumps(old_manifest));expected_manifest['imports']=newimports
    expected_manifest['purpose']='Restore51 exact original accepted inputs; only the repaired FourteenthSupport full endpoint may execute.'
    expected_manifest['authority']['current_extension']='prefix_extension_authority';expected_manifest['authority']['historical49_authority_unchanged']=True
    expected_manifest['accepted_roots']=[prefix['components'][-1]['row']['module']];expected_manifest['prefix_extension_authority']=prefix['authority']
    C('imports.exact_old49',len(oldimports)==49 and newimports[:49]==oldimports and expected_manifest==new_manifest)
    C('imports.exact51_domain',len(newimports)==len({r['module'] for r in newimports})==51 and newimports[49:]==[r['row'] for r in prefix['components']])
    runpath='actual49_attempt/selected_originals/r64-eight18-thirteenth-reflexivity-native/evidence/run.json';run=J(runpath)
    C('original.exact_run_body',len(files[runpath])==66749 and fingerprint(files[runpath])['sha256']=='62acc09a4e74e0b29293951d8113a28f76550d6cff70ff812d51a30a65608987')
    C('original.failed_aggregate_seven_processes',run['status']=='failed' and run['native_processes_started']==run['native_launch_attempts']==len(run['stages'])==7 and len(run['targets'])==2 and run['accepted_import_count']==49)
    C('original.no_old_execution',all(run[k]==0 for k in ('old_source_compilations','old_replays','version_probes','canonical_key_updates')) and run['canonical_activation'] is False)
    C('original.stages_unchanged',run['stages']==[s for t in adm['targets'] for s in t['stages']]+[adm['failed_next_original_stage']])
    C('original.pins_exact',run['pins_sha256']==fingerprint(files['prior/thirteenth49_actual/gate_pins.json'])['sha256'])
    expected_order=['compile','official_replay','imported_audit']*2+['compile']
    C('original.ordered_stage_census',[s['stage'] for s in run['stages']]==expected_order and all(s['status']=='passed' and s['returncode']==0 for s in run['stages'][:6]) and run['stages'][6]['status']=='failed' and run['stages'][6]['returncode']==1)
    cumulative={};binary_bindings=[];allowed=['propext','Classical.choice','Quot.sound']
    for i,component in enumerate(prefix['components']):
        rawrow=component['raw_source_record'];row=component['row'];target=adm['targets'][i];module=target['module'];tag=module.rsplit('.',1)[1]
        C('prefix.original_target:'+tag,rawrow['original_target_record']==row['original_target_record']==target and rawrow['module']==row['module']==module and rawrow['original_acceptance']==prefix['authority'])
        C('prefix.trace_null:'+tag,row['trace_sha256'] is None and row['canonical_replay_key'] is None and target['trace_sha256'] is None and target['canonical_replay_key'] is None)
        C('prefix.full_public_type:'+tag,(target['original_binders'],target['original_premises'],target['conclusion_implications'],target['additional_public_premises'])==(17,14,5,0) and target['complete_source_type'].startswith('\n') and target['complete_literal_audit_type'].startswith('\n'))
        adapted=json.loads(json.dumps(rawrow))
        for role in ('source','object'):
            adapted[role]['git_blob']=rawrow[role]['git_blob_sha1'];adapted[role]['original_mode']=rawrow[role]['original_permission_mode']
        C('prefix.only_exact_resolver_aliases:'+tag,adapted==row)
        for role in ('source','audit','object'):
            path=component['product_files'][role];spec=target[role]
            if role=='object':
                local=context/'saved_objects'/Path(path).name;rawbytes=local.read_bytes()
                binary_bindings.append(dict(path=path,local_relative='saved_objects/'+local.name,crc32='%08x'%(binascii.crc32(rawbytes)&0xffffffff),**fingerprint(rawbytes)))
            else:rawbytes=files[path]
            fp=fingerprint(rawbytes)
            C('prefix.whole_product:'+tag+':'+role,all(fp[k]==spec[k]==idx[path][k] for k in ('bytes','sha256','git_blob_sha1','mode')) and '%08x'%(binascii.crc32(rawbytes)&0xffffffff)==spec['crc32'])
            C('prefix.mode_and_saved_provider:'+tag+':'+role,spec['kind']=='repository_file' and spec['repository']=='taco-jpg/p196-algorithm' and spec['commit']=='e00231b31c77f954b165b01433c7efeaf93e563e' and spec['original_zip_mode']==33188 and spec['original_permission_mode']==420 and spec['mode']=='100644')
            if role in ('source','object'):C('prefix.original_provider_fields:'+tag+':'+role,rawrow[role]==spec)
        source=texts[component['product_files']['source']];audit=texts[component['product_files']['audit']]
        C('prefix.whole_declared_types:'+tag,target['complete_source_type'] in source and target['complete_literal_audit_type'] in audit and target['public_telescope']==target['complete_source_type'].split(' :\n',1)[0]==target['complete_literal_audit_type'].split(' :\n',1)[0])
        expected_record={'module':module,'status':'passed','source_sha256':target['source']['sha256'],'audit_sha256':target['audit']['sha256'],'object_sha256':target['object']['sha256'],'trace_sha256':None,'canonical_replay_key':None,'endpoint_axioms':target['endpoint_axioms']}
        C('prefix.original_completed_target:'+tag,run['targets'][i]==expected_record and target['endpoint_axioms']=={e:allowed for e in target['endpoints']})
        cumulative[module.replace('.','/')+'.olean']=target['object']['sha256']
        for n,stage in enumerate(run['stages'][i*3:i*3+3]):
            post=stage['postcheck'];runtime=post['runtime'];logpath=runpath.rsplit('/',1)[0]+'/'+stage['log'];log=files[logpath]
            C(f'prefix.stage_log:{i}:{n}',stage['module']==module and fingerprint(log)['sha256']==stage['log_sha256'] and stage['seconds']>0)
            C(f'prefix.stage_runtime:{i}:{n}',runtime['status']=='passed' and runtime['manifest_sha256']==pins['runtime']['inventory']['sha256'] and runtime['actual_entries']==5151 and runtime['declared_records']==5145 and runtime['declared_regular_files']==4672 and len(runtime['hydrator_parent_directories'])==6 and runtime['expected_records_sha256']==runtime['actual_records_sha256'] and all(runtime[k]==[] for k in ('missing','extra','changed')))
            C(f'prefix.cumulative_original_objects:{i}:{n}',post['new_object_hashes']==cumulative and post['accepted_import_count']==post['actual_link_count']==49 and post['restored_objects']=={'status':'passed','count':49} and post['mode_failures']==[] and post['failures']==[])
            if stage['stage']=='official_replay' or (i==0 and stage['stage']=='compile'):C(f'prefix.expected_empty_log:{i}:{n}',log==b'')
            else:
                parsed=re.fullmatch("'"+re.escape(target['endpoints'][0])+r"' depends on axioms:\s*\[(.*?)\]\s*",log.decode('utf-8'),re.DOTALL)
                C(f'prefix.complete_axiom_log:{i}:{n}',parsed is not None and [x.strip() for x in parsed.group(1).split(',')]==allowed and b'sorryAx' not in log)
    last=run['stages'][-1];failedlog=files[runpath.rsplit('/',1)[0]+'/'+last['log']]
    C('original.failed_last_log',len(failedlog)==12145 and fingerprint(failedlog)['sha256']==last['log_sha256']=='2f54f269f1111034ce22a37831bcf984c8740dc2b8bef88e50aeea5b08b2d3bf')
    C('original.prefix_survives_failure',last['postcheck']['new_object_hashes']==cumulative and last['postcheck']['accepted_import_count']==49 and last['postcheck']['runtime']['actual_entries']==5151)
    C('original.only_two_objects_in_selected_custody',set(cumulative)=={p.split('/objects/',1)[1] for p in idx if p.startswith('actual49_attempt/') and '/objects/' in p})
    C('admission.alias_documentation',J('PREFIX_PROVIDER_ADAPTER.json')['records']==[{'original_record':x['raw_source_record'],'operative_record':x['row']} for x in prefix['components']])
    # Literal schema/type joins are checked from the source, not inferred from titles.
    target=pins['targets'][0];ep=J('ENDPOINTS.json')['endpoints'][0];contract=J('TARGET_CONTRACTS.json')['targets'][0]
    authority=pins['source_authorities'][target['module']];review=J(authority['file']);public=J(authority['public_file'])
    source=texts[target['source_file']];audit=texts[target['audit_file']];short=target['endpoints'][0].rsplit('.',1)[1]
    literal=source.split('theorem '+short,1)[1].split(' := by',1)[0];audit_literal=audit.split('\nexample',1)[1].split(' :=',1)[0];telescope=literal.split(' :\n',1)[0]
    C('source.exact_genuine_schema',review['schema']==1 and review['status']=='PASS_UNCOMPILED' and review['candidate']['commit']=='8e3e37b5dac881c40c34d7fa38b398f17c3b6fc7' and review['native_acceptance'] is False and review['static_verification']['check_count']==448 and review['static_verification']['failed']==0)
    C('source.real_receipt_identity',len(files[authority['file']])==35311 and fingerprint(files[authority['file']])['sha256']=='7fa37bf624acc33dd5127e846e4f956edfa22243cdf1413d1364d6d9611ca4fe' and files[authority['file']]==files['current_review/INDEPENDENT_SOURCE_REVIEW.json'])
    C('source.exact_module_endpoint',review['module']==public['module']==ep['module']==target['module']==contract['module'] and review['endpoint']==public['endpoint']==ep['endpoint']==target['endpoints'][0]==contract['endpoint'])
    C('source.full_type_initial_lf',literal.startswith('\n') and not literal.startswith('\n\n') and audit_literal.startswith('\n') and not audit_literal.startswith('\n\n'))
    C('source.full_source_type',literal==review['complete_source_type']==review['full_type']==public['complete_source_type']==ep['literal_type'])
    C('source.full_literal_audit_type',audit_literal==review['complete_literal_audit_type']==review['full_literal_type']==public['complete_literal_audit_type']==ep['audit_literal_type'])
    C('source.telescope_exact',telescope==review['public_telescope']==public['public_telescope']==ep['public_telescope']==audit_literal.split(' :\n',1)[0])
    C('source.original17_14_five',all((x['original_binders'],x['original_premises'],x['conclusion_implications'])==(17,14,5) for x in (review,public,ep)) and review['new_universal_premises']==0)
    C('source.full_type_hashes',fingerprint(literal)['sha256']==ep['literal_type_sha256'] and fingerprint(audit_literal)['sha256']==ep['audit_literal_type_sha256'])
    C('source.current51_scope',review['exact_source_scope']=={'new_modules':1,'endpoints':1} and review['current_source_scope']=={'accepted_inputs':51,'pending_inputs':0,'new_modules':1,'endpoints':1,'prospective_native_stages':3} and review['exact_closure']=={'accepted_inputs':51,'new_modules':1,'total_nodes':52,'project_edges':88,'standard_edges':5})
    for role in ('source','audit'):
        fp=fingerprint(files[target[role+'_file']]);C('source.full_identity:'+role,all(fp[k]==review[role][k] for k in fp) and fp['sha256']==target[role+'_sha256'] and fp['bytes']==target[role+'_bytes'])
        imported=re.findall(r'(?m)^import\s+(\S+)\s*$',texts[target[role+'_file']]);C('source.exact_imports:'+role,imported==target[role+'_imports']==review[role+'_imports'])
    C('source.audited_name',re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',audit)==target['endpoints'] and contract['audit_print_axioms']==1 and len(re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',source))==contract['compile_print_axioms'])
    C('source.accepted_boundary_join',review['current_accepted_boundary']==J('CURRENT_NATIVE_ADMISSION_BINDING.json') and review['current_accepted_boundary']['sha256']==fingerprint(files['accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json'])['sha256'])
    delta=J('current_review/EXACT_SOURCE_INVERSE.json');before=texts['current_source/original_source/FourteenthSupport.lean.txt'];forward=before;backward=source
    C('source.thirteen_inverse_spans',len(delta['spans'])==13 and fingerprint(before)==delta['before'] and fingerprint(source)==delta['after'])
    for i,s in enumerate(sorted(delta['spans'],key=lambda x:x['old_character_offset'],reverse=True)):
        pos=s['old_character_offset'];C(f'source.forward_span:{i}',forward[pos:pos+len(s['before'])]==s['before'] and len(before[:pos].encode('utf-8'))==s['old_byte_offset']);forward=forward[:pos]+s['after']+forward[pos+len(s['before']):]
    for i,s in enumerate(sorted(delta['spans'],key=lambda x:x['new_character_offset'],reverse=True)):
        pos=s['new_character_offset'];C(f'source.inverse_span:{i}',backward[pos:pos+len(s['after'])]==s['after'] and len(source[:pos].encode('utf-8'))==s['new_byte_offset']);backward=backward[:pos]+s['before']+backward[pos+len(s['after']):]
    C('source.complete_forward_inverse',forward==source and backward==before)
    C('source.old_failed_top_level_preserved',before==texts['sources/OuterElevenTenEightEighteenFourteenthSupport.lean.txt'] and files[target['audit_file']]==files['audits/OuterElevenTenEightEighteenFourteenthSupport.lean.txt'])
    closure=J('EXACT_SOURCE_CLOSURE.json');graph=closure['graph'];accepted={r['module']:r['imports'] for r in newimports}
    C('closure.exact52_graph',graph==dict(accepted,**{target['module']:target['source_imports']}) and len(graph)==52 and target['module'] not in accepted)
    edges=[(m,n) for m,imports in graph.items() for n in imports]
    C('closure.counts88_5',sum(n.startswith('P196.') for _,n in edges)==88 and sum(n.startswith('Std') for _,n in edges)==5 and all(n in graph or n.startswith('Std') for _,n in edges))
    for m,imports in accepted.items():C('closure.accepted_edges:'+m,graph[m]==imports and all(n in accepted or n.startswith('Std') for n in imports))
    seen=set();active=set()
    def visit(m):
        if m in active:return False
        if m in seen:return True
        active.add(m)
        good=all(visit(n) for n in graph[m] if n in graph)
        active.remove(m);seen.add(m);return good
    C('closure.acyclic_reachable',visit(target['module']) and len(seen)==52)
    C('closure.original49_resolution',closure['original49_rows_and_providers_unchanged'] is True and closure['prefix_restore_only'] is True and closure['historical_source_freeze_metadata_preserved'] is True)
    resolution=J('PREFIX_DEPENDENCY_ADMISSION_RESOLUTION.json')
    C('resolution.historical_labels_preserved',resolution['native_acceptance_of_new_target'] is None and resolution['source_candidate_pending_label_preserved'] is True and resolution['historical_source_freeze_labels_unchanged'] is True and resolution['aggregate_failed'] is True and resolution['accepted_prefix_only'] is True)
    # Current grafts are reconstructed against independent raw immutable Git trees.
    for map_name,prefix_name,raw_name,count in [('CURRENT_EQUALITIES_SOURCE_BINDINGS.json','current_source','source_packet',11),('CURRENT_EQUALITIES_REVIEW_BINDINGS.json','current_review','source_review_packet',20),('PREFIX_ADMISSION_BODY_BINDINGS.json','accepted_prefix','prefix_admission_packet',4)]:
        bodymap=J(map_name);g=G(raw_name);gidx={r['path']:r for r in g['tree'] if r['type']=='blob'}
        C('graft.raw_domain:'+prefix_name,len(bodymap['rows'])==len(gidx)==count and bodymap['current_prefix']==prefix_name+'/' and build_tree(bodymap['rows'])[0]==g['sha'])
        for row in bodymap['rows']:
            p=prefix_name+'/'+row['path'];a=gidx[row['path']]
            C('graft.current_whole:'+p,all(row[k]==idx[p][k]==fingerprint(files[p])[k] for k in ('bytes','sha256','git_blob_sha1','mode')) and (row['bytes'],row['mode'],row['git_blob_sha1'])==(a['size'],a['mode'],a['sha']))
    def named(tree,name):return next(r for r in tree['tree'] if r['path']==name)
    for stem,expected_commit,expected_packet,name in [('source_review','4c4e9d8ac0ec8852a2d350f1abe45b4b59a00306','4f247a94c1585374764e2f86e7b2ae9850bf2f3e','f86-eight18-fourteenth-equalities-independent-source-review-20261225'),('prefix_admission','80cb2942d676005f5e678a35b413d922b9d90b7a','2348f6bf84c5c35183315dfc9d346c3f3993ec88','f86-eight18-thirteenth-exclusion-original-native-acceptance-20261225')]:
        c=G(stem+'_commit');r=G(stem+'_root');r2=G(stem+'_research');r3=G(stem+'_checkpoints')
        C('graft.raw_commit_spine:'+stem,c['sha']==expected_commit and c['tree']['sha']==r['sha'] and named(r,'research')['sha']==r2['sha'] and named(r2,'checkpoints')['sha']==r3['sha'] and named(r3,name)['sha']==expected_packet)
        for label,obj in [('root',r),('research',r2),('checkpoints',r3)]:C('graft.raw_tree_hash:'+stem+':'+label,tree_identity(obj['tree'])==obj['sha'])
    C('graft.source_candidate_same_ancestor',named(G('source_review_checkpoints'),'f86-eight18-fourteenth-equalities-source-20261225')['sha']==G('source_packet')['sha'] and [x['sha'] for x in G('source_review_commit')['parents']]==['8e3e37b5dac881c40c34d7fa38b398f17c3b6fc7'])
    # Exact byte boundaries for the cache unit were clarified without a candidate edit.
    wd=J('EQUALITIES_WORKFLOW_DELTA.json')['groups'][6];C('cache.unit_suffix',wd['after'].endswith(wd['before']))
    inserted=wd['after'][:-len(wd['before'])];unit=inserted[:-1];transport=J('PREFIX_CACHE_TRANSPORT_BINDING.json')
    C('cache.exact_8615_unit',inserted.endswith('\n\n') and len(unit.encode())==8615 and fingerprint(unit)['sha256']==transport['unit_sha256']=='6ef7f832d728e0e6f5905c957480532347777e2f4c9828cc148aae69ca67591e' and fingerprint(unit)['git_blob_sha1']=='54bf89b860f58c8705ab517f914e916aaa044f8e')
    prefix_json=unit.split("PREFIX_ROWS = json.loads(r'''",1)[1].split("''')",1)[0];selected_rows=json.loads(prefix_json)
    C('cache.exact_two_provider_rows',selected_rows==[{'module':x['row']['module'],'expected':{r:x['row'][r] for r in ('source','object')},'files':{r:x['product_files'][r] for r in ('source','object')}} for x in prefix['components']])
    C('cache.exact_counts_and_no_acquisition',transport['old_cache_payloads']==12 and transport['new_cache_payloads']==4 and transport['new_provider_requests']==transport['native_execution']==0 and transport['manifest_rows']==[49,50])
    cache_guards=['payloads.is_dir() and {p.name for p in payloads.iterdir()} == before_names','object_identity(raw, old_spec)','stat.S_IMODE(path.lstat().st_mode) == 0o444','matches[0][0] == 49 + offset','row[role] for role in ("source", "object")','os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW','os.fchmod(output.fileno(), 0o444)','os.fsync(output.fileno())','object_identity(actual, expected)','before_names | {r["sha256"] for r in selected["expected"].values()}','"new_provider_requests": 0','"new_object_admission": False']
    for i,g in enumerate(cache_guards):C(f'cache.reviewed_guard:{i}',g in unit)
    C('cache.no_network_process_calls',all(x not in unit for x in ('urlopen(','.request(','subprocess.','Popen(','exec(','eval(')))
    projection=J('EQUALITIES_PROJECTION_CONTRACT.json');C('projection.nine_members',len(projection['paths'])==projection['member_count']==9)
    C('projection.unchanged_limits',projection['max_member_bytes']==projection['max_aggregate_bytes']==16777216 and projection['sealed_zip_before_projection'] is True and projection['projection_failure_preserves_complete_zip'] is True)
    for path,spec in projection['paths'].items():
        C('projection.exact_member:'+path,path in workflow)
        if spec is not None:C('projection.current_source_or_audit:'+path,spec in ({'bytes':target['source_bytes'],'sha256':target['source_sha256']},{'bytes':target['audit_bytes'],'sha256':target['audit_sha256']}) and str(spec['bytes']) in workflow and spec['sha256'] in workflow)
    C('projection.actual_upload_label',projection['actual_upload_label']=='f86-eight18-zero-tail-${{ github.run_id }}-${{ github.run_attempt }}' and projection['actual_upload_label'] in workflow)
    C('workflow.permissions',re.search(r'(?m)^permissions:\n  contents: read\s*$',workflow) is not None and 'workflow_dispatch' not in workflow and 'pull_request:' not in workflow)
    C('workflow.only_root_route',pins['proposed_branch'] in workflow and 'branches:' in workflow and pins['proposed_workflow'].startswith('.github/workflows/') and 'github.run_attempt' in workflow)
    for text in ['record["native_processes_started"] == 3','record["native_launch_attempts"] == 3','"canonical_activation": False']:
        C('native.reviewed_scope_guard:'+text,text in code)
    C('native.single_target_loop','and len(targets) == 1' in code and 'source_review["native_acceptance"] is False' in code and 'stage(target, "compile"' in native(code) and 'stage(target, "official_replay"' in native(code) and 'stage(target, "imported_audit"' in native(code))
    C('native.full_review_required','review["approved_immutable_input_sha256"]' in code and 'review["approved_code_sha256"]' in code and 'review["approved_limits"]' in code and 'review["approved_operative_closure"]' in code)
    C('native.same_object_bound','object_sha256' in native(code) and 'sha256' in native(code) and 'postcheck' in native(code))
    # Outside-packet tree preservation and reviewed preparation limitations.
    for cur,oldname,allowed_path in [('current_root','parent_root','research'),('current_research','parent_research','checkpoints'),('current_checkpoints','parent_checkpoints','f86-eight18-fourteenth-equalities-native-20261225')]:
        a=G(cur);b=G(oldname);project=lambda o:{r['path']:(r['mode'],r['type'],r['sha']) for r in o['tree'] if r['path']!=allowed_path}
        C('raw.outside_unchanged:'+cur,project(a)==project(b));C('raw.tree_hash:'+cur,tree_identity(a['tree'])==a['sha']);C('raw.tree_hash:'+oldname,tree_identity(b['tree'])==b['sha'])
    C('raw.current_full_path_spine',G('current_root')['sha']==commit['tree']['sha'] and named(G('current_root'),'research')['sha']==G('current_research')['sha'] and named(G('current_research'),'checkpoints')['sha']==G('current_checkpoints')['sha'] and named(G('current_checkpoints'),'f86-eight18-fourteenth-equalities-native-20261225')['sha']==raw['sha'])
    C('raw.parent_full_path_spine',G('parent_commit')['sha']==commit['parents'][0]['sha'] and G('parent_commit')['tree']['sha']==G('parent_root')['sha'] and named(G('parent_root'),'research')['sha']==G('parent_research')['sha'] and named(G('parent_research'),'checkpoints')['sha']==G('parent_checkpoints')['sha'])
    history=J('EQUALITIES_PRESEAL_CORRECTION.json');initial=J('author_history/preseal/FAILED_AUTHOR_DATA_CHECKS_01.json')
    C('history.author_failure_preserved',history['initial_check_count']==29417 and len(history['failed_records'])==2 and len(history['changes'])==2 and history['source_audit_controller_workflow_unchanged'] is True and history['old_original_paths_retained'] is True and initial['check_count']==29417)
    C('history.fence1_milestone_preserved',J('author_history/early/ACTUAL_NATIVE_CLAIM.json')['task']['fence']==1)
    authorraw=(context/'AUTHOR_DATA_REPRODUCED.json').read_bytes();author=json.loads(authorraw)
    C('author.current_full29429_report',authorraw==files['EQUALITIES_AUTHOR_DATA_CHECKS.json'] and author['check_count']==29429 and author['failed']==[])
    finalization=J('FINALIZATION_CONTRACT.json');C('finalization.root_only',finalization['scope']==pins['new_scope'] and finalization['limits']==pins['limits'] and finalization['prefix_restore_only'] is True and finalization['old_accepted_proof_processes']==0 and 'Root alone' in finalization['allowed_root_finalization']['active_workflow'])
    C('finalization.no_execution_in_review',all(v==0 for v in finalization['author_execution_counts'].values()))
    C('checks.unique_ids',len({r['check'] for r in checks})==len(checks))
    failed=[r for r in checks if not r['passed']]
    return {'schema':1,'status':'PASS_EQUALITIES51_INDEPENDENT_DATA' if not failed else 'FAIL_EQUALITIES51_INDEPENDENT_DATA','candidate':'842c2faccd7452b5d38c029ff7a3e2a1100afa0e','check_count':len(checks),'failed':len(failed),'checks':checks,'failed_checks':failed,'whole_current_text_count':len(files),'whole_current_text_bytes':sum(len(v) for v in files.values()),'actual_git_rows':len(rows),'saved_original_binary_bindings':binary_bindings,'author_report_byte_exact':authorraw==files['EQUALITIES_AUTHOR_DATA_CHECKS.json'],'author_report':fingerprint(authorraw),'execution':{'controller':0,'project_helper':0,'Python_AST':0,'Lean':0,'model':0,'original_endpoint':0,'ref':0}}

if __name__=='__main__':
    if len(sys.argv)!=4:raise SystemExit('usage: INDEPENDENT_DATA_CHECKER.py PACKET CONTEXT OUTPUT_JSON')
    result=verify(Path(sys.argv[1]),Path(sys.argv[2]))
    Path(sys.argv[3]).write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
    print(json.dumps({k:result[k] for k in ('status','check_count','failed','whole_current_text_count','whole_current_text_bytes','actual_git_rows')}))
    if result['failed']:print(json.dumps(result['failed_checks'],indent=2));raise SystemExit(1)
