#!/usr/bin/env python3
"""Independent saved-DATA verification. Never imports or executes project code."""
import hashlib, json, pathlib, re, sys

CANDIDATE = '398ada978e01d706435577f73d077ef0106c7a66'
PARENT = '401e6ed7b97c9fcf94b6bcca5e1bbc374c0e1fae'
TREE = '76c51475dac97e2c739cd56ddb81d7d70f0553ae'
PACKET_TREE = 'a3c812f47dce53c193be29031e47a89eb7ad125a'
BASELINE = 'b496fe94715f2c634f7a104bd5d25d176bedacca'
BASELINE_TREE = 'e694a9ca9a2a14988834b67282f8b28526b5eadd'
ROOT = 'research/checkpoints/f86-seventeenth-normalization-native-20261225'
BASE_ROOT = 'research/checkpoints/f86-fourteen-three-fifteenth-seventeenth-native-20261225'
TARGET = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport'
FIRST = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport'
SCOPE = dict(accepted_inputs=57,new_modules=1,new_endpoints=1,native_stages=3)
LIMITS = dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200,cpus=1,stack_bytes=67108864)
STATUS = 'PASS_SEVENTEENTH_NORMALIZATION57_SOURCE_CONTROL_REVIEW_INACTIVE'

def unique(pairs):
    result={}
    for k,v in pairs:
        if k in result: raise ValueError('duplicate JSON key '+k)
        result[k]=v
    return result

def parse(data): return json.loads(data,object_pairs_hook=unique)
def canon(x): return json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(',',':'))
def pretty(x): return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def fp(data):
    if isinstance(data,str): data=data.encode()
    return dict(bytes=len(data),sha256=hashlib.sha256(data).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest())
def agree(a,b,keys=('bytes','sha256','git_blob_sha1')): return all(a.get(k)==b.get(k) for k in keys)
def imports(text): return re.findall(r'^import\s+([^\s]+)\s*$',text,re.M)

def trees(rows):
    root={}
    for r in rows:
        parts=r['path'].split('/');d=root
        for part in parts[:-1]:d=d.setdefault(part,{})
        if parts[-1] in d:raise ValueError('duplicate tree path')
        d[parts[-1]]=r
    alltrees={}
    def visit(node,prefix):
        entries=[]
        for name,child in node.items():
            if 'git_blob_sha1' in child:
                entries.append((name,child['mode'],child['git_blob_sha1'],'blob'))
            else:entries.append((name,'40000',visit(child,prefix+name+'/'),'tree'))
        entries.sort(key=lambda e:(e[0]+('/' if e[3]=='tree' else '')).encode())
        data=b''.join(mode.encode()+b' '+name.encode()+b'\0'+bytes.fromhex(sha) for name,mode,sha,typ in entries)
        sha=hashlib.sha1(b'tree '+str(len(data)).encode()+b'\0'+data).hexdigest()
        alltrees[prefix.rstrip('/')]=sha
        return sha
    return visit(root,''),alltrees

def verify(packet,evidence):
    checks=[]; cache={}
    def ck(name,ok):checks.append({'id':name,'passed':bool(ok)})
    def raw(name):
        if name not in cache:
            path=packet/name
            if path.is_symlink() or not path.is_file(): raise ValueError('not regular '+name)
            cache[name]=path.read_bytes()
        return cache[name]
    def text(name):return raw(name).decode('utf-8')
    def J(name):return parse(raw(name))
    def E(name):return parse((evidence/name).read_bytes())
    rows=E('CURRENT_GIT_ROWS.json'); actual=E('ACTUAL_GIT_INPUTS.json')
    index={r['path']:r for r in rows};pins=J('gate_pins.json');req=J('CONTROL_REVIEW_REQUIREMENTS.json')
    ck('unique_sorted_2955_current_rows',len(index)==len(rows)==2955 and list(index)==sorted(index))
    ck('authenticated_current_commit_tree_parent',actual['current_commit']['sha']==CANDIDATE and actual['current_commit']['tree']['sha']==TREE and [r['sha'] for r in actual['current_commit']['parents']]==[PARENT])
    current=actual['current_packet']; oldraw=actual['baseline_packet']
    ck('whole_recursive_tree_untruncated',current['sha']==PACKET_TREE and current.get('truncated') is False and len(current['tree'])==3568)
    gitrows={r['path']:r for r in current['tree'] if r['type']=='blob'}
    ck('raw_tree_full_current_path_set',set(gitrows)==set(index))
    for r in rows:
        n=r['path'];g=gitrows.get(n,{})
        ck('safe_current_identity:'+n,not n.startswith('/') and all(x not in ('','.','..') for x in n.split('/')) and r['mode']=='100644' and type(r['bytes']) is int and r['bytes']>=0 and re.fullmatch('[a-f0-9]{64}',r['sha256']) is not None)
        ck('actual_Git_identity:'+n,(g.get('mode'),g.get('size'),g.get('sha'))==(r['mode'],r['bytes'],r['git_blob_sha1']))
        ck('operative_pin:'+n,n=='gate_pins.json' or pins['files'].get(n)==r['sha256'])
    rootsha,nested=trees(rows)
    ck('independent_packet_tree_reconstruction',rootsha==PACKET_TREE)
    for g in current['tree']:
        if g['type']=='tree':ck('nested_tree:'+g['path'],g['mode']=='040000' and nested.get(g['path'])==g['sha'])
    ck('2954_pin_set',len(pins['files'])==2954 and set(pins['files'])==set(index)-{'gate_pins.json'})
    ck('2953_immutable_set',len({n:h for n,h in pins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'})==req['immutable_approval_count']==2953)
    ck('disabled_current_claimed_scope',pins['enabled'] is False and pins['new_scope']==req['approved_scope']==SCOPE and pins['limits']==req['limits']==LIMITS)
    ck('exact_review_descriptor',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']})
    ck('exact_closure_descriptor',pins['closure']=={'file':'accepted_imports.json','sha256':pins['files']['accepted_imports.json'],'expected_import_count':57})
    ck('pending_review_not_current_approval',J('INDEPENDENT_CONTROL_REVIEW.json')['status']=='PENDING_INDEPENDENT_CURRENT_CONTROLS' and len(pins['activation_blockers'])==3)
    recipe=J('AUTHOR_DATA_INPUT_RECIPE.json');paths=recipe['paths']+[recipe['self_file']]
    ck('206_unique_ordered_whole_inputs',len(paths)==len(set(paths))==206 and recipe['self_file']=='AUTHOR_DATA_INPUT_RECIPE.json')
    whole=E('WHOLE_CURRENT_INPUTS.json');wh={r['path']:r for r in whole['rows']}
    ck('whole_coverage_exact_text_and_binary',whole['text_count']==206 and whole['binary_count']==1 and set(wh)==set(paths+recipe['binary_paths']))
    for n in paths+recipe['binary_paths']:
        f=fp(raw(n));ck('independent_whole_body:'+n,agree(f,index[n]) and agree(f,wh[n]))
        if n in paths:text(n)
        if n.endswith('.json'):J(n)
    ck('own_reproduction_byte_exact',raw('AUTHOR_DATA_CHECKS.json')==(evidence/'REPRODUCED_AUTHOR_DATA.json').read_bytes())
    ar=J('AUTHOR_DATA_CHECKS.json')
    ck('all15137_author_records_pass',ar['check_count']==len(ar['checks'])==15137 and ar['failed']==0 and ar['failed_checks']==[] and all(x['passed'] is True for x in ar['checks']))
    ck('author_records_unique',len({x['id'] for x in ar['checks']})==15137)
    for k in ('controller_execution','project_helper_execution','AST_execution','model_execution','original_requests','ref_actions'):ck('author_no_'+k,ar[k]==0)
    ck('author_report_actual_identity',agree(fp(raw('AUTHOR_DATA_CHECKS.json')),index['AUTHOR_DATA_CHECKS.json']))
    baseline=J('BASELINE56_PRESERVATION.json');oldpins=J('original56/gate_pins.json');oldreview=J('original56/INDEPENDENT_CONTROL_REVIEW.json')
    oldgit={r['path']:r for r in oldraw['tree'] if r['type']=='blob'}
    ck('2813_raw_baseline_bound',oldraw['sha']==BASELINE_TREE and oldraw.get('truncated') is False and len(oldgit)==2813 and baseline['head']==BASELINE and baseline['packet_tree']==BASELINE_TREE)
    ck('2813_baseline_tree_rebuilt',trees(baseline['rows'])[0]==BASELINE_TREE and nested['original56']==BASELINE_TREE)
    for r in baseline['rows']:
        n=r['path'];now=index.get('original56/'+n,{});g=oldgit.get(n,{})
        ck('old_actual_Git_identity:'+n,(r['mode'],r['bytes'],r['git_blob_sha1'])==(g.get('mode'),g.get('size'),g.get('sha')))
        ck('all_old_fields_preserved:'+n,agree(now,r,('mode','bytes','sha256','git_blob_sha1')) and (n=='gate_pins.json' or oldpins['files'].get(n)==r['sha256']))
    bc=J('BASELINE_CONTRACT.json')
    ck('baseline_review_exact_full_body',agree(fp(raw(bc['review_file'])),bc['review']) and oldreview['status']=='PASS_FOURTEEN_THREE_FIFTEENTH_SEVENTEENTH56_SOURCE_CONTROL_REVIEW_INACTIVE')
    ck('baseline_pins_exact_full_body',agree(fp(raw(bc['pins_file'])),bc['pins']) and oldpins['enabled'] is True)
    ck('prior_approval_complete_immutable_map',oldreview['approved_immutable_input_sha256']=={n:h for n,h in oldpins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'})
    ck('prior_workflow_handoff_scope_limits',oldreview['approved_scope']==oldpins['new_scope']==bc['scope'] and oldreview['approved_limits']==LIMITS and oldreview['approved_workflow_sha256']==oldpins['files']['WORKFLOW.yml'] and oldreview['approved_input_handoff_sha256']==oldpins['files']['ACCEPTED56_HANDOFF.json'])
    for n,h in oldreview['approved_code_sha256'].items():ck('prior_code_binding:'+n,oldpins['files'][n]==h and index['original56/'+n]['sha256']==h)
    for n in req['code_files']:ck('whole_current_code:'+n,fp(raw(n))['sha256']==req['approved_code_sha256'][n]==pins['files'][n])
    ck('eight_current_code_files',len(req['code_files'])==len(set(req['code_files']))==8)
    for n in ('runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json'):ck('unchanged_helper_inventory:'+n,raw(n)==raw('original56/'+n))
    ck('entire_runtime_contract_unchanged',pins['runtime']==oldpins['runtime'] and pins['runtime']['actual_runtime_entry_count']==5151 and pins['runtime']['inventory_entry_count']==5145)
    for name,currentfile,count in [('CONTROLLER_DELTA.json','run_gate.py',8),('WORKFLOW_DELTA.json','WORKFLOW.yml',7)]:
        d=J(name);before=text('original56/'+currentfile);after=text(currentfile);v=before
        ck(name+':whole_inputs',d['baseline_head']==BASELINE and len(d['groups'])==count and agree(fp(before),d['before']) and agree(fp(after),d['after']))
        for i,g in enumerate(d['groups']):
            ck(name+':forward_count:'+str(i),v.count(g['before'])==g['count']);v=v.replace(g['before'],g['after'])
        ck(name+':whole_forward',v==after)
        for i,g in enumerate(reversed(d['groups'])):
            ck(name+':reverse_count:'+str(i),v.count(g['after'])==g['count']);v=v.replace(g['after'],g['before'])
        ck(name+':whole_inverse',v==before)
    config=J('CONFIG_DELTA.json');ck('seven_configuration_inverses',len(config['groups'])==7)
    for g in config['groups']:
        n=g['path'];before=text(g['baseline_file']);after=text(n);v=before.splitlines(keepends=True)
        ck('configuration_whole_inputs:'+n,agree(fp(before),g['before']) and agree(fp(after),g['after']))
        for i,d in enumerate(reversed(g['changes'])):
            ck('configuration_forward_span:'+n+':'+str(i),''.join(v[d['old_start_line']:d['old_end_line']])==d['before']);v[d['old_start_line']:d['old_end_line']]=d['after'].splitlines(keepends=True)
        ck('configuration_whole_forward:'+n,''.join(v)==after);v=after.splitlines(keepends=True)
        for i,d in enumerate(reversed(g['changes'])):
            ck('configuration_inverse_span:'+n+':'+str(i),''.join(v[d['new_start_line']:d['new_end_line']])==d['after']);v[d['new_start_line']:d['new_end_line']]=d['before'].splitlines(keepends=True)
        ck('configuration_whole_inverse:'+n,''.join(v)==before)
    pd=J('PIN_SCOPE_DELTA.json');excluded=set(pd['excluded_exact_fields'])
    ck('pin_projection_exact_two_exclusions',excluded=={'files','control_review'})
    ck('whole_old_pin_scope',pd['before']=={k:v for k,v in oldpins.items() if k not in excluded})
    ck('whole_current_pin_scope',pd['after']=={k:v for k,v in pins.items() if k not in excluded})
    body=J('BODY_BINDINGS.json');ck('five_recursive_seals_only',body['excluded_recursive_seals']==['gate_pins.json','AUTHOR_DATA_CHECKS.json','BODY_BINDINGS.json','PACKET_MANIFEST.json','AUTHOR_DATA_INPUT_RECIPE.json'])
    ck('2950_bindings_exact_partition',len(body['rows'])==2950 and {r['path'] for r in body['rows']}==set(index)-set(body['excluded_recursive_seals']))
    for r in body['rows']:ck('body_map_identity:'+r['path'],r==index[r['path']])
    for graft in J('AUTHOR_INPUT_BINDINGS.json')['source_review_and_admission_grafts']:
        pref=graft['prefix'];ck('whole_graft_tree:'+pref,len(graft['rows'])==graft['file_count'] and trees(graft['rows'])[0]==graft['packet_tree']==nested[pref])
        for r in graft['rows']:ck('graft_identity:'+pref+'/'+r['path'],agree(r,index[pref+'/'+r['path']],('mode','bytes','sha256','git_blob_sha1')))
    origin=E('AUTHORITY_ORIGIN_READS.json');ck('four_genuine_whole_origin_reads',len(origin['reads'])==4)
    for r in origin['reads']:ck('genuine_origin_join:'+r['local_file'],r['status']=='whole_origin_body_pass' and agree(fp(raw(r['local_file'])),r) and agree(r['observed'],r))
    return_finish = (checks,cache,ck,raw,text,J,E,index,pins,req,oldpins,oldreview,ar,actual,nested)
    return verify_semantics(packet,evidence,return_finish)

def verify_semantics(packet,evidence,state):
    checks,cache,ck,raw,text,J,E,index,pins,req,oldpins,oldreview,ar,actual,nested=state
    sr=J('source_review/INDEPENDENT_SOURCE_REVIEW.json');binding=J('source_review/INDEPENDENT_BINDINGS.json');auth=J('root_source_authentication/ROOT_SOURCE_AUTHENTICATION.json')
    target=pins['targets'][0];ep=J('ENDPOINTS.json')['endpoints'][0];src=text(target['source_file']);audit=text(target['audit_file'])
    source_type=src.split('theorem '+sr['endpoint'].rsplit('.',1)[1],1)[1].split(' := by',1)[0]
    audit_type=audit.split('\nexample',1)[1].split(' :=',1)[0]
    ck('one_current_source_candidate',len(pins['targets'])==1 and target['module']==TARGET and sr['candidate']==binding['candidate'] and sr['candidate']['commit']=='d83c83c857fe4a57c31ea5ef278da8003885bf6b')
    ck('genuine_current_source_schema',sr['schema']==1 and sr['status']=='PASS_UNCOMPILED' and sr['exact_source_scope']=={'new_modules':1,'endpoints':1} and sr['static_verification']['check_count']==926 and sr['static_verification']['failed']==0)
    ck('genuine_source_root_authentication',auth['status']=='PASS_ROOT_GENUINE_SEVENTEENTH_REPAIR_SOURCE_AUTHENTICATION' and auth['genuine_source_review']['commit']=='bb5b9bc9fb8805b9721b9e42b3ec82c36f0b7d21' and auth['root_actual_data_reproduction']['checks']==926 and auth['root_actual_data_reproduction']['all_ordered_records_byte_identical'] is True)
    ck('source_not_native_admission',sr['native_acceptance'] is None and sr['new_object'] is None and auth['current_source_compiled'] is False and auth['native_acceptance'] is False and ep['native_acceptance'] is None)
    ck('whole_source_exact_genuine_binding',agree(fp(src),sr['source']) and sr['source']['bytes']==68629 and target['source_sha256']==fp(src)['sha256'])
    ck('whole_audit_exact_genuine_binding',agree(fp(audit),sr['audit']) and sr['audit']['bytes']==10750 and target['audit_sha256']==fp(audit)['sha256'])
    ck('complete_public_source_type',source_type==sr['complete_source_type']==sr['full_type']==auth['complete_source_type']==ep['literal_type'])
    ck('complete_literal_audit_type',audit_type==sr['complete_literal_audit_type']==sr['full_literal_type']==auth['complete_literal_audit_type']==ep['audit_literal_type'])
    ck('original17_14_five_no_extra_premise',(ep['explicit_arguments'],ep['proof_premises'],ep['conclusion_implications'],ep['additional_public_premises'])==(17,14,5,0) and (sr['original_binders'],sr['original_premises'],sr['original_conclusion_implications'],sr['new_public_premises'])==(17,14,5,0))
    ck('whole_public_telescope_preserved',sr['public_telescope']==ep['public_telescope'] and source_type.startswith(ep['public_telescope']) and audit_type.startswith(ep['public_telescope']))
    ck('full_audit_unchanged_from_failed_actual',audit==text('original56/second_source/FullTypeAudit.lean.txt'))
    ck('exact_source_and_audit_imports',imports(src)==target['source_imports']==[FIRST] and imports(audit)==target['audit_imports']==[TARGET])
    ck('one_print_endpoint_contract',re.findall(r'^#print axioms\s+(\S+)\s*$',src,re.M)==[target['endpoints'][0].rsplit('.',1)[1]] and ('namespace '+TARGET+'\n') in src and re.findall(r'^#print axioms\s+(\S+)\s*$',audit,re.M)==target['endpoints'] and len(target['endpoints'])==1)
    a=J('accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json');admitted=a['targets'][0];component=J('ONE_ACCEPTED_COMPONENT.json');record=component['accepted_record']
    ck('first_only_genuine_native_admission',a['status']=='GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION' and type(a['accepted_modules']) is int and a['accepted_modules']==a['accepted_endpoints']==1 and a['accepted_inputs_before']==56 and a['branch_closure_count_after']==57 and a['global_union_count_claimed'] is False and admitted['module']==FIRST)
    ck('whole_prefix_admission_pin',fp(raw('accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json'))['sha256']=='ac601c6424e01a5a3e5803c2a89404be145e5d1d71e068d423c8e2a010976bd1')
    ck('23835_root_original_DATA_checks',a['root_data_review']['checks']==23835 and a['root_data_review']['failed']==0 and a['root_data_review']['root_actual_reproduction_exact'] is True)
    original=a['original_run'];saved='accepted_custody/original/r64-fourteen-three-fifteenth-seventeenth-native/';run=J(saved+'evidence/run.json')
    ck('failed_aggregate_original_identity',(original['head'],original['run'],original['job'],original['attempt'])==(BASELINE,52036712608,160895761513,1) and original['aggregate_status']=='failure' and run['status']=='failed' and run['source_commit']==BASELINE)
    ck('original_LOG1_ART0_qualifications',original['LOG']['attempts_by_Root']==1 and original['LOG']['closed'] is True and original['ART']['attempts']==0 and original['ART']['complete_original_archive_read'] is False and a['original_selected_custody']['full_ZIP_acquired'] is False)
    ck('full_original_receipt_pin',agree(fp(raw(saved+'evidence/run.json')),a['native_receipt']) and run['pins_sha256']==fp(raw('original56/gate_pins.json'))['sha256'])
    expected=[(FIRST,'compile',0),(FIRST,'official_replay',0),(FIRST,'imported_audit',0),(TARGET,'compile',1)]
    ck('actual_four_starts_three_success_one_failure',[(s['module'],s['stage'],s['returncode']) for s in run['stages']]==expected and run['native_processes_started']==run['native_launch_attempts']==4 and len(run['targets'])==1 and admitted['stages']==run['stages'][:3])
    ck('actual_old_native_counters_unchanged',all(run[k]==0 for k in ['old_source_compilations','old_replays','version_probes','canonical_key_updates']) and run['canonical_activation'] is False)
    ck('runtime_original_unknown_fields_preserved',run['runtime']==pins['runtime'] and run['original_compiler_binary_sha256'] is None and run['original_full_std_inventory'] is None and run['original_unknown_runtime_fields_preserved'] is True)
    accepted=J('accepted_imports.json');oldaccepted=J('original56/accepted_imports.json')
    ck('57_exact_old56_plus_one_admitted_prefix',len(accepted['imports'])==57 and accepted['imports']==oldaccepted['imports']+[record])
    for i,r in enumerate(oldaccepted['imports']):ck('accepted_original_record:'+str(i),r==accepted['imports'][i])
    for k in ['providers','records','project_prefixes','standard_imports','pending_roots','context_conflicts','pending_producers']:ck('historical_manifest_field:'+k,accepted[k]==oldaccepted[k])
    for k,v in oldaccepted.items():
        if k.endswith('_extension_authority'):ck('historical_extension_authority:'+k,accepted[k]==v)
    ck('one_new_accepted_root',accepted['accepted_roots']==oldaccepted['accepted_roots']+[FIRST])
    ck('exact_authority_extension',accepted['authority']==dict(oldaccepted['authority'],historical56_authority_unchanged=True,current_extension='three_fifteenth_extension_authority'))
    ck('exact_prefix_descriptor_provenance',component['root_acceptance_commit']=='92a91a0a44cc529becde2a4264195cfdf4ea61db' and record['original_acceptance']['original_target_record']==admitted and record['original_acceptance']['failed_next']==a['failed_next'] and record['imports']==admitted['source_imports'])
    old_snapshot={r['module'].replace('.','/')+'.olean':r['object']['sha256'] for r in oldaccepted['imports']};hashes={FIRST.replace('.','/')+'.olean':admitted['object']['sha256']}
    ck('full_old56_snapshot',run['accepted_import_snapshot']==old_snapshot and len(old_snapshot)==run['accepted_import_count']==56)
    axioms=['propext','Classical.choice','Quot.sound'];endpoint=admitted['endpoints'][0]
    ck('first_only_original_full_type_axioms',(admitted['original_binders'],admitted['original_premises'],admitted['conclusion_implications'],admitted['additional_public_premises'])==(17,14,5,[]) and admitted['endpoint_axioms']==run['targets'][0]['endpoint_axioms']=={endpoint:axioms})
    controller=text('run_gate.py')
    guard_lines=[
        'and (admitted["original_binders"],admitted["original_premises"],admitted["conclusion_implications"]) == (17,14,5)',
        'and type(admitted["additional_public_premises"]) is list',
        'and admitted["additional_public_premises"] == []',
    ]
    def translated_current(row):
        return (row['original_binders'],row['original_premises'],row['conclusion_implications'])==(17,14,5) and type(row['additional_public_premises']) is list and row['additional_public_premises']==[]
    def translated_old(row):
        return (row['original_binders'],row['original_premises'],row['conclusion_implications'],row['additional_public_premises'])==(17,14,5,0)
    ck('controller_accepts_actual_admitted_premise_schema',all(controller.count(g)==1 for g in guard_lines) and translated_current(admitted))
    ck('original_scalar_zero_guard_rejects_genuine_list',not translated_old(admitted))
    for i,value in enumerate([0,False,None,{},[0],['premise'],'[]',(),1]):
        row=dict(admitted,additional_public_premises=value)
        ck('exact_schema_rejects_nonempty_or_nonlist:'+str(i),not translated_current(row))
    for key,value in [('original_binders',16),('original_premises',13),('conclusion_implications',4)]:
        ck('counts_remain_strict:'+key,not translated_current(dict(admitted,**{key:value})))
    delta=J('ADMISSION_SCHEMA_GUARD_DELTA.json');prior=text('history/401e6_schema_mismatch/run_gate.py')
    ck('single_schema_guard_change',delta['prior_candidate']==PARENT and delta['file']=='run_gate.py' and len(delta['groups'])==1 and agree(fp(prior),delta['before']) and agree(fp(controller),delta['after']))
    g=delta['groups'][0]
    ck('schema_guard_whole_forward',g['count']==1 and prior.count(g['before'])==1 and prior.replace(g['before'],g['after'])==controller)
    ck('schema_guard_whole_inverse',controller.count(g['after'])==1 and controller.replace(g['after'],g['before'])==prior)
    defect=J('STATIC_ADMISSION_SCHEMA_DEFECT.json')
    ck('original_defect_not_fictional_native_failure',defect['candidate']==PARENT and defect['actual_projection']=={k:admitted[k] for k in ['original_binders','original_premises','conclusion_implications','additional_public_premises']} and defect['old_scalar_zero_guard_accepts_actual'] is False and defect['actual_native_attempts_from_old_candidate']==0 and defect['current_control_approval'] is None)
    ck('defect_exact_genuine_receipt',agree(fp(raw(defect['authority_file'])),defect['authority']) and defect['authority_commit']=='92a91a0a44cc529becde2a4264195cfdf4ea61db')
    ck('actual_null_trace_key_preserved',admitted['trace_sha256'] is admitted['canonical_replay_key'] is run['targets'][0]['trace_sha256'] is run['targets'][0]['canonical_replay_key'] is None)
    for i,stage in enumerate(run['stages']):
        pc=stage['postcheck'];rt=pc['runtime'];log=raw(saved+'evidence/'+stage['log'])
        ck('original_full_log:'+str(i),fp(log)['sha256']==stage['log_sha256'])
        ck('original_objects_guard:'+str(i),pc['status']=='passed' and pc['accepted_import_count']==pc['actual_link_count']==56 and pc['new_object_hashes']==hashes and pc['failures']==pc['mode_failures']==[] and pc['restored_objects']=={'status':'passed','count':56})
        ck('original_runtime_guard:'+str(i),rt['status']=='passed' and rt['actual_entries']==5151 and rt['declared_records']==5145 and rt['declared_regular_files']==4672 and rt['missing']==rt['extra']==rt['changed']==[] and rt['expected_records_sha256']==rt['actual_records_sha256'] and rt['manifest_sha256']==pins['runtime']['inventory']['sha256'])
        if i<3:
            ck('actual_original_command:'+str(i),{k:stage[k] for k in a['exact_native_commands'][i]}==a['exact_native_commands'][i])
            if stage['stage']=='official_replay':ck('empty_successful_original_replay',log==b'')
            else:
                m=re.fullmatch("'"+re.escape(endpoint)+r"' depends on axioms:\s*\[(.*?)\]\s*",log.decode(),re.S)
                ck('original_literal_axioms:'+str(i),m is not None and [x.strip() for x in m.group(1).split(',')]==axioms and b'sorryAx' not in log)
        else:ck('failed_diagnostics_preserved_not_admitted',len(log)==17560 and b'error:' in log and b'sorryAx' in log and agree(fp(log),a['failed_next']['complete_error_log']))
    ck('failed_successor_no_object_or_later_stage',a['failed_next_original_stage']==run['stages'][3] and a['failed_next']['object'] is None and a['failed_next']['native_acceptance'] is None and a['failed_next']['official_replay']==a['failed_next']['imported_audit']=='not_attempted')
    ck('failure_keeps_prefix_object',run['failure_postcheck']['new_object_hashes']==hashes and run['failure_postcheck']['status']==run['failure_import_modes']['status']==run['failure_runtime_postcheck']['status']=='passed')
    provider_root='research/checkpoints/f86-fourteen-three-fifteenth-seventeenth-original-intake-20261225/'
    for role in ('source','audit','object'):
        spec=admitted[role];local='accepted_custody/'+spec['path'][len(provider_root):]
        ck('actual_provider_location:'+role,spec['kind']=='repository_file' and spec['repository']=='taco-jpg/p196-algorithm' and spec['commit']=='b12865accda83f91cac2cdaa06e65a5f2dc1d9c2' and spec['path'].startswith(provider_root))
        ck('actual_provider_mode420:'+role,spec['mode']=='100644' and spec['original_zip_mode']==spec['original_permission_mode']==420)
        ck('whole_admitted_product:'+role,agree(fp(raw(local)),spec))
        if role!='audit':ck('exact_resolver_provider:'+role,record[role]==dict(spec,git_blob=spec['git_blob_sha1']))
    binary=J('CURRENT_BINARY_BINDINGS.json')['files']
    ck('only_whole_saved_prefix_binary',len(binary)==1 and binary[0]['bytes']==4708448 and binary[0]['sha256']==admitted['object']['sha256'] and agree(fp(raw(binary[0]['path'])),binary[0]))
    admitted_source=text(saved+'lean/'+FIRST.replace('.','/')+'.lean');admitted_audit=text(saved+'lean/Audits/'+FIRST.rsplit('.',1)[1]+'.lean')
    ck('whole_admitted_source_type',admitted_source.split('theorem '+endpoint.rsplit('.',1)[1],1)[1].split(' := by',1)[0]==admitted['complete_source_type'])
    ck('whole_admitted_literal_audit_type',admitted_audit.split('\nexample',1)[1].split(' :=',1)[0]==admitted['complete_literal_audit_type'])
    graph={r['module']:r['imports'] for r in accepted['imports']};full=dict(graph);full[TARGET]=target['source_imports'];closure=J('EXACT_SOURCE_CLOSURE.json')
    ck('exact58node95project5Std_graph',closure['graph']==full and closure['accepted_graph']==graph and closure['target_graph']=={TARGET:[FIRST]} and len(full)==closure['total_nodes']==58 and sum(i not in ('Std','Init') for v in full.values() for i in v)==closure['project_edges']==95 and sum(i in ('Std','Init') for v in full.values() for i in v)==closure['standard_edges']==5)
    seen=set();active=set();bad=[]
    def visit(n):
        if n in ('Std','Init') or n in seen:return
        if n in active:bad.append(('cycle',n));return
        if n not in full:bad.append(('missing',n));return
        active.add(n)
        for child in full[n]:visit(child)
        active.remove(n);seen.add(n)
    visit(TARGET);ck('complete_reachable_acyclic_cone',not bad and seen==set(full))
    order=closure['topological_order'];rank={n:i for i,n in enumerate(order)}
    ck('complete_topological_order',len(rank)==len(order)==58 and set(rank)==set(full) and all(i in ('Std','Init') or rank[i]<rank[n] for n,v in full.items() for i in v))
    ck('no_pending_accepted_inputs',closure['accepted_inputs']==57 and closure['pending_inputs']==closure['pending_admission_inputs']==0 and closure['native_acceptance'] is closure['new_object'] is None)
    return verify_operations(state,binary,target)

def verify_operations(state,binary,target):
    checks,cache,ck,raw,text,J,E,index,pins,req,oldpins,oldreview,ar,actual,nested=state
    claim=J('ACTUAL_NATIVE_CLAIM.json');task=claim['task'];final=J('FINALIZATION_CONTRACT.json')
    ck('actual_frozen_complete_f1',task==req['current_claim']==final['actual_frozen_claim'] and task=={'taskId':'p196-r64-seventeenth-normalization-native-57-1-1','agentNumber':64,'owner':'bowen','fence':1,'expiresAt':1798336768453,'status':'active','resultEventId':None,'updatedAt':1798335868453})
    ck('frozen_authority_not_live_assertion',claim['snapshot_is_not_a_live_lease_claim'] is True and final['snapshot_is_not_a_live_lease_claim'] is True and final['claim_recovery_requires_explicit_current_authority_amendment'] is True)
    ck('only_root_finalizes_and_collects',final['root_only_dispatch_and_intake'] is True and final['current_control_review'] is None and final['current_workflow_is_inactive_packet_text'] is True and final['future_preflight_required'] is True)
    ck('finalization_exact_allowed_changes',final['permitted_finalization']=={'replace_exact_pending_review':True,'enable_gate':True,'clear_activation_blockers':True,'update_only_review_descriptor_and_review_file_pin':True,'copy_exact_WORKFLOW_to_dedicated_route':True,'source_runtime_resources_all_other_pins_unchanged':True,'root_live_same_owner_fence_recheck':True})
    c=text('run_gate.py');w=text('WORKFLOW.yml');oldc=text('original56/run_gate.py');helper=text('runtime_helpers.py')
    native=c[c.index('        def stage('):c.index('        need(len(record["targets"])')]
    oldnative=oldc[oldc.index('        def stage('):oldc.index('        need(len(record["targets"])')]
    ck('whole3921native_unit_unchanged',native==oldnative and fp(native)=={'bytes':3921,'sha256':'cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4','git_blob_sha1':'d360d103c9ef569e6400ca7ed617f8c46566187d'})
    controls={
      'strict_current_review_status':STATUS,
      'strict_complete_map':'review.get("approved_immutable_input_sha256") == immutable',
      'strict_code_map':'review.get("approved_code_sha256") == {n:files[n] for n in CODE}',
      'strict_scope':'pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS',
      'exact_complete_inventory':'set(files)|{"gate_pins.json"}',
      'no_symlink_packet':'not any(p.is_symlink() for p in packet.rglob("*"))',
      'fence_claim':'type(claim.get("fence")) is int and claim["fence"] == 1',
      'fence_pin':'type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 1',
      'first_attempt':'os.environ.get("GITHUB_RUN_ATTEMPT") == "1"',
      'branch_guard':'os.environ.get("GITHUB_REF") == "refs/heads/"+BRANCH',
      'source_graft_guard':'CURRENT_SOURCE_REVIEW_COMPLETE is True',
      'only_baseline_authority':'return baseline.validate_original_authority(prior,prior_pins,helper,restore)',
      'mode420':'spec["original_zip_mode"] == spec["original_permission_mode"] == 420',
      'one_endpoint':'len(endpoints) == 1',
      'three_native_starts':'record["native_processes_started"] == 3 and record["native_launch_attempts"] == 3',
      'same_object_replay':'need(digest(obj) == same_hash, "Same-object replay identity changed")',
      'same_object_audit':'need(digest(obj) == same_hash, "Same-object imported audit identity changed")',
      'failure_stop':'raise RuntimeError("Actual stage failure: " + label)',
      'wall_timeout':'proc.wait(timeout=WALL_SECONDS)',
      'timeout_group_kill':'os.killpg(proc.pid, signal.SIGKILL)',
      'fresh_new_object':'need(not obj.exists() and not obj.is_symlink()',
      'full_runtime_before_native':'Full runtime inventory failed before any native process',
      'only_project_olean_path':'env = dict(os.environ, LEAN_PATH=project_path, LEAN_NUM_THREADS="1")',
      'no_missing_object_success':'Compiler succeeded without the required regular object',
      'failure_runtime_guard':'record["failure_runtime_postcheck"] = helper.verify_runtime_inventory(*runtime_context)',
    }
    for name,s in controls.items():ck('manual_behavior_anchor:'+name,s in c)
    ck('no_baseline_native_or_preflight_invocation','baseline.main(' not in c and 'baseline.preflight(' not in c)
    ck('disabled_return_precedes_preflight',c.index('if pins.get("enabled") is not True:')<c.index('preflight(packet, pins)',c.index('def main(')))
    ck('exact_warning_resource_flags','flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]' in native)
    ck('same_object_ordered_three_stages',native.index('stage(target, "compile"')<native.index('stage(target, "official_replay"')<native.index('stage(target, "imported_audit"'))
    for s in ['resource.RLIMIT_AS','resource.RLIMIT_CPU','resource.RLIMIT_STACK','os.sched_setaffinity','ALLOWED_AXIOMS','Forbidden axioms:','Unexpected/duplicate audit axiom report']:ck('unchanged_runtime_control:'+s,s in helper)
    workflow={
      'read_only_permissions':'permissions:\n  contents: read\n  actions: read\n',
      'no_persisted_checkout_credentials':'persist-credentials: false',
      'first_owned_push':"github.event_name == 'push' && github.run_attempt == 1",
      '150minute_outer_limit':'timeout-minutes: 150',
      'one_CPU':'LEAN_NUM_THREADS: "1"',
      'preflight_before_runtime':'--check',
      'artifact_always_upload':'actions/upload-artifact@v4',
      'bounded_projection':'total>16*1024*1024',
      'preservation_before_proof':'cp -a "$P196_TEN_CONTINUATIONS_PACKET"',
      'byte_exact_live_workflow':"live.read_bytes()!=(packet/'WORKFLOW.yml').read_bytes()",
      'one_new_object_only':"allowed_objects={'r64-seventeenth-normalization-native/objects/"+TARGET.replace('.','/')+".olean'}",
    }
    for name,s in workflow.items():ck('workflow_behavior_anchor:'+name,s in w)
    ck('bootstrap_preflight_before_runtime_restoration',w.index('--check')<w.index('Restore the exact previously exported runtime'))
    ck('projection_after_archive_seal',w.index("with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED)")<w.index('text_targets='))
    projection=J('WORKFLOW_DELTA.json')['projection_targets'];pfx='r64-seventeenth-normalization-native/'
    ck('nine_exact_future_projection_members',len(projection)==9 and projection[pfx+'lean/'+TARGET.replace('.','/')+'.lean']=={'bytes':target['source_bytes'],'sha256':target['source_sha256']} and projection[pfx+'lean/Audits/'+TARGET.rsplit('.',1)[1]+'.lean']=={'bytes':target['audit_bytes'],'sha256':target['audit_sha256']})
    omissions=[n for n in index if n.endswith('.olean')]
    ck('seven_historical_binary_omissions_explicit',len(omissions)==7 and binary[0]['path'] in omissions and sum(n.startswith('original56/') for n in omissions)==6)
    ck('no_candidate_execution_permission',J('NATIVE_BOUNDARY.json')['current_activation_or_native_acceptance'] is None and J('NATIVE_BOUNDARY.json')['max_native_processes']==3 and J('NATIVE_BOUNDARY.json')['automatic_retries']==0)
    spine=E('ACTUAL_GIT_SPINE.json')
    def child(tree,name):return next(x for x in tree['tree'] if x['path']==name)
    for label,head,root,packetsha in [('current',CANDIDATE,ROOT,PACKET_TREE),('baseline',BASELINE,BASE_ROOT,BASELINE_TREE)]:
        com=actual['current_commit'] if label=='current' else spine['baseline_commit']
        rt=spine[label+'_root'];res=spine[label+'_research'];cp=spine[label+'_checkpoints']
        ck('authenticated_path_spine:'+label,com['sha']==head and com['tree']['sha']==rt['sha'] and child(rt,'research')['sha']==res['sha'] and child(res,'checkpoints')['sha']==cp['sha'] and child(cp,root.rsplit('/',1)[1])['sha']==packetsha)
    for name,ignore in [('root','research'),('research','checkpoints'),('checkpoints',ROOT.rsplit('/',1)[1])]:
        before={r['path']:(r['mode'],r['type'],r['sha']) for r in spine['early_'+name]['tree'] if r['path']!=ignore};after={r['path']:(r['mode'],r['type'],r['sha']) for r in spine['current_'+name]['tree'] if r['path']!=ignore}
        ck('all_outside_packet_unchanged:'+name,before==after)
    parent=spine['early_packet'];parent_blobs={r['path']:r for r in parent['tree'] if r['type']=='blob'}
    amendment=J('ADMISSION_SCHEMA_AMENDMENT.json');oldrows={r['path']:r for r in E('PRIOR401_CURRENT_GIT_ROWS.json')}
    added=set(index)-set(parent_blobs);removed=set(parent_blobs)-set(index)
    modified={n for n in parent_blobs if n in index and (index[n]['mode'],index[n]['bytes'],index[n]['git_blob_sha1'])!=(parent_blobs[n]['mode'],parent_blobs[n]['size'],parent_blobs[n]['sha'])}
    expected_adds={'ADMISSION_SCHEMA_GUARD_DELTA.json','STATIC_ADMISSION_SCHEMA_DEFECT.json','ADMISSION_SCHEMA_AMENDMENT.json'}|{r['retained'] for r in amendment['historical_bodies']}|{'history/schema_successor_preparation/'+n for n in ['INITIAL_ASSERTION_FAILURE.json','INITIAL_SUCCESSOR_BUILDER.py.txt','SECOND_ASSERTION_FAILURE.json','SECOND_SUCCESSOR_BUILDER.py.txt']}
    ck('exact_parent401_raw_binding',spine['parent_commit']['sha']==PARENT and spine['parent_commit']['tree']['sha']==amendment['parent_tree'] and parent['sha']==amendment['parent_packet_tree'] and len(parent_blobs)==2939 and set(parent_blobs)==set(oldrows))
    ck('exact_16_additions_9_modifications_no_deletions',len(added)==16 and added==expected_adds and len(modified)==9 and modified==set(amendment['modified_paths']) and not removed)
    for n in sorted(set(index)&set(parent_blobs)):
        p=parent_blobs[n]
        ck('authenticated_parent_identity:'+n,(oldrows[n]['mode'],oldrows[n]['bytes'],oldrows[n]['git_blob_sha1'])==(p['mode'],p['size'],p['sha']))
        if n not in modified:ck('unchanged_parent_full_identity:'+n,index[n]==oldrows[n])
    ck('all_nine_overwritten_bodies_retained',len(amendment['historical_bodies'])==9 and {r['original'] for r in amendment['historical_bodies']}==modified)
    for r in amendment['historical_bodies']:
        n=r['original'];h=r['retained']
        ck('whole_original401_retention:'+n,agree(fp(raw(h)),r) and agree(r,oldrows[n]) and agree(index[h],oldrows[n]))
    oldar=J('history/401e6_schema_mismatch/AUTHOR_DATA_CHECKS.json')
    ck('prior15048_author_result_preserved_without_approval',oldar['check_count']==len(oldar['checks'])==15048 and oldar['failed']==0 and oldar['failed_checks']==[])
    ck('inactive_current_correction_pending_independence',amendment['current_independent_approval'] is None and amendment['root_only_activation_and_original_intake'] is True and amendment['source_controller_helper_AST_model_native_execution']==amendment['original_requests']==amendment['ref_actions']==0)
    oldscope=J('history/401e6_schema_mismatch/gate_pins.json')
    ck('unchanged_complete_nonfile_current_configuration',{k:v for k,v in pins.items() if k!='files'}=={k:v for k,v in oldscope.items() if k!='files'})
    check_ids=[r['id'] for r in checks];ck('independent_named_predicates_unique',len(set(check_ids))==len(check_ids))
    failed=[r['id'] for r in checks if not r['passed']]
    return {'schema':1,'status':'PASS_INDEPENDENT_SEVENTEENTH57_DATA_REVIEW' if not failed else 'INDEPENDENT_DATA_REVIEW_FAILED','candidate_commit':CANDIDATE,'packet_tree':PACKET_TREE,'scope':SCOPE,'check_count':len(checks),'failed':len(failed),'failed_checks':failed,'checks':checks,'whole_materialized_files_read':len(cache),'complete_current_Git_rows':2955,'original_baseline_rows':2813,'author_predicates_reproduced':15137,'whole_current_recipe_texts':206,'whole_saved_original_binaries':1,'native_acceptance':None,'executed_project_controller':False,'executed_project_helper':False,'executed_Lean_or_model':False,'original_endpoint_requests':0,'ref_updates':0}

if __name__=='__main__':
    p,e,o=map(pathlib.Path,sys.argv[1:4]);result=verify(p,e);o.write_text(pretty(result))
    print(json.dumps({k:result[k] for k in ['status','check_count','failed','failed_checks','whole_materialized_files_read']}))
    raise SystemExit(1 if result['failed'] else 0)


