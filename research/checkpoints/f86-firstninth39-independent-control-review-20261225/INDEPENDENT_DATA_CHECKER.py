#!/usr/bin/env python3
"""Independent stdlib DATA review; never imports or invokes candidate code."""
import ast, hashlib, json, re, stat, sys
from pathlib import Path
P=Path('/home/agent/uniform_first_ninth39_gate_0001/packet')
OUT=Path(__file__).parent
C=[]
def ck(label,value,detail=None):
    row={'check':label,'passed':bool(value)}
    if detail is not None:row['detail']=detail
    C.append(row)
def pin(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def unique(pairs):
    out={}
    for k,v in pairs:
        if k in out:raise ValueError('Duplicate JSON key: '+k)
        out[k]=v
    return out
def j(n):return json.loads(B[n],object_pairs_hook=unique)
def s(n):return B[n].decode()
def match(label,expected,actual):
    for k in ('bytes','sha256','git_blob_sha1','mode'):
        if k in expected:ck(label+':'+k,expected[k]==actual[k])
def constants(text):
    out={}
    for n in ast.parse(text).body:
        if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
            try:out[n.targets[0].id]=ast.literal_eval(n.value)
            except (ValueError,TypeError):pass
    return out
def fn(text,name):
    lines=text.splitlines(True)
    for n in ast.walk(ast.parse(text)):
        if isinstance(n,ast.FunctionDef) and n.name==name:return ''.join(lines[n.lineno-1:n.end_lineno])
    raise ValueError(name)
def imports(text):return re.findall(r'^import\s+(\S+)\s*$',text,re.M)
def mp(n,suffix):return n.replace('.','/')+suffix
def delta(name,old,new,count):
    d=j(name);ck(name+':count',d['group_count']==len(d['groups'])==count)
    match(name+':old',d['baseline'],pin(old.encode()));match(name+':new',d['current'],pin(new.encode()))
    value=old
    for i,g in enumerate(d['groups']):
        ck(name+':forward_occurrences:'+str(i),value.count(g['before'])==g['occurrences']);value=value.replace(g['before'],g['after'])
    ck(name+':whole_forward',value==new);value=new
    for i,g in reversed(list(enumerate(d['groups']))):
        ck(name+':inverse_occurrences:'+str(i),value.count(g['after'])==g['occurrences']);value=value.replace(g['after'],g['before'])
    ck(name+':whole_inverse',value==old)
B={};rows={}
for path in sorted(P.rglob('*')):
    name=path.relative_to(P).as_posix();ck('no_symlink:'+name,not path.is_symlink())
    if not path.is_file():continue
    if path.name=='TRANSFER_PRIVATE.json':raise ValueError('Forbidden transfer file in packet')
    b=path.read_bytes();B[name]=b;rows[name]={'path':name,**pin(b)}
    ck('regular_mode:'+name,stat.S_ISREG(path.stat().st_mode) and stat.S_IMODE(path.stat().st_mode)==0o644)
pins=j('gate_pins.json');req=j('CONTROL_REVIEW_REQUIREMENTS.json');files=pins['files']
immutable={k:v for k,v in files.items() if k!='INDEPENDENT_CONTROL_REVIEW.json'}
ck('complete1194_packet',len(B)==1194);ck('1193_pins_1192_approvals',len(files)==1193 and len(immutable)==1192)
ck('exact_pin_inventory',set(files)==set(B)-{'gate_pins.json'})
for n,h in files.items():ck('pin:'+n,rows[n]['sha256']==h)
for name,key in [('SOURCE_MANIFEST.json','files'),('BODY_BINDINGS.json','rows')]:
    d=j(name);rr=d[key];ck(name+':exact_inventory',len(rr)==len({r['path'] for r in rr}) and {r['path'] for r in rr}==set(B)-set(d['excludes']))
    for r in rr:match(name+':'+r['path'],r,rows[r['path']])
code=s('run_gate.py');wf=s('WORKFLOW.yml');c=constants(code);oldcode=s('original38/run_gate.py');oc=constants(oldcode)
op=j('original38/gate_pins.json');oreview=j('original38/INDEPENDENT_CONTROL_REVIEW.json')
scope={'accepted_inputs':39,'new_modules':1,'new_endpoints':1,'native_stages':3}
limits={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
status='PASS_FIVE_NINE_FIRST_NINTH39_SOURCE_CONTROL_REVIEW_INACTIVE'
branch='research/f86-five-nine-first-ninth-correlated-native-20261225'
module='P196.Actual196NongrowthAdjacency.OuterElevenFiveNineNinthFirstSupport'
endpoint=module+'.actual196_0001000_eleven_five_nine_ninth_first_support'
first='P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthFirstSupport'
seventh='P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport'
middle='P196.Actual196NongrowthAdjacency.OuterElevenMiddleSixthSupport';five='P196.Actual196NongrowthAdjacency.OuterElevenFiveNineFuture'
ck('exact_scope',c['SCOPE']==pins['new_scope']==req['approved_scope']==scope)
ck('exact_limits',c['LIMITS']==pins['limits']==req['approved_limits']==op['limits']==limits)
ck('disabled',pins['enabled'] is False and pins['activation_blockers'] and j('READINESS.json')['enabled'] is False)
ck('approval_pending',j('INDEPENDENT_CONTROL_REVIEW.json')['status']!=status)
ck('required_status',req['required_status']==status and status in code)
ck('eight_code_hashes',len(c['CODE'])==8 and req['approved_code_sha256']=={n:rows[n]['sha256'] for n in c['CODE']})
for n in c['CODE']:ast.parse(s(n),filename=n);ck('static_AST:'+n,True)
ck('three_helpers_exact',all(B[n]==B['original38/'+n] and rows[n]['sha256']==h for n,h in c['EXACT_HELPERS'].items()))
ck('runtime_manifest_exact',B['runtime_manifest.json']==B['original38/runtime_manifest.json'] and rows['runtime_manifest.json']['sha256']==c['RUNTIME_SHA'])
ck('runtime5151_exact',pins['runtime']==op['runtime'] and pins['runtime']['actual_runtime_entry_count']==5151 and pins['runtime']['inventory_entry_count']==5145)
ck('exact_two_field_review_descriptor',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':files['INDEPENDENT_CONTROL_REVIEW.json']})
ck('operative_closure',pins['closure']==req['approved_operative_closure']=={'file':'accepted_imports.json','sha256':files['accepted_imports.json'],'expected_import_count':39})
ck('workflow_handoff_approvals',req['approved_workflow_sha256']==files['WORKFLOW.yml'] and req['approved_input_handoff_sha256']==files['INPUTS39_HANDOFF.json'])
ck('owned_route',c['BRANCH']==pins['proposed_branch']==branch and pins['proposed_workflow']=='.github/workflows/'+branch.replace('research/','research-')+'.yml')
claim=j('ACTUAL_NATIVE_CLAIM.json')['task']
expected_claim={'taskId':'p196-r64-five-nine-first-ninth-native-39-1-1','agentNumber':64,'owner':'bowen','fence':1,'status':'active','updatedAt':1798259324056,'expiresAt':1798260224056,'resultEventId':None}
ck('actual_historical_claim',claim==req['current_task_snapshot']==expected_claim and c['TASK']==claim['taskId'] and pins['native_task_fence']==1)
ck('snapshot_not_live_preflight',req['current_task_snapshot_is_live_preflight'] is False and j('ACTUAL_NATIVE_CLAIM.json')['snapshot_is_live_preflight'] is False)
ck('two_strict_fence_guards','claim.get("fence") == 1' in code and 'pins.get("native_task_fence") == 1' in code)
delta('CONTROLLER_DELTA.json',oldcode,code,21);delta('WORKFLOW_DELTA.json',s('original38/WORKFLOW.yml'),wf,14)
stage=code[code.index('        def stage('):code.index('        need(len(record["targets"])')]
oldstage=oldcode[oldcode.index('        def stage('):oldcode.index('        need(len(record["targets"])')]
ck('native3921_exact',stage==oldstage and len(stage.encode())==3921 and pin(stage.encode())['sha256']=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4')
cfg=j('CONFIG_DELTA.json');ck('17_config_groups',cfg['group_count']==len(cfg['groups'])==17)
before={k:v for k,v in op.items() if k!='files'};after={k:v for k,v in pins.items() if k!='files'};value=dict(before)
for g in cfg['groups']:
    k=g['field'];ck('config_old:'+k,(k in value)==g['before_present'] and (k not in value or value[k]==g['before']))
    if g['after_present']:value[k]=g['after']
    else:value.pop(k,None)
ck('config_forward',value==after)
for g in reversed(cfg['groups']):
    k=g['field'];ck('config_new:'+k,(k in value)==g['after_present'] and (k not in value or value[k]==g['after']))
    if g['before_present']:value[k]=g['before']
    else:value.pop(k,None)
ck('config_inverse',value==before)
pres=j('BASELINE_PRESERVATION.json');oldfiles={n.removeprefix('original38/'):r for n,r in rows.items() if n.startswith('original38/')}
ck('complete1053_baseline',len(oldfiles)==1053 and set(oldfiles)==set(op['files'])|{'gate_pins.json'})
ck('preservation_map',len(pres['original38_files'])==1053 and {r['original_path'] for r in pres['original38_files']}==set(oldfiles))
for r in pres['original38_files']:
    ck('baseline_path:'+r['original_path'],r['path']=='original38/'+r['original_path']);match('baseline_body:'+r['original_path'],r,rows[r['path']])
for n,h in op['files'].items():ck('baseline_pin:'+n,rows['original38/'+n]['sha256']==h)
ck('genuine_old_root_receipt',rows['original38/INDEPENDENT_CONTROL_REVIEW.json']['sha256']=='7bbc92dd56dfe2334f150d54693fb3bcc1d722972b38051e2b41d9ca194d5d42')
ck('old_approval_complete',oreview['approved_immutable_input_sha256']=={k:v for k,v in op['files'].items() if k!='INDEPENDENT_CONTROL_REVIEW.json'} and oreview['approved_code_sha256']=={k:op['files'][k] for k in oc['CODE']} and oreview['approved_scope']==oc['SCOPE'] and oreview['approved_limits']==limits)
ck('old_closure_descriptor',op['closure']=={'file':'accepted_imports.json','sha256':op['files']['accepted_imports.json'],'expected_import_count':38})
ck('inert_accepted_seventh_metadata_historical',pins['accepted_seventh']==op['accepted_seventh'] and 'pins["accepted_seventh"]' not in code)
ad=j('first38_admission/ROOT_ACCEPTANCE.json')
ck('root_archive_admission_exact',rows['first38_admission/ROOT_ACCEPTANCE.json']['sha256']=='9246e7fde804ef93a0f38a343a680ac668058b8f7c658ebb0f3398efe7c4162f' and ad['status']=='ACCEPTED_ORIGINAL_NATIVE_THEOREM_FROM_SEALED_ARCHIVE' and c['FIRST38_ADMISSION_COMMIT']=='bc67b0d8eb392ce2fd124fb173fa41c4dccf5722')
ck('approved_evidence_standard_no_waiver',ad['evidence_standard']['status']=='APPROVED_BY_ROOT_INDEPENDENT_REVIEW' and all(ad['evidence_standard'][k]==0 for k in ('controller_changes','workflow_changes','guard_waivers')))
missing=ad['retained_missing_evidence']
ck('unrecovered_console',missing['original_job_console']=={'status':'UNRECOVERED','bytes':2143332,'sha256':'db93d0c60104588f5b73715828e3588a4bf50b0663adcd7bcdfe515301869b5f'} and missing['original_console_projection_complete'] is False)
ck('unrecovered_original_metadata',missing['original_provider_metadata']=={'status':'UNRECOVERED','exact_serialized_bytes_unknown':True})
ck('vanished_old_roots_not_rehashed',missing['physical_old_runtime_and_import_roots']=='Original authenticated guard records and fail-closed implementation are verified. No fresh raw-byte rehash of vanished roots is claimed.')
ck('fresh_metadata_separately_qualified',ad['fresh_provider_records']['qualification']=='These are new read-only observations of the exact historical run, job and artifact. They are not the lost originally serialized metadata.')
ck('unknowns_original_acquisitions_preserved',ad['original_trace'] is None and ad['canonical_replay_key'] is None and ad['unknown_original_runtime_fields_preserved'] is True and ad['original_acquisitions']=={'log':1,'artifact':1,'new_requests_in_this_review':0})
for n,r in c['FIRST38_ORIGINAL_FILES'].items():match('First38_original_member:'+n,r,rows['first38_original/'+n])
run=j('first38_original/r64-five-nine-eighth-first-native/evidence/run.json');intake=j('first38_original/r64-five-nine-eighth-first-native/evidence/imports/intake.json');export=j('first38_original/r64-five-nine-eighth-first-native-export-manifest.json')
for n,r in c['FIRST38_ORIGINAL_FILES'].items():
    if n.startswith('r64-five-nine-eighth-first-native/'):ck('First38_export:'+n,export['members'][n]==r)
ck('actual_original_three_stages',run['stages']==ad['original_stages'] and run['targets']==ad['original_targets'] and run['status']=='passed' and run['source_commit']==c['FIRST38_BOOTSTRAP'] and run['pins_sha256']==rows['original38/gate_pins.json']['sha256'] and run['scope']==oc['SCOPE'])
ck('same_original_object',len(run['targets'])==1 and run['targets'][0]['object_sha256']==c['FIRST38_OBJECT_SHA'] and run['targets'][0]['trace_sha256'] is None and run['targets'][0]['canonical_replay_key'] is None)
ck('three_only_original_processes',run['native_processes_started']==run['native_launch_attempts']==3 and len(run['stages'])==3 and all(x['returncode']==0 and x['status']=='passed' for x in run['stages']))
ck('no_old_proof_stages',all(run[k]==0 for k in ('old_source_compilations','old_replays','old_middle_source_compilations','old_middle_replays','old_five_nine_source_compilations','old_five_nine_replays','old_seventh_source_compilations','old_seventh_replays','canonical_key_updates','version_probes')))
for r in run['stages']:ck('original_log:'+r['stage'],rows['first38_original/r64-five-nine-eighth-first-native/evidence/'+r['log']]['sha256']==r['log_sha256'])
for i,pc in enumerate([r['postcheck'] for r in run['stages']]+[run['latest_postcheck']]):
    ck('original_roots:'+str(i),pc['status']=='passed' and pc['failures']==pc['mode_failures']==[] and pc['accepted_import_count']==pc['actual_link_count']==38 and pc['restored_objects']=={'status':'passed','count':38} and all(pc['original'+str(n)+'_objects']=={'status':'passed','count':n} for n in (35,36,37)))
    rt=pc['runtime'];ck('original_runtime:'+str(i),rt['status']=='passed' and rt['actual_entries']==5151 and rt['declared_records']==5145 and rt['declared_regular_files']==4672 and rt['missing']==rt['extra']==rt['changed']==[] and rt['expected_records_sha256']==rt['actual_records_sha256']==c['RUNTIME_RECORD_SHA'])
om=j('original38/accepted_imports.json');manifest=j('accepted_imports.json');component=j('FIRST38_ACCEPTED_COMPONENT.json');handoff=j('INPUTS39_HANDOFF.json')
orows={r['module']:r for r in om['imports']};nrows={r['module']:r for r in manifest['imports']}
ck('exact38_plus_one',len(orows)==38 and len(nrows)==len(manifest['imports'])==39 and set(nrows)==set(orows)|{first})
for n,r in orows.items():ck('original_input_record:'+n,nrows[n]==r)
for k in ('providers','records','project_prefixes','standard_imports'):ck('inherited_manifest:'+k,manifest[k]==om[k])
ck('component_bound_once',nrows[first]==component==handoff['accepted_first38'] and component['module']==first and component['imports']==[seventh])
ck('component_qualifications',component['original_acceptance']['retained_missing_evidence']==missing==handoff['retained_missing_evidence']==req['first38_missing_evidence_qualification'] and component['original_acceptance']['fresh_provider_records']==ad['fresh_provider_records'] and component['original_acceptance']['evidence_standard']==ad['evidence_standard'])
ck('component_acceptance_exact',component['original_acceptance']['commit']==c['FIRST38_ADMISSION_COMMIT'] and component['original_acceptance']['sha256']==c['FIRST38_ADMISSION_SHA'] and component['original_acceptance']['original_targets']==ad['original_targets'] and component['original_acceptance']['original_stages']==ad['original_stages'] and component['original_acceptance']['full_type']==ad['full_type'])
ck('original_vs_current_mode_context',component['source']['original_mode']==component['object']['original_mode']==420 and component['current_context']=={'restoration_performed':False,'mode':None,'receipt':None} and component['trace'] is None and component['canonical_replay_key'] is None)
for role in ('source','object'):
    r=component[role];ck('exact_packet_data_transport:'+role,r['kind']=='packet_file' and rows[r['file']]['sha256']==r['sha256'] and rows[r['file']]['bytes']==r['bytes'])
ck('genuine_hosted_raw_object',component['object']['original_git_provider']==ad['accepted_object_provider'] and rows[component['object']['file']]['git_blob_sha1']==c['FIRST38_OBJECT_GIT'])
ck('complete_old_intake',len(intake['modules'])==38 and {r['module'] for r in intake['modules']}==set(orows))
for r in intake['modules']:
    old=orows[r['module']];ck('original_intake_row:'+r['module'],r['imports']==old['imports'] and r['original_acceptance']==old['original_acceptance'] and all(r[role+'_provider']==old[role] and r[role+'_sha256']==old[role]['sha256'] and r[role+'_bytes']==old[role]['bytes'] for role in ('source','object')))
snapshot={mp(n,'.olean'):r['object']['sha256'] for n,r in orows.items()}
ck('complete_original38_snapshot',run['accepted_import_snapshot']==intake['object_snapshot']==snapshot)
for label,excluded in [('original35',(middle,five,seventh)),('original36',(five,seventh)),('original37',(seventh,))]:
    snap={mp(n,'.olean'):r['object']['sha256'] for n,r in orows.items() if n not in excluded};ck('nested_root_snapshot:'+label,intake[label+'_object_snapshot']==run[label+'_import_snapshot']==snap)
ck('manifest_authority',manifest['authority']['handoff_sha256']==rows['INPUTS39_HANDOFF.json']['sha256'] and manifest['authority']['original38_manifest_sha256']==rows['original38/accepted_imports.json']['sha256'] and manifest['authority']['first38_root_acceptance_commit']==c['FIRST38_ADMISSION_COMMIT'] and manifest['authority']['first38_root_acceptance_sha256']==c['FIRST38_ADMISSION_SHA'])
target=pins['targets'][0];source=s(target['source_file']);audit=s(target['audit_file'])
sr=j('current_source/INDEPENDENT_SOURCE_REVIEW.json');sb=j('current_source/INDEPENDENT_BINDINGS.json');design=j('current_source/PUBLIC_API.json')
ck('genuine_source_receipt_hash',rows['current_source/INDEPENDENT_SOURCE_REVIEW.json']['sha256']==c['SOURCE_REVIEW_SHA']=='2c6f5e38a5efde97361603d1fffd958977109397325c781ded9e49c84c64b118')
ck('genuine_source_bindings_hash',rows['current_source/INDEPENDENT_BINDINGS.json']['sha256']==c['SOURCE_BINDINGS_SHA']=='2d0af3c93783d3304e0a39cf916183718207a2e443719f9e643a4a28ccafe0af')
ck('actual_source_review_schema',sr['schema']=='p196-independent-firstninth-source-review-v1' and sr['candidate_commit']=='fe3c8dcc80eb5b7eb7001438f65b806b65ad3ef8' and sr['status']=='PASS_UNCOMPILED' and sr['verification']['check_count']==1761 and sr['verification']['all_passed'] is True)
ck('historical_pending_not_rewritten',sr['dependency_qualification']['current_native_admission'] is False and sr['scope']['accepted_inputs']==38 and sr['scope']['pending_inputs']==1 and sr['scope']['total_required_inputs']==39)
for r in sb['files']:
    match('genuine_source_body:'+r['path'],r,rows['current_source/'+r['path']]);ck('genuine_source_actual_git:'+r['path'],r['passed'] is True and r['mode']==r['actual_mode']=='100644' and r['bytes']==r['actual_size'] and r['git_blob_sha1']==r['actual_git'])
ck('reviewed_source_and_audit_exact',B[target['source_file']]==B['current_source/draft/OuterElevenFiveNineNinthFirstSupport.lean.txt'] and B[target['audit_file']]==B['current_source/draft/ImportedAudit.lean.txt'])
ck('selected_target_hashes',target['source_sha256']==sr['source']['sha256']==c['EXACT_TARGETS'][0][1]==rows[target['source_file']]['sha256'] and target['audit_sha256']==sr['audit']['sha256']==c['EXACT_TARGETS'][0][2]==rows[target['audit_file']]['sha256'])
ck('sole_direct_imports',imports(source)==target['source_imports']==[first] and imports(audit)==target['audit_imports']==[module])
short=endpoint.split('.')[-1];start=source.index('theorem '+short+'\n')+len('theorem '+short+'\n')
literal=source[start:source.index(':= by',start)].rstrip();aliteral=audit[audit.index('example\n')+len('example\n'):audit.index(' :=\n')].rstrip()
prior=s(component['source']['file']);pe=c['FIRST38_ENDPOINT'].split('.')[-1];ps=prior.index('theorem '+pe+'\n')+len('theorem '+pe+'\n');telescope=prior[ps:prior.index(' :\n',ps)]
rr=source.split('def firstNinthRows : List (Nat × Nat × Nat × Nat) :=\n',1)[1].split('\ndef FirstNinthSupport',1)[0].strip()
call='FirstNinthSupport (columnSum d L 7) (Q (columnSum d L) L 7)\n        (columnSum d L 8) (Q (columnSum d L) L 8)'
expanded=literal.replace(call,'(columnSum d L 7, Q (columnSum d L) L 7, columnSum d L 8, Q (columnSum d L) L 8) ∈ '+rr)
norm=lambda x:re.sub(r'\s+','',x)
ck('full_original19_16',literal[:literal.index(' :\n')]==design['telescope']==telescope and design['original_binders']==19 and design['original_premises']==16 and design['new_public_premises']==0)
ck('full_source_type',literal==design['source_full_type']==sr['complete_source_type'])
ck('full_literal_audit',aliteral==design['literal_full_audit_type']==sr['complete_literal_audit_type'] and literal.count(call)==1 and norm(expanded)==norm(aliteral))
quads=re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)',rr)
ck('151_distinct_exact_quads',len(quads)==len(set(quads))==151 and design['correlated_tuple_order']==['U7','Q7','U8','Q8'])
ck('one_public_endpoint',len(re.findall(r'^theorem ',source,re.M))==1 and re.findall(r'^#print axioms\s+(\S+)\s*$',audit,re.M)==[endpoint] and target['endpoints']==[endpoint])
ck('no_forbidden_shortcuts',not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b|#eval|run_cmd|run_tac',source))
ep=j('ENDPOINTS.json')['endpoints'];ck('complete_endpoint_row',len(ep)==1 and ep[0]['source_type']==literal and ep[0]['literal_type']==aliteral and ep[0]['full_literal_audit']==audit and ep[0]['endpoint']==endpoint)
closure=j('EXACT_SOURCE_CLOSURE.json');historical=j('current_source/EXACT_SOURCE_CLOSURE.json');graph={n:r['imports'] for n,r in nrows.items()};tg={module:[first]};full={**graph,**tg}
ck('exact_current40_nodes',closure['accepted_graph']==graph and closure['target_graph']==tg and closure['graph']==full and closure['total_nodes']==40 and closure['accepted_project_edges']==68 and closure['total_project_edges']==69 and closure['standard_edges']==5)
ck('historical_pending_graph_resolved',historical['graph']==full and historical['accepted_graph']=={n:r['imports'] for n,r in orows.items()} and historical['pending_graph']=={first:[seventh]} and historical['target_graph']==tg)
seen=set();active=set()
def visit(n):
    if n=='Std':return
    if n in active:raise ValueError('Cyclic import '+n)
    if n in seen:return
    active.add(n)
    for dep in full[n]:visit(dep)
    active.remove(n);seen.add(n)
visit(module);ck('all_reachable_acyclic',seen==set(full) and closure['all_reachable'] is True and closure['acyclic'] is True and closure['missing']==[])
ck('edge_counts',sum(d!='Std' for ds in graph.values() for d in ds)==68 and sum(d!='Std' for ds in full.values() for d in ds)==69 and sum(d=='Std' for ds in full.values() for d in ds)==5)
post=fn(code,'postcheck');labels=['restored_objects','original35_objects','original36_objects','original37_objects','original38_objects']
ck('five_current_whole_root_verifiers',all('result["'+label+'"] = {"status": "passed" if restore.verify_unchanged(' in post for label in labels))
ck('five_root_failures_propagate',all('result["'+label+'"]["status"] != "passed"' in post for label in labels) and post.index('result["status"] = "failed"')<post.index('save()')<post.index('need(result["status"] == "passed"'))
ck('mode_runtime_fail_closed','if result["mode_failures"]:\n            result["status"] = "failed"' in post and 'if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"' in post)
rb=fn(code,'restore_and_bind39')
ck('restoration_no_native',not re.search(r'subprocess|\.Popen\(|\.run\(|\.main\(',rb))
ck('unchanged38_restoration_called','baseline.restore_and_bind38(' in rb and 'baseline.validate_accepted38(' in rb and 'original37 = baseline.load_original37(old_packet)' in rb)
ck('new_First38_exact_copies','restore.copy_exact(packet / row["source"]["file"], source, FIRST38_SOURCE_SHA, 20353)' in rb and 'restore.copy_exact(packet / row["object"]["file"], obj, FIRST38_OBJECT_SHA, FIRST38_OBJECT_BYTES)' in rb)
ck('readonly_roots','== 0o444' in rb and 'restore.freeze_imports(import_root)' in rb and rb.count('restore.verify_unchanged(')==5)
ck('intake_modes_qualified','"original_source_mode": 420' in rb and '"original_object_mode": 420' in rb and '"current_normalized_mode": 292' in rb and '"first38_retained_missing_evidence": handoff["retained_missing_evidence"]' in rb)
ck('disjoint_physical_roots','roots = (work, import_root, original38_root, original37_root, original36_root, old_import_root, cache_root, packet, runtime_root)' in code and 'Input/runtime/work roots must be disjoint' in code)
ck('only_three_selected_native_calls',stage.count('subprocess.Popen(')==1 and all('stage(target, "'+label+'"' in stage for label in ('compile','official_replay','imported_audit')) and 'same_hash = objects[relative_object]' in stage and 'for target in targets:' in stage)
ck('strict_three_stage_final_counts','record["native_processes_started"] == 3 and record["native_launch_attempts"] == 3' in code and 'len(objects) == 1' in code)
ck('compile_failure_recovery_rejected','if row["returncode"] != 0:\n                raise RuntimeError("Actual stage failure: " + label)' in stage and 'helper.parse_axioms(log.read_text(), target)' in stage)
ck('record_retains_admission_limits','first38_retained_missing_evidence=handoff["retained_missing_evidence"]' in code and 'Missing First38 console/original metadata remain explicitly unrecovered.' in code)
ck('exact_push_readonly_permissions','branches: ['+branch+']' in wf and 'github.run_attempt == 1' in wf and 'contents: read' in wf and 'actions: read' in wf and 'cancel-in-progress: false' in wf)
ck('outer150_retained','timeout-minutes: 150' in wf and req['outer_job_minutes']==150)
ck('bootstrap_preflight_before_provider',wf.index(' --check')<wf.index('gh api repos/') and "live.read_bytes()!=(packet/'WORKFLOW.yml').read_bytes()" in wf)
ck('all_eight_code_ASTs',"'original38/run_gate.py','original38/original37/run_gate.py','original38/original37/original36/run_gate.py','original38/original37/original36/original35/run_gate.py'" in wf)
ck('same_runtime_restore','actions/artifacts/17786433755/zip' in wf and 'consumer_runtime_hydrate.py' in wf)
ck('no_First38_provider_download',str(17887694873) not in wf)
ck('sealed_before_projection',wf.index("with zipfile.ZipFile(out,'w'")<wf.index('text_targets={'))
proj=wf.split('          text_targets={',1)[1].split('          }',1)[0]
ck('nine_projection_members',len(re.findall(r'^\s*"[^"]+":',proj,re.M))==9)
ck('exact_projection_source_audit',f'"bytes":24542,"sha256":"{target["source_sha256"]}"' in proj and f'"bytes":4656,"sha256":"{target["audit_sha256"]}"' in proj)
ck('bounded_binary_CRC_SHA_projection','total>16*1024*1024' in wf and 'raw[i*24576:(i+1)*24576]' in wf and 'zlib.crc32(raw)&0xffffffff!=info.CRC' in wf and "hashlib.sha256(raw).hexdigest()}!=meta" in wf and "'base64':base64.b64encode(chunk).decode('ascii')" in wf)
ck('projection_no_acceptance_claim','absent_from_preserved_original' in wf and "'projected_partial_objects_are_not_accepted':True" in wf and "'native_acceptance_claimed':False" in wf and 'Projection failure never changes the sealed artifact or native acceptance.' in wf)
ck('historical_raw_objects_exported_as_data',component['object']['file'] in wf and 'accepted_five_nine/OuterElevenFiveNineFuture.olean' in wf and 'actual_51865480080_1/original/' in wf)
ck('no_old_root_export_claim',"'old_import_roots_exported':False" in wf and "'provider_cache_exported':False" in wf and "'runtime_binary_archive_exported':False" in wf)
ck('only_selected_new_object',"allowed_objects={'r64-five-nine-first-ninth-native/objects/"+mp(module,'.olean')+"'}" in wf)
failed=[r for r in C if not r['passed']]
report={'schema':1,'status':'PASS_STATIC_DATA_REVIEW' if not failed else 'FAILED_STATIC_DATA_REVIEW','packet':str(P),'check_count':len(C),'failed':failed,'all_passed':not failed,'files':list(rows.values()),'file_count':len(rows),'total_bytes':sum(r['bytes'] for r in rows.values()),'scope':scope,'limits':limits,'immutable_count':len(immutable),'code_count':len(c['CODE']),'checks':C,'actions':{'project_controller':0,'project_helper':0,'Lean':0,'official_checker':0,'model':0,'provider':0,'refs':0},'qualification':'Own stdlib static DATA/text/AST review only. Immutable Git and detached review publication are separately checked; no approval of an unfrozen packet.'}
(OUT/'DATA_CHECKS.json').write_text(json.dumps(report,indent=2,ensure_ascii=True)+'\n')
(OUT/'LOCAL_BODY_BINDINGS.json').write_text(json.dumps(list(rows.values()),indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(C),'failed':failed,'files':len(rows),'immutable':len(immutable),'total_bytes':report['total_bytes']}))
sys.exit(0 if not failed else 1)
