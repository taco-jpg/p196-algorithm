from pathlib import Path
import json, importlib.util, re

R=Path('/workspace/scratch/ab208c869d0b')
D=R/'research_cache/verification_route/remaining17_controller'
A=R/'research_cache/frozen17_r3_controller'
sp=importlib.util.spec_from_file_location('verification_utils',R/'research_cache/verification_route/qnine_r1_controller/verification_utils.py')
u=importlib.util.module_from_spec(sp);sp.loader.exec_module(u)
eq,ok,pin=u.eq,u.ok,u.pin
def read(path): return json.loads((D/path).read_text())
def onlypin(d): return {k:d[k] for k in ['bytes','sha256','git_blob']}
def rawresponse(label): return read('remote/raw/'+label+'.response.json')
packetraw=(A/'READY_PACKET.json').read_bytes();packet=json.loads(packetraw);f=packet['files']
localraw=(D/'verification_local_controller_review.json').read_bytes();local=json.loads(localraw)
cfg=read('CANDIDATE_INFO.json');candidate=cfg['candidate'];directory=packet['directory']
commit=read('remote/commit.json');tree=read('remote/payload_tree.json')
children=read('remote/directory.json');compare=read('remote/compare.json')
publication_response=rawresponse('publication');publication=json.loads(publication_response['content'])
manifest_response=rawresponse('archive_manifest');recovery_manifest=json.loads(manifest_response['content'])
archive_children=read('remote/archive_directory.json')
recovery_raw=(D/'INDEPENDENT_RECOVERY_BINDING.json').read_bytes();recovery=json.loads(recovery_raw)
eq(pin(packetraw),{'bytes':32279386,'sha256':'fd6ce23c85f2c6229931f59b73872ccbc1444b5035b25bdd548afc1e2f1d9d58','git_blob':'d71b7eaccc39cd3568692c71be4c343621024d10'},'Exact complete reviewed remaining17 packet')
eq(pin(localraw),{'bytes':1033413,'sha256':'1d3b58e2079bc5fd3aa1eb6bc5d92d51fd508045f1cddf47928488924ef4ec9c','git_blob':'8bbcae621a629e6328728147bdbdea20322d1013'},'Exact complete independent local report')
eq(local['check_count'],6776,'Exact local check count6776');eq(len(local['checks']),6776,'All executed local checks retained')
eq(local['finding_count'],22,'Exact substantive finding count22')
eq(local['ready_for_inactive_candidate_publication'],True,'Concrete local verdict ready for inactive publication')
eq(commit['sha'],candidate,'Actual candidate commit identity')
eq(commit['tree']['sha'],cfg['root_tree'],'Actual repository root tree')
eq([x['sha'] for x in commit['parents']],[packet['required_primary_parent']]+packet['additional_parents'],'Exact genuine partial-outcome/source/ledger ordered parents')
eq(compare['base_commit']['sha'],packet['required_primary_parent'],'Whole-parent difference uses actual e9c3 partial outcome')
if 'merge_base_commit' in compare: eq(compare['merge_base_commit']['sha'],packet['required_primary_parent'],'Actual e9c3 is the merge base')
eq(compare['status'],'ahead','Candidate is ahead of actual failed batch carrier')
eq(compare['behind_by'],0,'No behind-parent divergence')
eq(tree['sha'],local['payload_subtree'],'Actual reviewed payload subtree09546e7b')
eq(tree.get('truncated'),False,'Complete recursive payload tree returned')
leaves={x['path']:x for x in tree['tree'] if x['type']=='blob'}
nodes={x['path']:x for x in tree['tree'] if x['type']=='tree'}
eq(len(tree['tree']),len(leaves)+len(nodes),'No duplicate or unsupported recursive entry')
eq(set(leaves),set(local['payload_file_pins']),'All718 actual payload paths without extras')
eq(len(leaves),718,'Exactly718 current payload leaves')
for path,v in local['payload_file_pins'].items():
    eq(leaves[path]['sha'],v['git_blob'],'Actual immutable payload blob '+path)
    eq(leaves[path]['size'],v['bytes'],'Actual payload size '+path)
    eq(leaves[path]['mode'],'100644','Ordinary payload file mode '+path)
eq(set(nodes),set(local['tree_pins'])-{''},'Every expected nested tree and no extra tree')
eq(len(nodes),233,'Exactly233 nested payload trees')
for path,row in nodes.items():
    eq(row['sha'],local['tree_pins'][path],'Exact actual nested binary tree '+path)
    eq(row['mode'],'040000','Actual nested tree mode '+path)
expected_children={}
for path,v in local['payload_file_pins'].items():
    name=path.split('/')[0]
    if '/' in path: expected_children[name]={'type':'dir','sha':local['tree_pins'][name]}
    else: expected_children[name]={'type':'file','sha':v['git_blob'],'size':v['bytes']}
actual_children={x['name']:x for x in children}
eq(set(actual_children),set(expected_children),'Actual candidate Contents membership exact')
eq(len(actual_children),len(children),'No duplicate immediate directory names')
for name,v in expected_children.items():
    row=actual_children[name]
    eq(row['sha'],v['sha'],'Actual direct entry Git identity '+name)
    eq(row['type'],v['type'],'Actual direct entry kind '+name)
    eq(row['path'],directory+'/'+name,'Actual direct complete path '+name)
    if v['type']=='file':eq(row['size'],v['size'],'Actual direct file size '+name)
    ok('ref='+candidate in row['url'],'Actual Contents exact candidate reference '+name)

eq(recovery['check_count'],119,'Complete streaming recovery checks retained')
eq(len(recovery['checks']),119,'All119 executed streaming checks retained')
eq(recovery['packet'],pin(packetraw),'Recovery binds entire reviewed32MB packet')
eq(recovery['packet_copies_written'],0,'Recovery wrote no duplicate payload')
eq(manifest_response['content'],(A/'recovery-final/REMOTE_MANIFEST.json').read_text(),'Complete actual recovery manifest equals frozen manifest')
eq(pin(manifest_response['content']),recovery['manifest'],'Actual recovery manifest exact immutable identity')
eq(recovery_manifest['original_packet'],pin(packetraw),'Published manifest binds full reviewed packet')
eq(recovery_manifest['compressed_complete'],recovery['compressed'],'Published compressed stream identity')
eq(recovery_manifest['raw_packet_remote_created'],False,'No fictitious full raw blob creation claim')
eq(recovery_manifest['freeze']['payload_subtree'],local['payload_subtree'],'Recovery exact718-file subtree')
eq(recovery_manifest['freeze']['scope'],local['scope'],'Recovery exact17/full23/51/36/53 scope')
eq(recovery_manifest['freeze']['required_primary_parent'],packet['required_primary_parent'],'Recovery actual partial-outcome primary')
eq(recovery_manifest['freeze']['additional_parents'],packet['additional_parents'],'Recovery exact additional parents')
eq(len(cfg['archive_part_paths']),3,'Exactly three connected archive part paths')
arc={x['path']:x for x in archive_children};external_pins={}
for n,path in enumerate(cfg['archive_part_paths']):
    expected=recovery['parts'][n]['json'];row=arc[path]
    eq(row['sha'],expected['git_blob'],'Actual connected compressed part '+str(n))
    eq(row['size'],expected['bytes'],'Actual connected compressed part size '+str(n))
    eq(row['type'],'file','Actual connected regular part '+str(n))
    ok('ref='+candidate in row['url'],'Actual compressed part candidate reference '+str(n))
    eq(recovery_manifest['parts'][n]['json'],expected,'Published exact part manifest '+str(n))
    external_pins[path]=expected
eq(set(arc),set(cfg['archive_part_paths'])|{cfg['archive_manifest_path'],cfg['publication_path']},'Connected recovery directory is exactly three parts, manifest and publication record')
eq(arc[cfg['archive_manifest_path']]['sha'],pin(manifest_response['content'])['git_blob'],'Actual manifest directory Git identity')
eq(arc[cfg['archive_manifest_path']]['size'],pin(manifest_response['content'])['bytes'],'Actual manifest directory byte count')
external_pins[cfg['archive_manifest_path']]=pin(manifest_response['content'])
external_pins[cfg['local_review_path']]=pin(localraw)
external_pins[cfg['publication_path']]=pin(publication_response['content'])
eq(arc[cfg['publication_path']]['sha'],external_pins[cfg['publication_path']]['git_blob'],'Publication record actual directory identity')
eq(arc[cfg['publication_path']]['size'],external_pins[cfg['publication_path']]['bytes'],'Publication record actual directory size')

for field,expected in cfg['publication_expected_fields'].items():
    eq(publication[field],expected,'Exact publication field '+field)
eq(publication_response['sha'],pin(publication_response['content'])['git_blob'],'Publication response exact Git identity')
actual_delta={x['filename']:x for x in compare['files']}
expected_delta={directory+'/'+x:('modified',local['payload_file_pins'][x]['git_blob']) for x in local['current_changed_paths']}
expected_delta.update({directory+'/'+x:('added',local['payload_file_pins'][x]['git_blob']) for x in local['added_paths']})
expected_delta[packet['workflow_path']]=('modified',local['workflow']['git_blob'])
expected_delta.update({path:('added',v['git_blob']) for path,v in external_pins.items()})
eq(len(actual_delta),len(compare['files']),'No duplicate whole-parent difference paths')
eq(set(actual_delta),set(expected_delta),'Exact whole-parent changed path set')
for path,(status,sha) in expected_delta.items():
    eq(actual_delta[path]['status'],status,'Exact whole-parent status '+path)
    if 'sha' in actual_delta[path]:eq(actual_delta[path]['sha'],sha,'Exact whole-parent final blob '+path)
eq(sum(x['status']=='modified' for x in compare['files']),70,'Exactly69 payload changes plus workflow')
eq(sum(x['status']=='added' for x in compare['files']),188+len(external_pins),'Exactly188 payload additions plus frozen external custody')
eq(sum(x['status'] not in ['modified','added'] for x in compare['files']),0,'No deletion or renamed path')
eq(actual_delta[packet['workflow_path']]['additions'],3,'Workflow changes only two titles and manifest line')
eq(actual_delta[packet['workflow_path']]['deletions'],3,'Workflow replaces only two titles and manifest line')

raw_reads=[]
for request in read('raw_read_plan.json'):
    response=rawresponse(request['label']);path=request['path'];body=response['content']
    if path.startswith(directory+'/'):expected_body=f[path[len(directory)+1:]]
    elif path==packet['workflow_path']:expected_body=packet['workflow']
    elif path==cfg['local_review_path']:expected_body=localraw.decode()
    elif path==cfg['publication_path']:expected_body=publication_response['content']
    elif path==cfg['archive_manifest_path']:expected_body=manifest_response['content']
    else:raise AssertionError('Unexpected critical raw request '+path)
    eq(body,expected_body,'Entire candidate raw file equality '+request['label'])
    eq(response['sha'],pin(body)['git_blob'],'Actual raw returned Git identity '+request['label'])
    eq(response['encoding'],'utf-8','Actual raw UTF8 encoding '+request['label'])
    ok(candidate in response['display_url'] and path in response['display_url'],'Raw complete immutable URL '+request['label'])
    raw_reads.append({'label':request['label'],'commit':candidate,'path':path,**pin(body)})
actual_input=json.loads(rawresponse('input')['content'])
eq(actual_input['scope'],local['scope'],'Complete actual input scope exact')
eq([actual_input['scope'][k] for k in ['new_module_count','new_endpoint_count','new_native_processes','old_module_count','old_native_processes','project_import_closure_count']],[17,23,51,36,0,53],'Exact current scope17/full23/51/old36/native0/closure53')
eq(len(actual_input['modules']),17,'Exactly17 current ordered targets')
type_bindings=[]
for n,row in enumerate(actual_input['modules']):
    audit=rawresponse('audit_%02d'%n)['content']
    eq(row['audit_header']+'\n'.join(row['type_examples'])+'\n'+''.join('#print axioms '+x+'\n' for x in row['endpoints']),audit,'Actual full audit native rendering '+row['module'])
    eq(row['audit_header']+'\n\n'.join(x.rstrip('\n') for x in row['type_examples'])+'\n\n'+'\n'.join('#print axioms '+x for x in row['endpoints'])+'\n',audit,'Actual full audit independent rendering '+row['module'])
    eq(re.findall(r'^#print axioms (\S+)$',audit,re.M),row['endpoints'],'Actual complete axiom endpoint list '+row['module'])
    eq(len(re.findall(r'^example(?:\s|:|$)',audit,re.M)),local['scope']['per_module_endpoint_counts'][n],'Actual expanded full example count '+row['module'])
    type_bindings.append({'module':row['module'],'full_types':len(row['endpoints']),'audit':pin(audit),'endpoints':row['endpoints']})
eq(sum(x['full_types'] for x in type_bindings),23,'All23 actual expanded types retained')
eq(local['source_performance_canonically_verified'],False,'Canonical performance remains unverified before new receipts')
eq(local['original_prefix_ledger'],pin(f['history/original-e9c3/original_intake_ledger.json']),'Exact original partial-outcome ledger retained')
eq(packet['accepted_original_prefix_verbatim']['original_batch_index'],0,'Exact accepted original index0')
eq(packet['accepted_original_prefix_verbatim']['original_expected_module_count'],18,'Complete original18 batch context retained')
eq(packet['accepted_original_prefix_verbatim']['expected_original_dependency_count'],35,'Complete original35 dependency context retained')
eq(packet['accepted_original_prefix_verbatim']['accepted_original_prefix_count'],1,'Exactly one genuine prior accepted target')
eq(packet['canonical_source_performance_verified'],False,'No local-to-canonical performance promotion')

binding_count=len(u.checks)
report={
 'schema':'remaining17-r3-independent-immutable-controller-review-v1','status':'PASS_STATIC_CONTROLLER_SOURCE_BINDINGS_ORIGINAL_PREFIX_AND_IMMUTABLE_CANDIDATE_NO_NATIVE',
 'reviewer':'verification_route','controller_author':'support_witness_lean','activation_owner':'root','candidate':candidate,'root_tree':cfg['root_tree'],'payload_subtree':local['payload_subtree'],
 'required_primary_parent':packet['required_primary_parent'],'ordered_parents':[x['sha'] for x in commit['parents']],'directory':directory,'branch':packet['branch'],'driver':packet['driver'],'workflow_path':packet['workflow_path'],'scope':local['scope'],
 'input':local['input'],'manifest':local['manifest'],'workflow':local['workflow'],
 'local_review':{'commit':candidate,'path':cfg['local_review_path'],**pin(localraw),'checks':6776,'findings':22},'independent_local_review_body':local,
 'recovery_validation':{'report':pin(recovery_raw),'body':recovery,'actual_manifest':{'commit':candidate,'path':cfg['archive_manifest_path'],**pin(manifest_response['content'])},'part_paths':cfg['archive_part_paths'],'raw_full_packet_created':False,'duplicate_packet_downloaded':False},
 'immutable_binding':{'actual_commit':commit,'payload_leaf_count':len(leaves),'nested_tree_count':len(nodes),'immediate_entry_count':len(children),'whole_parent_difference_count':len(actual_delta),'whole_parent_difference':compare['files'],'critical_full_raw_readbacks':raw_reads,'publication':{'commit':candidate,'path':cfg['publication_path'],**pin(publication_response['content'])},'full_type_bindings':type_bindings},
 'local_check_count':6776,'recovery_check_count':119,'binding_check_count':binding_count,'check_count':6776+119+binding_count,'binding_checks':u.checks,
 'check_schema':'Each item is an executed check-name string. A mismatch raises before this report is written. All original6776 local checks and119 streaming-recovery checks are embedded verbatim.',
 'canonical_source_performance_verified':False,'owner_reported_local_diagnostic_pass':True,'owner_local_full_runtime_manifest_verified':False,
 'new_canonical_acceptances_claimed':0,'reviewer_controller_executions':0,'reviewer_adapter_executions':0,'reviewer_native_executions':0,'repeated_original_receipt_intakes':0,'repeated_old_native_executions':0,'reviewer_ref_mutations':0,
 'native_outcome':'PENDING_ROOT_FRESH_ACTIVATION_AND_GENUINE_ORIGINAL_RECEIPTS','p196_status':'UNRESOLVED','program':pin(Path(__file__).read_bytes())}
body=json.dumps(report,ensure_ascii=False,indent=2)+'\n';(D/'verification_final_controller_review.json').write_text(body)
if (D/'verification_final_controller_review.json').read_text()!=body:raise AssertionError('Complete final report readback')
identity={'candidate':candidate,'path':'research/checkpoints/serotine91-independent-controller-reviews-20261224/q16-reviewed-closure-remaining17-r3-'+candidate[:8]+'.json',**pin(body),'local_checks':6776,'recovery_checks':119,'binding_checks':binding_count,'checks':report['check_count'],'program':report['program']}
(D/'FINAL_REVIEW_PIN.json').write_text(json.dumps(identity,indent=2)+'\n');print(json.dumps(identity,indent=2))
