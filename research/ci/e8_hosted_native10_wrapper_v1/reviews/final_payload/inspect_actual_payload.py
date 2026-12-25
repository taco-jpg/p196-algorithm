#!/usr/bin/env python3
"""Read-only final binding inspection; no target helper is imported or invoked."""
from pathlib import Path
import ast, hashlib, json, re, subprocess
N=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
T=N/'tooling/native10_publication_payload';P=T/'publication'
C=P/'research/ci/e8_hosted_native10_wrapper_v1';R=N/'tooling/native10_actual_payload_review_v1'
Q=Path('/workspace/library-files/.scratch-e8-public-native9-results')
SOURCE='daff4c8869d7e5b08a2a485dac6af5411666ae6c';TREE='17ff1810635afe75b270c3bfdd1bf8fa20f89205'
PARENT='d3a36f92afa884d8c689e6691a9ad5fb48b3a9e7';BASE='d788998ed6ac44d7ec5c3549ab48990e47ec417d'
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):
 assert p.is_file() and not p.is_symlink(),str(p)
 return p.read_bytes()
def js(p):return json.loads(read(p))
def pin(p,s):
 b=read(p);assert len(b)==s['bytes'] and sha(b)==s['sha256'],str(p)
 return b
def gb(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def git(*a):return subprocess.check_output(['git',*a],cwd=N/'repo')
def printed_endpoints(text):
 stack=[];result=[]
 for line in text.splitlines():
  line=line.strip()
  m=re.fullmatch(r'namespace\s+([A-Za-z0-9_.]+)',line)
  if m:stack.append(m.group(1));continue
  m=re.fullmatch(r'end(?:\s+([A-Za-z0-9_.]+))?',line)
  if m and stack and (m.group(1) is None or m.group(1)==stack[-1]):stack.pop();continue
  m=re.fullmatch(r'#print axioms\s+(\S+)',line)
  if m:
   x=m.group(1);result.append(x if x.startswith('NeutralNineCap.') else '.'.join([*stack,x]))
 return result
def save(name,d):
 b=(json.dumps(d,indent=2,sort_keys=True)+'\n').encode()
 with (R/name).open('xb') as f:f.write(b)
 return {'path':str(R/name),'sha256':sha(b),'bytes':len(b)}
assert sha(read(T/'publication.BOUND_PAYLOAD.json'))=='568b111fda60e0b4f54a08d3b0013f6f33d5885042845b3e1f01e24b80c5212a'
assert sha(read(T/'BINDING_INPUTS.json'))=='edc437ed90d058166273b41a3c9d2d53d1833bc7f066240285486bd59eb426de'
report=js(T/'publication.BOUND_PAYLOAD.json');binding=js(T/'BINDING_INPUTS.json')
expected={x['path']:x for x in report['publication_files']};assert len(expected)==139
rows=[]
for f in P.rglob('*'):
 assert not f.is_symlink(),str(f)
 if not f.is_file():continue
 rel=f.relative_to(P).as_posix();assert rel in expected
 b=pin(f,expected[rel])
 try:b.decode('utf-8');text=True
 except UnicodeDecodeError:text=False
 rows.append({'path':rel,'bytes':len(b),'sha256':sha(b),'git_blob':gb(b),'text':text,'contains_carriage_return':b'\r' in b})
assert {x['path'] for x in rows}==set(expected) and sum(x['bytes'] for x in rows)==49759905
assert len(binding['files'])==130 and binding['binding_status']=='ACTUAL_INPUTS_FROZEN'
for rel,s in binding['files'].items():assert pin(Path(s['path']),s)==read(C/rel),rel
plan=js(C/'wrapper_plan.json');old=js(C/'evidence/original_native9_wrapper_plan.json');proof=plan['proof']
assert sha(read(C/'wrapper_plan.json'))=='c58ba19e8fa693e63c293a9034f9e419cd02e3f2098573a733aac6691907181d'
assert plan['binding_status']=='FROZEN_READY' and plan['pending_bindings']==[] and plan['branch']=='research/e8-hosted-native10'
assert plan['runtime_artifact']==old['runtime_artifact']=={'id':17787232837,'run_id':51633570641,'bytes':964151560,'sha256':'2f1439952fabfd420096a1392c1466d1e2dea76d3ee9e5858f9f94559d5041e0'}
assert plan['limits']==old['limits']
for k in ['base_commit','compiler_sha256','checker_sha256','checker_source_commit','controller_sha256','intake_sha256','utility_sha256']:assert proof[k]==old['proof'][k]
for k in ['archive','base_inventory_counts_preserved_as_history','inventory','manifest_sha256','parts_manifest']:assert plan['intake_transport'][k]==old['intake_transport'][k]
for k in ['base_content_transport','download','installer','packer','parts_reconstruction']:assert plan['helpers'][k]==old['helpers'][k]
w=read(P/plan['workflow_path']).decode();inverse=w
assert sha(w.encode())=='d02e148b6c68c06d226bdcd03086bd0d0d6b27b6181be7b60f9cc92f4b3e42f2'
for c in reversed(report['workflow_replacements']):
 assert inverse.count(c['new'])==c['count'];inverse=inverse.replace(c['new'],c['old'])
ow=read(C/'evidence/original_native9_workflow.yml')
assert inverse.encode()==ow and sha(ow)=='980f8d4d4ab49ad59761d052c49e57fad47bcfcd940904586520ee09b349b7d3'
limits=[int(x) for x in re.findall(r'timeout-minutes: (\d+)',w)]
assert limits[0]==360 and sum(limits[1:])==359
assert 'branches: [research/e8-hosted-native10]' in w and 'cancel-in-progress: false' in w and 'contents: read' in w and 'actions: read' in w
assert not any(x in w for x in ['workflow_dispatch','schedule:','pull_request:'])
deps=[]
for s in [plan['wrapper'],*plan['helpers'].values(),plan['intake_transport']['inventory'],plan['intake_transport']['parts_manifest']]:
 rel=s['path'];f=P/rel if (P/rel).exists() else Q/rel;b=pin(f,s)
 if not (P/rel).exists():assert git('cat-file','blob',PARENT+':'+rel)==b
 deps.append({'path':rel,'bytes':len(b),'sha256':sha(b),'inherited':not(P/rel).exists()})
for rel in ['hosted_native_wrapper.py','intake_delta_content_transport.py','reassemble_delta_parts.py']:ast.parse(read(C/rel),filename=rel)
bs=plan['intake_transport']['parts_manifest'];bp=js(Q/bs['path']);bh=hashlib.sha256();total=0
for i,x in enumerate(bp['parts']):
 assert x['index']==i;b=pin((Q/bs['path']).parent/x['path'],x);bh.update(b);total+=len(b)
assert total==plan['intake_transport']['archive']['bytes'] and bh.hexdigest()==plan['intake_transport']['archive']['sha256']
sp=pin(C/'assets/native10_source_pins.json',{'bytes':proof['plan_bytes'],'sha256':proof['plan_sha256']});s=json.loads(sp)
assert git('rev-parse',SOURCE+'^{tree}').decode().strip()==TREE and git('cat-file','blob',SOURCE+':'+proof['plan_path'])==sp
assert proof['source_commit']==SOURCE and proof['source_tree']==TREE and proof['base_commit']==BASE
fr=js(C/'assets/freeze_receipt.json');assert fr['source_commit']==SOURCE and fr['source_tree']==TREE and fr['source_plan_sha256']==sha(sp)
assert fr['status']=='SOURCE_FROZEN_PROOF_GATE_NOT_RUN' and fr['native_context_status']=='NOT_CREATED_REQUIRES_ACTUAL_HOST_JOB_AND_PATHS'
bundle=pin(P/proof['source_bundle']['path'],proof['source_bundle']);h=bundle.split(b'\n\n',1)[0].splitlines();assert h[0]==b'# v2 git bundle'
prereq=[x[1:].split(b' ',1)[0].decode() for x in h[1:] if x.startswith(b'-')];heads=[x.split(b' ',1) for x in h[1:] if not x.startswith(b'-')]
assert prereq==[BASE] and len(heads)==1 and heads[0][0].decode()==SOURCE and heads[0][1].startswith(b'refs/heads/')
accepted=plan['accepted_input'];assert accepted['pairs']==516 and s['native_input']==accepted
for name,key in [('source_pins.json','source_plan_sha256'),('intake_receipt.json','intake_receipt_sha256'),('modules.json','modules_sha256')]:assert sha(read(N/'intakes/native516'/name))==accepted[key]
am=js(N/'intakes/native516/modules.json');order=s['target_order'];mods=s['modules'];assert len(am)==516
assert len(order)==len(set(order))==len(mods)==102 and order==proof['target_order'] and set(order).isdisjoint(am)
assert [len(mods[x]['endpoints']) for x in order]==proof['endpoint_counts'] and sum(proof['endpoint_counts'])==107
assert s['limits']==plan['limits']['original_proof_stage_limits']
for pk,sk,wk in [('runner_path','runner_sha256','controller_sha256'),('intake_path','intake_sha256','intake_sha256'),('utility_path','utility_sha256','utility_sha256')]:assert sha(git('cat-file','blob',SOURCE+':'+s[pk]))==s[sk]==proof[wk]
seen=set(am);sources=[]
for i,name in enumerate(order):
 item=mods[name];b=git('cat-file','blob',SOURCE+':'+item['path']);assert len(b)==item['bytes'] and sha(b)==item['sha256'],name
 text=b.decode();imports=re.findall(r'^import\s+([A-Za-z0-9_.\x27]+)\s*$',text,re.M);eps=printed_endpoints(text)
 assert imports==item['imports'] and eps==item['endpoints'],name
 assert all(x in seen for x in imports if x.startswith('P196.')),name
 if item['definition_only']:
  assert i==99 and not eps and item['new_mathematical_credit'] is False and item['classification']=='EXACT_RECOVERED_LITERAL_DATA_DEFINITIONS_PENDING_KERNEL'
 else:assert item['classification']=='NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE' and item['new_mathematical_credit'] is True
 sources.append({'index':i,'module':name,'path':item['path'],'bytes':len(b),'sha256':sha(b),'imports':imports,'endpoints':eps,'definition_only':item['definition_only']});seen.add(name)
a=js(C/'assets/d2_assembly_manifest.json');passed=js(C/'assets/d2_passed_manifest.json');mb=js(C/'evidence/d2_manifest_build_receipt.json')
assert a['target_order']==order[:21] and a['leaf_count']==277 and a['total']==219488 and a['parameter'] is None
assert a['generator_sha256']=='87ff37c8fd347728da9c5e016d2a528da7051775412d57c6e14351e577db1be0'
assert a['input_manifest_sha256']==sha(read(C/'assets/d2_passed_manifest.json'))==mb['manifest_sha256']
assert mb['status']=='ACTUAL277_ACCEPTED_LEAVES_BOUND_ASSEMBLER_NOT_RUN' and mb['common_intake_pairs']==516 and len(passed['leaves'])==277
for x,y in [('pairs','pairs'),('modules_sha256','modules_sha256'),('receipt_sha256','intake_receipt_sha256'),('source_plan_sha256','source_plan_sha256')]:assert passed['accepted'][x]==accepted[y]
for name in order[:21]:
 g=a['generated_modules'][name];m=mods[name];assert g['source']['sha256']==m['sha256'] and g['source']['bytes']==m['bytes'] and g['imports']==m['imports'] and g['endpoints']==m['endpoints']
assert mods[order[21]]['sha256']=='92482b223e12e1b31eb2c39e8081f87a7d4ad8cb09b8813100a551ecef41e826'
d3=js(C/'assets/d3_source_manifest.json');assert len(d3['new_blocks'])==77 and [x['module'] for x in d3['new_blocks']]==order[22:99]
for b in d3['new_blocks']:
 m=mods[b['module']];assert m['sha256']==b['source_sha256'] and m['bytes']==b['bytes'] and m['imports']==b['imports'] and m['endpoints']==[b['theorem']]
 assert b['parameter']=='NeutralNineCap.EightBulkDepthChainProduction.D2Inverse'
 assert m['range']=={'kind':'source','depth':3,'start':b['start'],'count':b['count'],'parameter':b['parameter']} and m['private_intervals']==b['private_intervals']
assert sum(x['count'] for x in d3['new_blocks'])==78388 and d3['prior_accepted_indices']==576 and d3['domain']==78964
assert [mods[x]['sha256'] for x in order[99:]]==['f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a','090b257aee4ee528767279f6f1441d9721ad6e321d8979563c993517e47ac57f','100d226a5b260c9a29a746599762c9a55bbc9ca92c0a7c7218a98cd8678e62b7']
pack=js(C/'assets/delta_pack_receipt.json');parts=js(C/'assets/intake516_delta_parts/PARTS.json');tr=plan['intake_transport']
assert pack['status']=='EXACT_DELTA_CONTENT_TRANSPORT_PACK_PASS' and pack['accepted_input']==accepted and pack['proof_or_intake_invocations']==0
assert pack['base_archive_modified'] is False and pack['original_receipts_rewritten'] is False and pack['original_source_unchanged'] is True
assert pack['base_archive']=={'bytes':tr['archive']['bytes'],'sha256':tr['archive']['sha256'],'manifest_sha256':tr['manifest_sha256']}
assert sha(read(C/'assets/intake516_delta_manifest.json'))==pack['delta_manifest_sha256']==tr['delta_manifest_sha256']
assert pack['delta_archive_bytes']==parts['archive_bytes']==tr['delta_archive']['bytes']==39078378
assert pack['delta_archive_sha256']==parts['archive_sha256']==tr['delta_archive']['sha256']
assert len(parts['parts'])==(parts['archive_bytes']+parts['chunk_bytes']-1)//parts['chunk_bytes']==10
dh=hashlib.sha256()
for i,x in enumerate(parts['parts']):
 assert x['index']==i and x['path']==f'part-{i:03d}.bin' and x['bytes']==min(parts['chunk_bytes'],parts['archive_bytes']-i*parts['chunk_bytes'])
 dh.update(pin(C/'assets/intake516_delta_parts'/x['path'],x))
assert dh.hexdigest()==parts['archive_sha256']
iv=js(T/'INVOCATION.json');assert iv['status']=='PASSED' and iv['exit_code']==0 and iv['wall_timeout'] is False and iv['proof_intake_predicate_graph_calls']==0
assert iv['source_sha256']==report['builder_sha256']=='6a4c10e88b8f56b5b406df82d279a8c372c59f725147b4febad384a5f4bde9ca'
assert iv['binding_sha256']==report['bindings_sha256']==sha(read(T/'BINDING_INPUTS.json'))
assert sha(read(T/'stdout.log'))==iv['stdout_sha256'] and sha(read(T/'stderr.log'))==iv['stderr_sha256']
parent_blobs={x.split(b'\t',1)[0].split()[2].decode() for x in git('ls-tree','-r',PARENT).splitlines()}
uploaded={x['git_blob'] for x in js(N/'tooling/native10_delta_parts_git_upload_v1/UPLOAD_MAPPING.json')['files']}
for row in rows:
 row['known_in_parent']=row['git_blob'] in parent_blobs;row['already_uploaded_opaque_part']=row['git_blob'] in uploaded
 row['needs_large_or_binary_upload']=not(row['known_in_parent'] or row['already_uploaded_opaque_part']) and (not row['text'] or row['bytes']>262143 or row['contains_carriage_return'])
result={'schema':'frontier-audit-native10-actual-binding-checks-v1','status':'PASS_READ_ONLY_ACTUAL_BINDING_CHECKS','bound_report_sha256':sha(read(T/'publication.BOUND_PAYLOAD.json')),'binding_sha256':sha(read(T/'BINDING_INPUTS.json')),'publication_files':rows,'publication_count':len(rows),'publication_bytes':sum(x['bytes'] for x in rows),'binding_input_count':130,'workflow_inverse_byte_exact':True,'workflow_replacement_groups':7,'workflow_sha256':sha(w.encode()),'wrapper_plan_sha256':sha(read(C/'wrapper_plan.json')),'baseline_dependencies':deps,'source_commit':SOURCE,'source_tree':TREE,'source_plan_sha256':sha(sp),'source_bundle_sha256':sha(bundle),'bundle_prerequisites':prereq,'accepted_input':accepted,'target_count':102,'endpoint_count':107,'definition_only_modules':1,'targets':sources,'all_targets_absent_from_accepted516':True,'all_imports_available_from_516_or_prior_targets':True,'d2_assembly_modules':21,'d3_coverage_modules':1,'d3_composite_modules':77,'d3_new_indices':78388,'d4_modules':3,'new_kernel_acceptance_claimed':False,'metadata_only_git_reads':True,'proof_checker_intake_builder_or_query_invocations':0,'archive_restore_or_repack_invocations':0,'checkout_mutations':0}
rr=save('ACTUAL_BINDING_CHECKS.json',result);needed=[x for x in rows if x['needs_large_or_binary_upload']]
bb=save('BLOB_PREPARATION.json',{'schema':'native10-actual-payload-blob-preparation-v1','parent_commit':PARENT,'files':rows,'new_large_or_binary_files':needed,'known_parts_reused':10})
print(json.dumps({'status':result['status'],'checks':rr,'blob_preparation':bb,'files':139,'bytes':49759905,'targets':102,'endpoints':107,'new_uploads':needed}))
