from pathlib import Path
import ast,hashlib,json,re,zipfile
r=Path('evidence/successor6_hosted');b=Path('evidence/hosted_v2_run_51672746052/snapshot/hosted-packet')
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(Path(p).read_text())
def funcs(p):
 s=p.read_text();return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
m=read(r/'host_manifest.json');assert sha(r/'host_manifest.json')=='7f7c23d61df93f520552dc602d766cc5c284a365893b2f8d9c1fbe0dd089e411'
assert (m['endpoint_count'],m['input_pair_count'],m['stage_count'])==(6,156,4)
for x in m['host_files']:assert sha(r/x['path'])==x['sha256']
old=funcs(b/'host_runner.py');new=funcs(r/'host_runner.py')
assert new['execute_stage']==old['execute_stage'].replace('0<=index<13','0<=index<4')
assert new['collect']==old['collect'].replace('p196-isolated-hosted-v2-artifact-v1','p196-isolated-hosted-successor-six-artifact-v1')
for key in ['need','read','sha','save','load_gate','main']:assert old[key]==new[key],key
br=funcs(b/'restore.py');nr=funcs(r/'restore.py')
for key in ['SafeRedirect','download_artifact','member','restore_runtime']:assert br[key]==nr[key],key
assert {k for k in br if br[k]!=nr[k]}=={'restore_file','main'}
loc=read(r/'input_byte_locators.json')['required_overlay_files'];oldloc=read(b/'input_byte_locators.json')['required_overlay_files']
oldby={(x['module'],x['role']):x for x in oldloc}
assert len(oldloc)==310 and len(loc)==312
for x in loc:
 key=(x['module'],x['role'])
 if key in oldby:
  for field in ['expected_bytes','expected_sha256','locator']:assert x[field]==oldby[key][field],(key,field)
extra=read(r/'checkpoint_restore_map.json')['files'];rows=loc+extra
assert len(extra)==262 and len({x['destination'] for x in rows})==len(rows)==574
assert not any(Path(x['destination']).name=='EightBulkAcceptedSuccessorCounterexample.olean' for x in rows)
carrier=Path('evidence/hosted_v2_run_51672746052/verified_acceptance_carrier.zip');ch=sha(carrier)
assert ch=='5b976148778194278ca99226bee44ceac9cc34016817b7704fb2bd1841d4da0c'
current=0;carried=0
with zipfile.ZipFile(carrier) as z:
 for x in rows:
  if (x.get('module'),x.get('role')) in oldby:continue
  l=x['locator']
  if l['provider']=='github_repository' and l.get('archive_sha256')==ch:
   assert l['commit']=='846c34444dbb2de1ee763d3ffa552682e810fc83' and len(l['archive_member_chain'])==1
   data=z.read(l['archive_member_chain'][0]);carried+=1
  elif l['provider']=='github_repository' and not l['archive_member_chain']:
   assert l['commit'] in ['306c506952ec725fb602e5ad6b60474ebdda285f','846c34444dbb2de1ee763d3ffa552682e810fc83']
   p=Path(x['destination']);assert p.is_file() and not p.is_symlink(),str(p)
   data=p.read_bytes();current+=1
  else:continue
  assert len(data)==x['expected_bytes'] and hashlib.sha256(data).hexdigest()==x['expected_sha256'],x['destination']
assert carried==223 and current==41
g=read(Path('evidence/successor6_gate')/'input_manifest.json');overlay={x['destination']:x['expected_sha256'] for x in loc}
for x in g['imports']:
 for kind in ['source','object']:assert overlay[x[kind]]==x[kind+'_sha256']
workflow=(r/'workflow.yml.txt').read_text()
assert re.findall(r'host_runner.py" stage --index (\d+)',workflow)==['0','1','2','3']
assert workflow.count('uses: actions/upload-artifact@')==6 and workflow.count('if: ${{ always() && steps.collect_')==6
assert 'cancel-in-progress: false' in workflow and 'contents: read' in workflow and 'actions: read' in workflow
assert m['accepted_proof_rebuilds']==m['accepted_proof_replays']==0
assert 'read(' not in new['collect'].replace('read_bytes(','')
report={'schema':'p196-root-successor6-hosted-route-review-v1','status':'PASS','reviewer':'researcher24/root independent hosted route review',
'manifest_sha256':sha(r/'host_manifest.json'),'controller_sha256':m['controller_sha256'],'source_sha256':m['source_sha256'],
'native_processes_launched':0,'current_runtime_and_library_materialization_verified':False,
'changed_native_stage_logic':'Only exact stage index bound13 to4; all22 gate-native functions separately reviewed unchanged.',
'exact_prior310_provider_routes_unchanged':True,'new_v2_carrier_member_routes_verified':carried,'new_plaintext_routes_verified':current,
'unique_destinations':574,'accepted_pairs':156,'new_stages':4,'typed_endpoints':6,'actual_native_acceptance_claimed':False,
'exact_source_gate_review_sha256':sha(Path('evidence/successor6_gate')/'delta_review.json'),
'prior_actual_v2_commit':'846c34444dbb2de1ee763d3ffa552682e810fc83',
'host_runtime_transport_functions_unchanged':['SafeRedirect','download_artifact','member','restore_runtime'],
'failure_collector_uses_raw_bytes_and_fixed_target_paths':True,'original_v2_proofs_rebuilt_or_replayed':0,
'authorization_and_fresh_ref_checks_required_before_activation':True,
'checks':['Exact frozen host files and574 destination hashes/sizes/routes bound.','Four sequential new native actions; six always-run evidence uploads.','Original actual V2 source/object and complete receipt carrier are accepted prerequisites.','No successor object restored or preaccepted; no unrelated pending consumers.','No native process, network recovery or ref update during this review.'],'P196':'UNRESOLVED'}
out=r/'hosted_review.json';out.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':report['status'],'sha256':sha(out),'bytes':out.stat().st_size,'native_processes':0}))
