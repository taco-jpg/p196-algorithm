#!/usr/bin/env python3
"""Read-only transport and scope checks; no native execution or network."""
from pathlib import Path
import ast,hashlib,json,os,re,subprocess,urllib.request,zipfile
ROOT=Path('/workspace/scratch/ee28969dc423')
OUT=Path(__file__).resolve().parent
GATE=ROOT/'evidence/successor6_gate'
PRIOR=ROOT/'evidence/hosted_v2_run_51672746052'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(Path(p).read_text())
def canonical(x):return (json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
attempts=[]
def blocked(*a,**k):
 attempts.append('blocked-entry')
 raise RuntimeError('Source-only transport preflight forbids network and child processes')
for name in ['Popen','run','call','check_call','check_output']:setattr(subprocess,name,blocked)
for name in ['fork','forkpty','posix_spawn','posix_spawnp','system']:
 if hasattr(os,name):setattr(os,name,blocked)
urllib.request.urlopen=blocked
manifest=read(OUT/'host_manifest.json');locators=read(OUT/'input_byte_locators.json');extra=read(OUT/'checkpoint_restore_map.json')
for row in manifest['host_files']:
 p=OUT/row['path'];assert sha(p)==row['sha256'] and p.stat().st_size==row['bytes']
for name in ['host_runner.py','restore.py','build_host.py']:ast.parse((OUT/name).read_text())
inputs=read(GATE/'input_manifest.json');accepted={r['module']:r for r in inputs['imports']}
assert len(accepted)==156 and len(locators['required_overlay_files'])==312
for row in locators['required_overlay_files']:
 e=accepted[row['module']];kind=row['role']
 assert row['destination']==e[kind] and row['expected_sha256']==e[kind+'_sha256']
old=read(PRIOR/'snapshot/hosted-packet/input_byte_locators.json')
old_by={(r['module'],r['role']):r for r in old['required_overlay_files']}
assert len(old_by)==310
for row in locators['required_overlay_files']:
 key=(row['module'],row['role'])
 if key in old_by:
  for field in ['expected_bytes','expected_sha256','locator']:assert row[field]==old_by[key][field]
carrier=PRIOR/'verified_acceptance_carrier.zip'
assert sha(carrier)=='5b976148778194278ca99226bee44ceac9cc34016817b7704fb2bd1841d4da0c'
catalog=read(OUT/'gate_publication_catalog.json');by_remote={r['remote_path']:r for r in catalog['files']}
actual_plain={r['remote_path']:Path(r['local_path']) for r in catalog['files']}
prefix='research/checkpoints/serotine24-same-tail-20261224/hosted-v2-31/runs/51672746052/'
rows=locators['required_overlay_files']+extra['files'];seen={};carrier_rows=plain_rows=0
with zipfile.ZipFile(carrier) as z:
 for row in rows:
  dest=row['destination'];assert dest not in seen;seen[dest]=row
  locator=row['locator']
  if locator['provider']!='github_repository':continue
  if locator['commit']=='23c40522c67ab9f4482f0f2bebc7e962826c821a':continue
  if locator['archive_member_chain']:
   assert locator['archive_sha256']==sha(carrier) and len(locator['archive_member_chain'])==1
   data=z.read(locator['archive_member_chain'][0]);carrier_rows+=1
  else:
   if locator['path'] in actual_plain:p=actual_plain[locator['path']]
   else:
    assert locator['path'].startswith(prefix)
    p=PRIOR/locator['path'][len(prefix):]
   data=p.read_bytes();plain_rows+=1
  assert len(data)==row['expected_bytes'] and hashlib.sha256(data).hexdigest()==row['expected_sha256']
assert len(seen)==manifest['restored_file_count']==extra['unique_destination_count']==574
assert inputs['target']['object'] not in seen
workflow=(OUT/'workflow.yml.txt').read_text()
assert re.findall(r'host_runner.py" stage --index ([0-9]+)',workflow)==['0','1','2','3']
assert workflow.count('uses: actions/upload-artifact@')==6
assert workflow.count('GH_TOKEN:')==1 and 'persist-credentials: false' in workflow
assert '${{ github.sha }}' in workflow and 'actions: read' in workflow and 'contents: read' in workflow
assert 'research/serotine24-successor6-hosted-20261224' in workflow
assert not attempts
report={'schema':'p196-successor-six-transport-source-preflight-v1',
 'status':'PASS_EXACT_TRANSPORT_MAP_AND_FOUR_STAGE_SCOPE',
 'manifest_sha256':sha(OUT/'host_manifest.json'),'controller_sha256':sha(GATE/'gate.py'),
 'source_sha256':manifest['source_sha256'],'restored_destinations':len(seen),'accepted_import_pairs':156,
 'unchanged_prior_accepted_import_file_routes':310,'actual_accepted_v2_carrier_member_routes_checked':carrier_rows,
 'actual_plaintext_provider_routes_checked':plain_rows,'new_native_stages':4,'typed_endpoints':6,
 'artifact_upload_stages':6,'new_target_object_absent_from_restore_map':True,
 'network_or_process_entry_attempts':len(attempts),'native_processes_launched':0,
 'new_runtime_or_old_library_downloads':0,'current_runtime_and_full_library_preflight':False,
 'historical_old_route_provenance':'Actual accepted V2 run51672746052 restored these exact310 provider byte identities.',
 'independent_host_review':'PENDING','new_proof_credit':0,'P196':'UNRESOLVED'}
data=canonical(report);p=OUT/'transport_preflight.json'
if p.exists():assert p.read_bytes()==data
else:p.write_bytes(data)
print(json.dumps({'status':report['status'],'report_sha256':sha(p),'native_processes':0,'checked_new_routes':carrier_rows+plain_rows}))
