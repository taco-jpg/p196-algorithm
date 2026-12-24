#!/usr/bin/env python3
"""Prepare one isolated two-consumer hosted route; no network, proof process or ref change."""
from pathlib import Path
import ast,copy,difflib,hashlib,json
ROOT=Path('/workspace/scratch/ee28969dc423');BASE=ROOT/'evidence/future5_controls_v2'
REF=ROOT/'evidence/future5_reconstruction';OUT=ROOT/'evidence/future5_hosted'
CP='research/checkpoints/serotine24-same-tail-20261224/'
PACKET=CP+'hosted-future5-consumers-v2'
BRANCH='research/serotine24-width2-consumers-hosted-5-20261224'
WORKFLOW='serotine24-width2-consumers-hosted-5.yml'
REPO='taco-jpg/p196-algorithm'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(Path(p).read_text())
def canonical(x):return (json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
def put(p,data):
 p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==data,'Frozen hosted file differs: '+str(p)
 else:p.write_bytes(data)
 return p
def save(p,x):return put(p,canonical(x))
def pin(p):return {'path':Path(p).name,'sha256':sha(p),'bytes':Path(p).stat().st_size}
def nodes(text,kind=ast.FunctionDef):
 lines=text.splitlines(keepends=True)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(text).body if isinstance(n,kind)}
def replace_functions(text,replacements,remove=()):
 lines=text.splitlines(keepends=True)
 for n in sorted([n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)],key=lambda n:n.lineno,reverse=True):
  if n.name in replacements:lines[n.lineno-1:n.end_lineno]=[replacements[n.name]+'\n']
  elif n.name in remove:lines[n.lineno-1:n.end_lineno]=[]
 return ''.join(lines)
def replace_constants(text,replacements):
 lines=text.splitlines(keepends=True)
 for n in sorted([n for n in ast.parse(text).body if isinstance(n,ast.Assign)],key=lambda n:n.lineno,reverse=True):
  if len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in replacements:
   name=n.targets[0].id;lines[n.lineno-1:n.end_lineno]=[name+' = '+replacements[name]+'\n']
 return ''.join(lines)
OUT.mkdir(parents=True,exist_ok=True)
spec=read(BASE/'capsules.json');old_host=(REF/'host_reference/host_runner.py').read_text()
assert sha(REF/'host_reference/host_runner.py')=='f6acc60fa887e3a4aa2b5b40fd227429e5ecb3ea86a2097ff71179d4209256f4'
oldf=nodes(old_host);controller_ids={}
for key,capsule in spec['capsules'].items():
 identities=read(BASE/key/'review_request.json')['identities'];controller_ids[key]=identities
 review=read(BASE/key/'delta_review.json');assert review['status']=='PASS'
 assert all(review[k]==v for k,v in identities.items())
 n=len(capsule['endpoints']);gdir=BASE/key
 changes={}
 changes['check_manifest']=oldf['check_manifest'].replace('p196-isolated-hosted-depth2-v1','p196-isolated-hosted-consumer-v2').replace(
  '(31,103,13)','(ENDPOINT_COUNT,113,3)').replace("path.parent/'hosted_review.json'","path.parent/(CAPSULE+'_hosted_review.json')")
 changes['authorization']=oldf['authorization'].replace('AUTHORIZED_ISOLATED_HOSTED_DEPTH2','AUTHORIZED_ISOLATED_HOSTED_FUTURE5')
 changes['prepared']=oldf['prepared'].replace('range(11)','range(1)').replace('[8,0]+[3]*10+[1]','[ENDPOINT_COUNT,0,ENDPOINT_COUNT]')
 changes['execute_stage']=oldf['execute_stage'].replace('0<=index<13','0<=index<3')
 changes['assert_complete']=oldf['assert_complete'].replace('p196-isolated-hosted-depth2-acceptance-v1','p196-isolated-hosted-consumer-acceptance-v2').replace(
  "'accepted_stage_count':13","'accepted_stage_count':3").replace("'accepted_audit_groups':11","'accepted_audit_groups':1").replace(
  "'physical_return_consumer_included':False","'physical_return_consumer_included':CAPSULE=='physical','forced_inlet_consumer_included':CAPSULE=='forced'")
 changes['main']="""def main():
    p=argparse.ArgumentParser(); p.add_argument('command',choices=['stage','assert-complete'])
    p.add_argument('--manifest',type=Path,required=True); p.add_argument('--authorization',type=Path,required=True)
    p.add_argument('--index',type=int); a=p.parse_args()
    if a.command=='stage':
        need(a.index is not None,'Stage index required'); execute_stage(a.index,a.manifest,a.authorization)
    else:
        assert_complete(a.manifest,a.authorization)"""
 text=replace_functions(old_host,changes,remove=('collect',))
 text=replace_constants(text,{'OUT':'Path('+repr(str(gdir))+')','MODULE':repr(capsule['module']),
  'SOURCE_SHA':repr(capsule['source_sha256']),'CONTROLLER_SHA':repr(identities['controller_sha256']),
  'INPUT_SHA':repr(identities['input_manifest_sha256']),'TARGET':'Path('+repr(capsule['module'].replace('.','/'))+')'})
 text=text.replace('def need(ok, message):','CAPSULE = '+repr(key)+'\nENDPOINT_COUNT = '+str(n)+'\n\ndef need(ok, message):',1)
 text=text.replace('one frozen controller11dc stage per invocation','one frozen reviewed consumer stage per invocation',1)
 p=put(OUT/(key+'_runner.py'),text.encode())
 diff=''.join(difflib.unified_diff(old_host.splitlines(keepends=True),text.splitlines(keepends=True),fromfile='accepted-f6-host-runner.py',tofile=p.name))
 put(OUT/(key+'_runner_delta.diff'),diff.encode())
 runtime_unchanged=['need','sha','read','save','load_gate']
 assert all(nodes(text)[x]==oldf[x] for x in runtime_unchanged)
# Preserve the exact runtime transport/extraction implementations.
old_restore=(REF/'host_reference/restore.py').read_text();rf=nodes(old_restore);rc=nodes(old_restore,ast.ClassDef)
header="""#!/usr/bin/env python3
\"\"\"Restore exact existing bytes on one fresh hosted runner; no compilation or replay.\"\"\"
import argparse,hashlib,json,os,shutil,stat,tarfile,urllib.parse,urllib.request,zipfile
from pathlib import Path
import physical_runner as host
import forced_runner as forced
RUNTIME_PARENT=Path('/workspace/scratch/ffba608bf883/native_runtime')
RUNTIME=RUNTIME_PARENT/'runtime'
CP='research/checkpoints/serotine24-same-tail-20261224/'
REPO='taco-jpg/p196-algorithm'
"""
restore=header+'\n\n'+rc['SafeRedirect']+'\n\n'+'\n\n'.join(rf[x] for x in ['download_artifact','member','restore_runtime'])+'\n\n'+(OUT/'restore_extension.py').read_text()
put(OUT/'restore.py',restore.encode())
assert all(nodes(restore)[x]==rf[x] for x in ['download_artifact','member','restore_runtime'])
assert nodes(restore,ast.ClassDef)['SafeRedirect']==rc['SafeRedirect']
# Add root's current narrow guard review without modifying the35-file control carrier.
for name in ['root_source_guard_review.json','root_source_guard_review.py']:
 put(OUT/name,(BASE/name).read_bytes())
assert sha(OUT/'root_source_guard_review.json')=='6ce7fd69a8782dcc3e0d3288caf6b2258505ac93cf1bf8f96cf6adc9dc951df9'
old_inventory=read(REF/'host_reference/artifact_inventory.json')
checkpoint=read(ROOT/'evidence/future5_control_checkpoint/checkpoint.json')
accepted_checkpoint=read(REF/'accepted41e3/checkpoint_manifest.json')
carriers={
 'controls':{'repository':REPO,'commit':'5d48bb99bb54de2694d597937a309b17e2010f0d',
  'path':CP+'research/future5_reviewed_controls_v2/reviewed_controls.zip','bytes':237581,
  'sha256':'3276ad4cd0f90da4d43dfca160d499a04172d5aa76b686c3852a70c0746a9417'},
 'additional13':{'repository':REPO,'commit':'361fdff2f1eed499384c2c637e2be07d4c48c7e6',
  'path':CP+'research/depth2_lean_source/depth2_additional13.zip','bytes':1615685,
  'sha256':'529c204e0119e70b8a71df12493cb61ecfd2683306adb04d40074052f75eec7d'},
 'accepted_width2':{'repository':REPO,'commit':'41e3e67fadd0669251b840f6ae17c0d42856887f',
  'path':CP+'evidence/depth2-run-51668827495/verified_acceptance_carrier.zip','bytes':3157267,
  'sha256':'6ef5bef4a3c834ce6bfa71c1c6a4097b893b096cd96e8193802fb3dd319222aa'}}
inventory={'schema':'p196-future5-exact-hosted-artifact-inventory-v2','providers':old_inventory['providers'],
 'runtime':old_inventory['runtime'],'repository_carriers':carriers,'control_files':checkpoint['files'],
 'certificate_carrier_members':accepted_checkpoint['carrier_members'],
 'certificate_artifact_manifest_sha256':'b3a87f1bc32c672bfcc66e6c6218927f104839009ccc4a43b3602c3dd2467204',
 'prior_accepted_module_count_per_capsule':113,'old_library_pair_partition':{'e8_original':99,'additional13':13,'accepted_width2':1},
 'accepted_proofs_rebuilt':0,'accepted_proofs_replayed':0,'native_processes_launched':0}
save(OUT/'artifact_inventory.json',inventory)
oldloc={(x['module'],x['role']):x for x in read(REF/'prior103_locators.json')['required_overlay_files']}
old154={x['module']:x for x in read(REF/'original154_dependencies.json')['accepted_imports']}
accepted=read(BASE/'dependencies.json')['accepted_imports'];rows=[]
certificate_module='P196.NeutralNineCap.EightBulkWidthTwoActualInletPathExclusion'
for key in ['physical','forced']:
 manifest=read(BASE/key/'input_manifest.json')
 for x in manifest['imports']:
  for role,ext,area in [('source','.lean','sources'),('object','.olean','lib')]:
   name=x['module'];relative=name.replace('.','/')+ext
   if (name,role) in oldloc:
    original=oldloc[name,role];size=original['expected_bytes'];locator=copy.deepcopy(original['locator'])
    assert original['expected_sha256']==x[role+'_sha256']
    if locator['provider']=='github_repository':locator['carrier_key']='additional13'
   elif name==certificate_module:
    size=23326 if role=='source' else 2600264
    locator={'provider':'github_repository','repository':REPO,'carrier_key':'accepted_width2',
     'archive_member_chain':['accepted/'+relative]}
   else:
    original=old154[name];size=original[role+'_bytes']
    assert original[role+'_sha256']==x[role+'_sha256']
    locator={'provider':'github_actions_artifact','repository':REPO,'artifact_id':17787307302,
     'run_id':51633133342,'archive_member_chain':['gate/payload/'+area+'/'+relative]}
   rows.append({'capsule':key,'module':name,'role':role,'destination':x[role],
    'expected_sha256':x[role+'_sha256'],'expected_bytes':size,'locator':locator})
assert len(rows)==452 and len({x['destination'] for x in rows})==452
save(OUT/'input_byte_locators.json',{'schema':'p196-future5-two-sole-overlays-v2','pair_count_per_capsule':113,
 'source_pair_count_shared':113,'files':rows,'native_processes_launched':0,
 'old_proofs_rebuilt':0,'old_proofs_replayed':0,'provider_bytes_will_be_verified_on_fresh_host':True})
# One job, six sequential native stages, no alternate trigger or second workflow.
lines=[
 'name: Serotine24 width2 consumers hosted five',
 'on:','  push:','    branches:','      - '+BRANCH,'    paths:','      - '+PACKET+'/activation.json',
 'permissions:','  contents: read','  actions: read','concurrency:',
 '  group: serotine24-width2-consumers-hosted-five','  cancel-in-progress: false',
 'jobs:','  frozen-consumers:','    runs-on: ubuntu-24.04','    timeout-minutes: 240','    env:',
 '      PACKET: '+PACKET,'      PYTHONDONTWRITEBYTECODE: "1"','      PYTHONUNBUFFERED: "1"','    steps:',
 '      - name: Check out exact activation commit','        uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262',
 '        with:','          ref: ${{ github.sha }}','          fetch-depth: 1','          persist-credentials: false',
 '      - name: Restore exact accepted runtime and113 pairs','        id: restore','        timeout-minutes: 25',
 '        env:','          GH_TOKEN: ${{ github.token }}','        shell: bash','        run: |',
 '          set -euo pipefail','          mkdir -p "$RUNNER_TEMP/p196-r24-future5-hosted-logs"',
 '          sudo install -d -o "$(id -u)" -g "$(id -g)" /workspace/scratch',
 '          python "$PACKET/restore.py" --packet "$PACKET" 2>&1 | tee "$RUNNER_TEMP/p196-r24-future5-hosted-logs/restore.log"']
def collection(tag,condition):
 lines.extend(['      - name: Preserve '+tag+' actual evidence','        id: collect_'+tag,'        if: '+condition,
 '        timeout-minutes: 5','        shell: bash','        run: |','          set -euo pipefail',
 '          python "$PACKET/collect.py" --packet "$PACKET" --destination "$RUNNER_TEMP/p196-r24-future5-'+tag+'"',
 '      - name: Upload '+tag+' actual evidence','        id: upload_'+tag,
 "        if: ${{ always() && steps.collect_"+tag+".outcome == 'success' }}",
 '        timeout-minutes: 10','        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02','        with:',
 '          name: serotine24-future5-${{ github.run_id }}-${{ github.run_attempt }}-'+tag,
 '          path: ${{ runner.temp }}/p196-r24-future5-'+tag,
 '          if-no-files-found: error','          retention-days: 90','          compression-level: 0'])
collection('restore','${{ always() }}')
for key in ['physical','forced']:
 for index in range(3):
  tag=key+str(index)
  lines.extend(['      - name: Execute frozen '+key+' stage'+str(index),'        id: '+tag,
   '        if: ${{ success() }}','        timeout-minutes: 23','        shell: bash','        run: |',
   '          set -euo pipefail',
   '          python "$PACKET/'+key+'_runner.py" stage --index '+str(index)+' --manifest "$PACKET/'+key+'_manifest.json" --authorization "$PACKET/'+key+'_activation.json" 2>&1 | tee "$RUNNER_TEMP/p196-r24-future5-hosted-logs/'+tag+'.log"'])
  if index==2:
   lines.append('          python "$PACKET/'+key+'_runner.py" assert-complete --manifest "$PACKET/'+key+'_manifest.json" --authorization "$PACKET/'+key+'_activation.json" 2>&1 | tee "$RUNNER_TEMP/p196-r24-future5-hosted-logs/'+key+'-complete.log"')
  collection(tag,"${{ always() && steps."+tag+".outcome != 'skipped' && steps."+tag+".outcome != '' }}")
collection('final','${{ always() }}')
workflow=put(OUT/'workflow.yml.txt',('\n'.join(lines)+'\n').encode())
host_files=[pin(OUT/n) for n in ['physical_runner.py','forced_runner.py','restore.py','collect.py',
 'artifact_inventory.json','input_byte_locators.json','workflow.yml.txt','root_source_guard_review.json','root_source_guard_review.py']]
for key,capsule in spec['capsules'].items():
 identities=controller_ids[key]
 manifest={'schema':'p196-isolated-hosted-consumer-v2','capsule':key,'module':capsule['module'],
  'source_sha256':capsule['source_sha256'],'controller_sha256':identities['controller_sha256'],
  'input_manifest_sha256':identities['input_manifest_sha256'],'endpoint_count':len(capsule['endpoints']),
  'input_pair_count':113,'stage_count':3,'limits':spec['limits'],'host_files':host_files,
  'workflow_filename':WORKFLOW,'workflow_trigger_ref':'refs/heads/'+BRANCH,
  'controls_commit':'5d48bb99bb54de2694d597937a309b17e2010f0d',
  'independent_gate_review_sha256':sha(BASE/key/'delta_review.json'),
  'root_current_source_guard_review_sha256':sha(OUT/'root_source_guard_review.json'),
  'actual_prior_certificate_commit':'41e3e67fadd0669251b840f6ae17c0d42856887f',
  'status_at_freeze':'SOURCE_CONTROL_REVIEWED_HOST_ROUTE_REVIEW_PENDING',
  'native_dispatch_authorized':False,'fresh_host_full_runtime_and_library_checks_mandatory':True,
  'new_proof_credit':0,'accepted_proofs_rebuilt':0,'accepted_proofs_replayed':0}
 save(OUT/(key+'_manifest.json'),manifest)
request={'schema':'p196-future5-host-route-review-request-v2','status':'PENDING_INDEPENDENT_HOST_ROUTE_REVIEW',
 'capsules':{key:pin(OUT/(key+'_manifest.json')) for key in ['physical','forced']},
 'native_stages':6,'typed_endpoints':5,'native_processes_launched':0,'branch':BRANCH,'workflow':WORKFLOW,
 'wrapper_baseline_sha256':'f6acc60fa887e3a4aa2b5b40fd227429e5ecb3ea86a2097ff71179d4209256f4',
 'stage_engine_critical_functions_unchanged':22,'runtime_restore_helpers_byte_identical':['SafeRedirect','download_artifact','member','restore_runtime'],
 'current_library_or_runtime_recovery_performed':False,'whole_workflow_native_sequential':True,
 'routing_and_authorization_records_not_fabricated':True}
save(OUT/'review_request.json',request)
print(json.dumps({'status':request['status'],'physical':pin(OUT/'physical_manifest.json'),
 'forced':pin(OUT/'forced_manifest.json'),'workflow':pin(workflow),'native_processes':0},sort_keys=True))

