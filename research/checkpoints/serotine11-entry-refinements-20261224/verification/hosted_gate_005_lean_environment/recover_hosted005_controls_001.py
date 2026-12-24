#!/usr/bin/env python3
"""Reconstruct exact hosted005 controls after executor loss; no proof execution."""
from pathlib import Path
import ast,copy,datetime,difflib,hashlib,json
CP=Path('/workspace/scratch/5c34843965bc/p196-r11/research/checkpoints/serotine11-first-hit');V=CP/'verification'
A=V/'hosted004-run51662721544/artifact';O=V/'hosted_gate_005_lean_environment'
P='research/checkpoints/serotine11-entry-refinements-20261224';PACKET=P+'/verification/hosted_gate_005_lean_environment'
CORE='c53a84732cf0ce231f8e65cff10c4592be4d9db4';SOURCE='76c333221006406665b4220f2293ea1e3db41ee7'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def locate(p):
 if p.is_file():return p
 q=p.with_name(p.name+'.txt')
 if q.is_file():return q
 raise FileNotFoundError(p)
def read(p):return json.loads(locate(p).read_text())
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,p;return
 with p.open('xb') as f:f.write(b)
def jp(p,x):put(p,(json.dumps(x,indent=2,sort_keys=True)+'\n').encode())
old_script=locate(A/'hosted_short_bundle_004.py');old_config=locate(A/'hosted-config.json');old_workflow=locate(A/'workflow-controls/research-serotine11-short-bundle-004.yml.txt')
assert sha(old_script)=='9cce9ecdc12bacb49c46d03ad62735055eed0e32b84af44abd6e6a6446c9915e'
assert sha(old_config)=='343a6c9b4403285a438570cd32385751a4a376b71aa7b07a6e8584b45feb5c78'
assert sha(old_workflow)=='37506b53fb68b9023e51278936320f28bab30e016b8e61b79ca357313185e752'
original=old_script.read_text();script=original
for x,y in [('len(plan["targets"]) != 3 or len(plan["endpoint_inventory"]) != 15','len(plan["targets"]) != 3 or len(plan["endpoint_inventory"]) != 6'),('p196-hosted-short-bundle-004','p196-hosted-short-bundle-005'),('"targets": 3, "endpoints": 15','"targets": 3, "endpoints": 6')]:
 assert script.count(x)==1;script=script.replace(x,y)
ast.parse(script);put(O/'hosted_short_bundle_005.py',script.encode());assert sha(O/'hosted_short_bundle_005.py')=='da9b5e7fc435584fd6d39f50867856e44a2a08f13ab8d3f78a2fe0db9a1abeb1'
pins={'manifest':('short-bundle-005-manifest.json','e2a91f6a7aa3630f08f9f23e25e6b17a85ad59821bc32ceb7d03ebbd944f94fe'),'runner':('run_short_bundle_005.py','036fb860b5876eff63b0acb1806f90590e9578529a2c114d9b447840238fb9a7'),'seal':('short-bundle-005-seal.json','3a7857ad9019c512cdf435772602cc22b44730a52fd7deeb32025e31e0e7020f'),'audit':('short-bundle-005-imported-audit.lean.txt','7cf5fd1c13bcd21831da663face589e306aee0199fa900174d74dbcc02a18abf')}
for n,h in pins.values():assert sha(locate(V/n))==h
m=read(V/pins['manifest'][0]);m4=read(A/'original/short-bundle-004-manifest.json.txt');c4=read(old_config);olddeps={d['module']:d for d in m4['dependencies']}
i4p=locate(V/'hosted004-run51662721544/accepted-cache-intake.json');i90p=locate(V/'r90-zero-gap-carry-completion3-run51662109622/accepted-intake.json')
assert sha(i4p)=='f3aa3b89297d8bf1efa794366e01a44bc756e18afa1b8629934e4f96975ca309'
assert sha(i90p)=='3686b7a94da30d9249d99e0d4ff69f0ddb4c644a210852988335d7854cd102ef'
i4=read(i4p);i90=read(i90p);a2=next(r for r in i4['modules'] if r['module']=='P196.Direct196Nongrowth.FourZero13DoubleGrowth');r90=i90['accepted_module'];rows={a2['module']:a2,r90['module']:r90}
providers={a2['module']:{'source':{'kind':'archive_member','archive':'accepted004','member':a2['source_archive_member']},'object':{'kind':'archive_member','archive':'accepted004','member':a2['object_archive_member']}},r90['module']:{'source':{'kind':'archive_member','archive':'r90_zero_gap','member':'lean/P196/Actual196NongrowthAdjacency/ZeroGapCarryCompletion.lean'},'object':{'kind':'archive_member','archive':'r90_zero_gap','member':'lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapCarryCompletion.olean'}}}
added_archives={'accepted004':{'kind':'repository_file','commit':CORE,'path':P+'/verification/hosted004-run51662721544/original-ci-artifact.zip','sha256':'847b2b9b0c28b75d44c0824adad1d4e0b8730553f92acce901ee5f02fbab258f','format':'zip','download_limit_bytes':8*1024**2},'r90_zero_gap':{'kind':'repository_file','commit':CORE,'path':P+'/verification/r90-zero-gap-carry-completion3-run51662109622/original-ci-artifact.zip','sha256':'cef25b84dda01b02a0ac940892a21ad32e2c853385c1c91a369d9e1048c73150','format':'zip','download_limit_bytes':16*1024**2}}
c=copy.deepcopy(c4);c.update({'schema':'p196-isolated-hosted-short-bundle-005-v1','packet_path':PACKET,'workflow_path':'.github/workflows/research-serotine11-short-bundle-005.yml','attempt_directory_prefix':'short-bundle-005-attempt-','accepted_dependency_count':154,'hosted_runner_sha256':sha(O/'hosted_short_bundle_005.py'),'dependencies':{},'targets':{},'acceptance_records':[],'coverage':{'accepted_dependency_count':154,'unchanged_successful004_pairs':152,'new_originally_accepted_pairs':sorted(rows),'unverified_input_pairs':0},'provenance':{'prior_hosted_config_sha256':sha(old_config),'permanent004_and_r90_original_evidence_commit':CORE,'native005_source_publication_commit':SOURCE,'native005_manifest_sha256':pins['manifest'][1],'successful004_source_commit':i4['source_commit'],'successful004_run_id':i4['run_id'],'original004_intake_sha256':sha(i4p),'r90_original_source_commit':i90['source_commit'],'r90_original_intake_sha256':sha(i90p),'existing_runtime_and_152_provider_mappings_unchanged':True}})
kept=0
for d in m['dependencies']:
 n=d['module']
 if n in olddeps:assert d==olddeps[n];c['dependencies'][n]=copy.deepcopy(c4['dependencies'][n]);kept+=1
 else:
  for k in ['source_sha256','object_sha256','source_bytes','object_bytes','imports']:assert d[k]==rows[n][k]
  c['dependencies'][n]=copy.deepcopy(providers[n])
assert kept==152 and len(c['dependencies'])==154
archives={**c4['archives'],**added_archives};used={c['runtime']['archive']}
for specs in c['dependencies'].values():
 for spec in specs.values():
  if spec['kind']=='archive_member':used.add(spec['archive'])
c['archives']={k:copy.deepcopy(archives[k]) for k in sorted(used)}
records={d['acceptance_record_sha256']:d['acceptance_record'] for d in m['dependencies']}
for h,path in sorted(records.items()):
 p=Path(path)
 if not p.is_file():
  if h==sha(i4p):p=i4p
  elif h==sha(i90p):p=i90p
  else:p=V/'hosted_gate_004_lean_environment/accepted-records'/(h+'.json.txt')
 assert p.is_file() and sha(p)==h
 put(O/'accepted-records'/(h+'.json.txt'),p.read_bytes())
 c['acceptance_records'].append({'bytes':p.stat().st_size,'original_path':path,'path':PACKET+'/accepted-records/'+h+'.json.txt','sha256':h})
assert len(records)==len(used)==7
for t in m['targets']:
 rel='verification/short-bundle-005-sources/'+t['module'].replace('.','/')+'.lean.txt';assert sha(CP/rel)==t['source_sha256'];c['targets'][t['module']]={'kind':'carrier_file','path':P+'/'+rel}
c['frozen_bundle']={role:{'installed_name':n,'path':P+'/verification/'+(n+'.txt' if n.endswith('.json') else n),'sha256':h} for role,(n,h) in pins.items()}
jp(O/'hosted-config.json.txt',c);assert sha(O/'hosted-config.json.txt')=='8ca558df87a6fc29ac88e6e0d36aa467c110cefdeac62efffb2941005a5b3dc9'
oldwf=old_workflow.read_text();wf=oldwf.replace('short-bundle-004','short-bundle-005').replace('hosted_gate_004','hosted_gate_005').replace('hosted_short_bundle_004.py','hosted_short_bundle_005.py').replace('gate 004','gate 005').replace(sha(old_config),sha(O/'hosted-config.json.txt')).replace(sha(old_script),sha(O/'hosted_short_bundle_005.py'))
put(O/'research-serotine11-short-bundle-005.yml.txt',wf.encode());assert sha(O/'research-serotine11-short-bundle-005.yml.txt')=='bd595cf006456afd876e3d6b5f91575d83dfae0ee4105d836773b8b76b9ed136'
put(O/'bootstrap-diff-from004.txt',''.join(difflib.unified_diff(original.splitlines(True),script.splitlines(True),fromfile='original-successful004',tofile='source-only-hosted005')).encode())
put(O/'workflow-diff-from004.txt',''.join(difflib.unified_diff(oldwf.splitlines(True),wf.splitlines(True),fromfile='original-successful004',tofile='inactive-hosted005')).encode())
put(O/'recover_hosted005_controls_001.py',Path(__file__).read_bytes())
recovery={'schema':'p196-hosted005-exact-control-recovery-v1','status':'THREE_ORIGINAL_FROZEN_CONTROL_HASHES_RECOVERED_EXACTLY','recovered_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'cause':'Executor reset removed the prior shared workspace before hosted005 publication. Completed004/R90 evidence and native005 sources were already permanent.','source_publication_commit':SOURCE,'core_original_evidence_commit':CORE,'frozen_controls':{n:{'sha256':sha(O/n),'bytes':(O/n).stat().st_size} for n in ['hosted_short_bundle_005.py','hosted-config.json.txt','research-serotine11-short-bundle-005.yml.txt']},'native005_pins':{role:h for role,(n,h) in pins.items()},'retained_original_accepted_record_hashes':sorted(records),'prior_optional_sidecars_lost':['prepare_hosted005.py','README.md','static-preparation-005.json.txt','remote-provider-closure-005.json.txt','frozen-input-inventory-005.json.txt'],'proof_or_arithmetic_commands_run':[],'runtime_or_accepted_object_cache_rebuilt':False,'github_ref_or_workflow_mutations':[],'notes':'This is a newly timestamped recovery record, not a reconstructed old review receipt. Only identities actually matching the original frozen hashes are claimed byte-identical.'}
jp(O/'recovery-001.json.txt',recovery)
print(json.dumps(recovery,indent=2))
