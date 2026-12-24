from pathlib import Path
import ast,copy,difflib,hashlib,json,zipfile
CP=Path('/workspace/scratch/5c34843965bc/p196-r11/research/checkpoints/serotine11-first-hit');V=CP/'verification';B=V/'hosted_gate_006_lean_environment';O=V/'hosted_gate_007_lean_environment'
P='research/checkpoints/serotine11-entry-refinements-20261224';PACKET=P+'/verification/hosted_gate_007_lean_environment';COMMIT='3c7616a67dde810ff0e0406a8b3c55670f410d71'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def rd(p):return json.loads(Path(p).read_text())
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('xb') as f:f.write(b)
def jp(p,x):put(p,(json.dumps(x,indent=2,sort_keys=True)+'\n').encode())
assert sha(B/'hosted_short_bundle_006.py')=='fd33762e6f723043f334d47f61bf8994cd7964ef70efaaa4515c00122920136c'
assert sha(B/'hosted-config.json.txt')=='8c1a0ab20e6fd8eb9d64762813d3b444045b79f4230129c4c46bc5b5c43de055'
assert sha(B/'research-serotine11-short-bundle-006.yml.txt')=='ea4442413a70e8f0da458997515d3c24e3898bdbc13431e138262329790b95f4'
O.mkdir(exist_ok=False)
original=(B/'hosted_short_bundle_006.py').read_text();script=original
changes=[('len(plan["targets"]) != 1 or len(plan["endpoint_inventory"]) != 1','len(plan["targets"]) != 2 or len(plan["endpoint_inventory"]) != 2'),('Single-target endpoint scope changed','Two-target endpoint scope changed'),('p196-hosted-short-bundle-006','p196-hosted-short-bundle-007'),('"targets": 1, "endpoints": 1','"targets": 2, "endpoints": 2'),('result["native_process_count"] != 3','result["native_process_count"] != 5'),('PASSED_SINGLE_TARGET_AND_EXACT_IMPORTED_AUDIT','PASSED_TWO_TARGETS_AND_EXACT_IMPORTED_AUDIT')]
for old,new in changes:assert old in script;script=script.replace(old,new)
ast.parse(script);put(O/'hosted_short_bundle_007.py',script.encode())
put(O/'bootstrap-diff-from006.txt',''.join(difflib.unified_diff(original.splitlines(True),script.splitlines(True),fromfile='accepted-hosted006',tofile='source-only-hosted007')).encode())
pins={'manifest':('short-bundle-007-manifest.json','2aa6313a0673a1237125ad17b1c2ee43d41d8afdc247b4191d2dc0f43cac92c6'),'runner':('run_short_bundle_007.py','2c997bc9e8b3be1b2a3efeedebe4e83c7bfc58a91f5340a38d24321ee2baac4d'),'seal':('short-bundle-007-seal.json','3c69b8982e9061f5ad37626cb1bd0dcbf1f768e97378e3892401ea2e6dc060fb'),'audit':('short-bundle-007-imported-audit.lean.txt','f22a22a422c92004951947d2d37d4bace87ff9c4b28db91a38d595018e650c7c')}
for n,h in pins.values():assert sha(V/n)==h
m=rd(V/pins['manifest'][0]);m6=rd(V/'short-bundle-006-manifest.json');c6=rd(B/'hosted-config.json.txt');deps={d['module']:d for d in m['dependencies']};prior={d['module']:d for d in m6['dependencies']}
assert len(deps)==157 and len(prior)==154 and all(deps[n]==d for n,d in prior.items())
assert [t['module'] for t in m['targets']]==['P196.Direct196Nongrowth.FourZero13IndexFourSmall','P196.Direct196Nongrowth.FourZero13IndexFourTenMarker'] and len(m['endpoint_inventory'])==2
c=copy.deepcopy(c6);c.update({'schema':'p196-isolated-hosted-short-bundle-007-v1','packet_path':PACKET,'workflow_path':'.github/workflows/research-serotine11-short-bundle-007.yml','attempt_directory_prefix':'short-bundle-007-attempt-','hosted_runner_sha256':sha(O/'hosted_short_bundle_007.py'),'accepted_dependency_count':157,'targets':{},'coverage':{'accepted_dependency_count':157,'unchanged_hosted006_pairs':154,'new_accepted_dependency_pairs':3,'earlier_predecessor_target_or_import':False},'provenance':{'accepted_hosted006_control_and_evidence_commit':COMMIT,'prior_hosted_config_sha256':sha(B/'hosted-config.json.txt'),'native007_manifest_sha256':pins['manifest'][1],'independent_native007_review_sha256':'cc1edadb8e8663d62239f964c4c693a30a133b664e643d709cf9dac6ad51e4dd','original_old_record_carriers_reused_without_copy':True,'added_records_are_exact_original_acceptance_bytes':True,'source_targets_remain_uncompiled':True}})
added=[('accepted006','P196.Direct196Nongrowth.FourZero13IndexFourTen','hosted006-run51668595631','5b6dd0b27557cc9ad458de0133a750ed0cab9aa1c4f9782cd0e0814c9f7db250',271563,'target-sources/P196/Direct196Nongrowth/FourZero13IndexFourTen.lean.txt','attempt/produced-objects/P196/Direct196Nongrowth/FourZero13IndexFourTen.olean'),('r90_marker2','P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker','r90-zero-gap-interior-marker2-run51664605023','f0c598418c27e7e4678be8f24479822574fea9750d36742bcac2b58564ed7f8f',7064805,'lean/P196/Actual196NongrowthAdjacency/ZeroGapInteriorMarker.lean','lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapInteriorMarker.olean'),('r90_strip2','P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput','r90-zero-gap-interior-strip2-run51665750362','8b9f7b464bc756a5221c6a7d7e71b89b269f776577402b98f6daf671a9d0f955',7578210,'lean/P196/Actual196NongrowthAdjacency/ZeroGapMarkerOutput.lean','lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapMarkerOutput.olean')]
bindings=[]
for archive,module,folder,digest,size,sm,om in added:
 d=deps[module];zp=V/folder/'original-ci-artifact.zip';assert sha(zp)==digest and zp.stat().st_size==size
 with zipfile.ZipFile(zp) as z:
  for kind,member in [('source',sm),('object',om)]:
   data=z.read(member);assert hashlib.sha256(data).hexdigest()==d[kind+'_sha256'] and len(data)==d[kind+'_bytes']
 c['archives'][archive]={'kind':'repository_file','commit':COMMIT,'path':P+'/verification/'+folder+'/original-ci-artifact.zip','sha256':digest,'bytes':size,'download_limit_bytes':8388608,'format':'zip'}
 c['dependencies'][module]={'source':{'kind':'archive_member','archive':archive,'member':sm},'object':{'kind':'archive_member','archive':archive,'member':om}}
 rec=Path(d['acceptance_record']);assert sha(rec)==d['acceptance_record_sha256'];rp=O/'accepted-records'/(sha(rec)+'.json.txt');put(rp,rec.read_bytes());c['acceptance_records'].append({'bytes':rec.stat().st_size,'original_path':str(rec),'path':PACKET+'/accepted-records/'+rp.name,'sha256':sha(rec)})
 bindings.append({'module':module,'archive':archive,'original_archive_sha256':digest,'immutable_commit':COMMIT,'source_member':sm,'source_sha256':d['source_sha256'],'object_member':om,'object_sha256':d['object_sha256'],'original_acceptance_record_sha256':sha(rec)})
assert set(c['dependencies'])==set(deps) and len(c['archives'])==len(c['acceptance_records'])==10
assert all(c['dependencies'][n]==p for n,p in c6['dependencies'].items()) and all(c['archives'][n]==p for n,p in c6['archives'].items())
assert c['acceptance_records'][:7]==c6['acceptance_records'] and c['runtime']==c6['runtime']
for t in m['targets']:
 rel='verification/short-bundle-007-sources/'+t['module'].replace('.','/')+'.lean.txt';assert sha(CP/rel)==t['source_sha256'];c['targets'][t['module']]={'kind':'carrier_file','path':P+'/'+rel}
c['frozen_bundle']={role:{'installed_name':n,'path':P+'/verification/'+(n+'.txt' if n.endswith('.json') else n),'sha256':h} for role,(n,h) in pins.items()};jp(O/'hosted-config.json.txt',c);jp(O/'added-accepted-provider-bindings.json.txt',bindings)
payload=rd(V/'native007-selfcontained-text-payload.json.txt');carriers={e['path']:e['content'].encode() for e in payload['entries']};assert len(carriers)==26
for role in c['frozen_bundle'].values():assert hashlib.sha256(carriers[role['path']]).hexdigest()==role['sha256']
for t in m['targets']:assert hashlib.sha256(carriers[c['targets'][t['module']]['path']]).hexdigest()==t['source_sha256']
oldwf=(B/'research-serotine11-short-bundle-006.yml.txt').read_text();wf=oldwf.replace('short-bundle-006','short-bundle-007').replace('hosted_gate_006','hosted_gate_007').replace('hosted_short_bundle_006.py','hosted_short_bundle_007.py').replace('single-target-only','two-targets-only').replace('single-target','two-target').replace('gate 006','gate 007').replace('PASSED_SINGLE_TARGET_AND_EXACT_IMPORTED_AUDIT','PASSED_TWO_TARGETS_AND_EXACT_IMPORTED_AUDIT').replace(sha(B/'hosted-config.json.txt'),sha(O/'hosted-config.json.txt')).replace(sha(B/'hosted_short_bundle_006.py'),sha(O/'hosted_short_bundle_007.py'))
assert 'research/serotine11-short-bundle-002-hosted-20261224' in wf and c['workflow_path'] in wf and 'two-targets-only:' in wf and 'if: github.run_attempt == 1' in wf
assert 'result["native_process_count"] != 5' in script
put(O/'research-serotine11-short-bundle-007.yml.txt',wf.encode());put(O/'workflow-diff-from006.txt',''.join(difflib.unified_diff(oldwf.splitlines(True),wf.splitlines(True),fromfile='accepted-inactive006',tofile='source-only-inactive007')).encode());put(O/'prepare_hosted007.py',Path(__file__).read_bytes())
summary={'schema':'p196-hosted007-static-preparation-v1','status':'SOURCE_ONLY_NO_NATIVE_EXECUTION','targets':2,'endpoints':2,'accepted_dependencies':157,'original_acceptance_record_count':10,'remote_archive_count':10,'expected_native_process_count':5,'unchanged_dependency_providers':154,'new_exact_accepted_pairs':bindings,'same_finite_publisher':c['activation_branch'],'prospective_active_workflow':c['workflow_path'],'frozen_files':{n:{'sha256':sha(O/n),'bytes':(O/n).stat().st_size} for n in ['hosted_short_bundle_007.py','hosted-config.json.txt','research-serotine11-short-bundle-007.yml.txt','bootstrap-diff-from006.txt','workflow-diff-from006.txt','prepare_hosted007.py','added-accepted-provider-bindings.json.txt']},'native_commands_run':[],'runtime_or_object_cache_restored':False,'controllers_imported_or_executed':False,'ref_mutations':[],'earlier_predecessor_included':False}
jp(O/'static-preparation-007.json.txt',summary);print(json.dumps(summary,indent=2))
