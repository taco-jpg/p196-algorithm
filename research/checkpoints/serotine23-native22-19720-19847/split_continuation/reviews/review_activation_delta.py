#!/usr/bin/env python3
"""Validate exact metadata activation changes; never activate or launch work."""
from pathlib import Path
import argparse,hashlib,json,os,tempfile
ROOT=Path('/workspace/scratch/2cf5071bbd4d/rup19720_19847/split_continuation')
def info(p):
 b=p.read_bytes();return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def read(p):return json.loads(p.read_bytes())
def main():
 p=argparse.ArgumentParser();p.add_argument('--controls',type=Path,default=ROOT/'hosted_preparation');p.add_argument('--output',type=Path,default=ROOT/'reviews/activation_delta_review.json');a=p.parse_args()
 review=Path(__file__).resolve().parent;contract=read(review/'activation_delta_contract.json');base=review/'activation_baseline';controls=a.controls
 for name,pin in contract['baseline_files'].items():assert info(base/name)['sha256']==pin['sha256'] and info(base/name)['bytes']==pin['bytes'],name
 oldm=read(base/'controls_manifest.json');newm=read(controls/'controls_manifest.json')
 assert set(oldm)==set(newm) and oldm['schema']==newm['schema']
 assert oldm['file_count']==newm['file_count']==23 and set(oldm['files'])==set(newm['files'])
 changed=[]
 for rel,old in oldm['files'].items():
  new=newm['files'][rel];actual=info(controls/rel);assert actual['sha256']==new['sha256'] and actual['bytes']==new['bytes'],rel
  assert set(old)==set(new)=={'sha256','bytes'}
  if old!=new:changed.append(rel)
  if rel not in {'activation.json','plan.json'}:assert old==new,rel
 assert set(changed)=={'activation.json','plan.json'}
 assert newm['total_bytes']==sum(x['bytes'] for x in newm['files'].values())
 for k in set(oldm)-{'files','total_bytes'}:assert oldm[k]==newm[k],k
 olda=read(base/'activation.json');newa=read(controls/'activation.json')
 assert olda['enabled'] is False and olda['status']=='DISABLED_PENDING_INDEPENDENT_REVIEW' and olda['coordination_reference']==''
 assert newa['enabled'] is True and newa['status']=='ENABLED_AFTER_INDEPENDENT_REVIEW'
 assert isinstance(newa['coordination_reference'],str) and 0<len(newa['coordination_reference'].strip())<=2000
 oa=dict(olda);na=dict(newa)
 for k in ['enabled','status','coordination_reference']:oa.pop(k);na.pop(k)
 assert oa==na,'Unreviewed activation field change'
 oldp=read(base/'plan.json');newp=read(controls/'plan.json')
 assert oldp['activation']=='DISABLED_PENDING_REVIEW' and newp['activation']=='ENABLED_AFTER_INDEPENDENT_REVIEW'
 op=dict(oldp);np=dict(newp);op.pop('activation');np.pop('activation');assert op==np,'Unreviewed plan field change'
 assert newa['native_targets']==newp['native_targets']==contract['native_targets']
 assert newa['sole_route'] is True and newa['prior_group_never_reexecuted'] is True
 assert newa['expected_workflow_path']==contract['workflow_path'] and newa['allowed_refs']==contract['allowed_refs']
 assert newm['files']['workflow.yml.disabled']['sha256']==contract['workflow_sha256']
 result={'schema':'p196-root23-split-activation-delta-review-v1','status':'PASS_EXACT_METADATA_ONLY_ACTIVATION_DELTA','baseline_manifest':contract['baseline_files']['controls_manifest.json'],'activated_manifest':info(controls/'controls_manifest.json'),'changed_manifest_entries':sorted(changed),'activation_field_changes':['enabled','status','coordination_reference'],'plan_field_changes':['activation'],'unchanged_control_files':21,'native_targets':contract['native_targets'],'workflow_path':contract['workflow_path'],'workflow_sha256':contract['workflow_sha256'],'coordination_reference':newa['coordination_reference'],'source_or_proof_changes':0,'producer_imports':0,'native_calls':0,'network_calls':0,'ref_mutations':0,'activation_mutations':0,'limitation':'Metadata-only validation establishes no proof acceptance and performs no publication. Published control/workflow blobs require exact readback.'}
 raw=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode();a.output.parent.mkdir(parents=True,exist_ok=True);fd,tmp=tempfile.mkstemp(dir=a.output.parent,prefix=a.output.name+'.')
 with os.fdopen(fd,'wb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
 os.replace(tmp,a.output);print(json.dumps(info(a.output),sort_keys=True))
if __name__=='__main__':main()
