"""Retain the original whole source review and separately bind the actual-diagnostic delta."""
from pathlib import Path
import copy,hashlib,importlib.util,json,re
def normal(x):return {k:x[k] for k in ('bytes','sha256','git_blob')}
def verify_source_peers(C,W,exact,need):
 d=C['native_source_repair']
 original_helper=W/'controls/source_peer_original.py'
 exact(original_helper.read_bytes(),d['original_source_peer'])
 spec=importlib.util.spec_from_file_location('p196_621_historical_source_peer',original_helper);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
 oldC=copy.deepcopy(C);oldC['targets'][0]['source']=d['historical_source'];oldC['targets'][0]['source_path']='input/native_repair/failed_source.lean'
 m.verify_source_peers(oldC,W,exact,need)
 root=W/'peers/native_delta';mp=json.loads((root/'path_map.json').read_bytes())
 for x in mp['files']:exact((root/x['relative_path']).read_bytes(),x)
 report=json.loads((root/'review.json').read_bytes());checks=json.loads((root/'checks.json').read_bytes());assessments=json.loads((root/'assessments.json').read_bytes())
 need(mp['status']==report['status']=='PASS_NARROW_SOURCE_ONLY_UNCOMPILED','native normalization peer status')
 need(mp['passed']==report['passed']==checks['passed']==len(checks['checks'])==33 and mp['failed']==report['failed']==checks['failed']==0 and all(x['passed'] for x in checks['checks']),'complete33 delta checks')
 need(report['unresolved_findings']==[] and mp['unresolved_findings']==0,'no unresolved normalization finding')
 need(mp['assessment_count']==report['assessment_count']==assessments['assessment_count']==len(assessments['assessments'])==4 and report['assessments']==assessments['assessments'],'four complete narrow assessments')
 need(report['reviewer']=='/root/lean_environment' and report['source_author']=='/root' and report['reviewer_candidate_edits']==0,'independent normalization roles')
 need(report['original_whole_peer']=='96693022a141480f0c3f796cb0ec3381e37071a5' and report['compiled_candidate'] is False and report['native_acceptance'] is False,'historical whole review and source-only delta')
 need(report['native_actions']==report['accepted_provider_rebuilds']==report['accepted_provider_replays']==0,'no peer native/provider work')
 old=(W/'input/native_repair/failed_source.lean').read_bytes();new=(W/C['targets'][0]['source_path']).read_bytes();audit=(W/C['targets'][0]['audit_path']).read_bytes()
 exact(old,report['old_source']);exact(new,report['source']);exact(audit,report['audit'])
 need(normal(C['targets'][0]['source'])==normal(mp['source'])==normal(report['source'])==normal(d['selected_source']),'selected normalized source identity')
 need(normal(d['historical_source'])==normal(mp['old_source'])==normal(report['old_source']),'historical failed source identity')
 need(normal(C['targets'][0]['audit'])==normal(report['audit']),'whole audit remains literal')
 forward=old.decode();inverse=new.decode()
 need(len(report['exact_edits'])==2,'two insertion sites')
 for e in report['exact_edits']:
  need(forward.count(e['before'])==1 and inverse.count(e['after'])==1,'normalization edit unique')
  forward=forward.replace(e['before'],e['after'],1);inverse=inverse.replace(e['after'],e['before'],1)
 need(forward.encode()==new and inverse.encode()==old and len(new)-len(old)==99,'whole99-byte inverse')
 oldh=re.findall(r'(?ms)^theorem (\w+)\b(.*?)\s*:=',old.decode());newh=re.findall(r'(?ms)^theorem (\w+)\b(.*?)\s*:=',new.decode())
 need(oldh==newh and len(newh)==4 and [dict(name=n,complete_type=t) for n,t in newh]==report['public_types'],'all full4 public types literal')
 author=W/'input/native_repair/author/repair_record.json';exact(author.read_bytes(),report['repair_record'])
 failure=W/'input/native_repair/failure'
 for name,key in [('outcome.json','failure_outcome'),('strict-build.json','failure_action'),('strict-build.log','failure_log')]:exact((failure/name).read_bytes(),report[key])
 out=json.loads((failure/'outcome.json').read_bytes());act=json.loads((failure/'strict-build.json').read_bytes())
 need(out['status']=='FAILED_PRESERVED' and out['actions']==[act] and act['name']=='strict-build' and act['exit_code']==1 and not act['wall_timeout'],'original sole concrete failure retained')
 need(act['log_sha256']==hashlib.sha256((failure/'strict-build.log').read_bytes()).hexdigest(),'original log bound')
