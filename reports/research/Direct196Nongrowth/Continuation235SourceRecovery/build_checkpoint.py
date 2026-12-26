#!/usr/bin/env python3
"""Build the authorized source/recovery checkpoint. No Git or native action."""
from pathlib import Path
import hashlib,json
R=Path('/workspace/scratch/ab208c869d0b')
D=R/'recovery/support_source_checkpoint_235'
P='reports/research/Direct196Nongrowth/Continuation235SourceRecovery'
CP='research/checkpoints/serotine91-repeat-zero-incoming-and-mirrored-following-20261224'
parent='f22f88475fc3791651e3d83034880b5a985e092e'
base='865c1bb8ff4979f6da4ff9e82222c45859dd70da'
branch='research/serotine91-continuation-1105-20261224'
rows={}
def pin(b):
    if isinstance(b,str):b=b.encode()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def add(path,body,origin):
    p=pin(body)
    assert not path.startswith(('.github/','docs/')) and path not in ['AGENTS.md','README.md','RESULTS.md']
    assert path not in rows or rows[path]['pin']==p,path
    rows[path]=dict(path=path,mode='100644',type='blob',content=body,pin=p,origin=origin)
def ref(path,p,origin):
    assert path not in rows,path
    rows[path]=dict(path=path,mode='100644',type='blob',sha=p['git_blob'],pin=p,origin=origin)
def local(path,p):add(path,p.read_text(),str(p))
sources=[]
for folder,expected in [
 ('odd_one_ten_corridor_r1','212c42d60ee54a55b8aab427176f6fdd232a2fb4'),
 ('odd_terminal_departures','d4cd2a777b4e461f57e845e65550bdca3d7d368b'),
 ('base_one_stop_frontier','8237758a7666accce5770ba2868871bb210f195f'),
 ('u7_eleven_base_one_frontier','c31a4636c3f5d2c936df54e4484a91dd52477542'),
 ('paired_prefix_exit','88baefb04a7df65b19bb73b0446ac1610184cc3f'),
 ('base_one_paired_frontier','0e491691dac6c6ddb4cfc124c65c9ffc7a955e98'),
 ('u7_eleven_paired_frontier','614cf97f7c4dc6f8c987a86744e95fc26e06fc4b')]:
    d=R/'research_cache'/folder;b=(d/'SOURCE_PACKET.json').read_bytes();q=pin(b);assert q['git_blob']==expected
    j=json.loads(b);module=j['module'];short=module.split('.')[-1]
    prefix='research/Direct196Nongrowth/'+short+('/source-repair-r1' if folder.endswith('_r1') else '/source_candidate')
    for name,f in j['files'].items():
        assert all(f[k]==pin(f['content'])[k] for k in ['bytes','sha256','git_blob']),(folder,name)
        if '/' not in name:add(prefix+'/'+name,f['content'],str(d/'SOURCE_PACKET.json')+'#files/'+name)
    ref(prefix+'/SOURCE_PACKET.json',q,'Genuine complete packet; all context/history bodies remain embedded')
    source_name=short+'.lean.txt';assert source_name in j['files']
    add('lean/'+module.replace('.','/')+'.lean',j['files'][source_name]['content'],prefix+'/'+source_name)
    sources.append(dict(module=module,packet=q,packet_path=prefix+'/SOURCE_PACKET.json',source=pin(j['files'][source_name]['content']),audit=pin(j['files']['ImportedAudit.lean.txt']['content']),full_endpoints=j['full_endpoint_count'],native_acceptance='NO_NEW_ADMISSION_BY_THIS_CHECKPOINT'))
for folder in ['odd_one_ten_corridor_r1_review','odd_terminal_departures_review']:
    d=R/'research_cache'/folder
    for p in sorted(d.iterdir()):
        if p.is_file() and p.suffix in ['.py','.json','.txt'] and p.name!='INPUTS.json':local(P+'/source_reviews/'+folder+'/'+p.name,p)
    h=d/'reviewer_history'
    if h.is_dir():
        for p in sorted(h.rglob('*')):
            if p.is_file() and p.suffix in ['.py','.json','.txt']:local(P+'/source_reviews/'+folder+'/reviewer_history/'+p.relative_to(h).as_posix(),p)
for n in ['run_bound_audit_continuation.py','prepare_audit_continuation.py','ACTUAL_PAIRED_EXIT_AUDIT_CONTINUATION_2.json','SEVEN_ELEVEN_FINITE_AUDIT_CONTINUATION_2.json']:
    local(P+'/audit_continuation/'+n,R/'recovery'/n)
for p in sorted((R/'recovery/audit_continuation_v0').iterdir()):local(P+'/audit_continuation/history/v0/'+p.name,p)
for n in ['REVIEW.json','review.py','INPUTS.json.gz.b64','REPRODUCTION.json','V0_REVIEW.json','history/V0_REVIEW_PROGRAM.py','SUGGESTED_GUARDS.json']:
    local(P+'/audit_continuation/review/'+n,R/'research_cache/audit_continuation_review'/n)
failures=[]
objects={x['label']:x for x in json.loads((D/'PARTIAL_OBJECTS.json').read_text())}
for label,folder in [('odd_one_ten_attempt1','odd_one_ten_corridor_native/attempt1'),('actual_paired_exit_attempt2','actual_mirrored_paired_exit_native/attempt2'),('seven_eleven_finite_attempt1','seven_eleven_finite_corridor_native/attempt1')]:
    d=R/'research_cache'/folder;j=json.loads((d/'RESULT.json').read_text());a=json.loads((d/'ACTIVATION.json').read_text());prefix=P+'/original_failures/'+label
    assert j['status']=='FAILED' and j['acceptance_credit']==0
    for n in ['RESULT.json','ACTIVATION.json','ImportedAudit.lean','ENDPOINTS.json']:local(prefix+'/'+n,d/n)
    for p in sorted((d/'evidence').iterdir()):
        if p.is_file():local(prefix+'/evidence/'+p.name,p)
    source=d/'work'/(a['module'].replace('.','/')+'.lean');local(prefix+'/work/'+a['module'].replace('.','/')+'.lean',source)
    absent=[str(p.relative_to(d)) for p in [d/'evidence'/(s+'.'+ext) for s in ['compile','replay','audit'] for ext in ['json','log']] if not p.exists()]
    if label in objects:
        o=objects[label];q={k:o[k] for k in ['bytes','sha256','git_blob']}
        ref(prefix+'/work/'+a['module'].replace('.','/')+'.olean',q,'Original unadmitted compile/replay object; no new stage executed')
    else:absent.append('work/'+a['module'].replace('.','/')+'.olean')
    add(prefix+'/ABSENCES.json',json.dumps(dict(exact_observed_absences=absent,no_placeholder_objects=True),indent=2)+'\n','Observed original local directory')
    failures.append(dict(label=label,module=a['module'],original_result=pin((d/'RESULT.json').read_bytes()),original_activation=pin((d/'ACTIVATION.json').read_bytes()),source_commit=j['source_commit'],native_processes=j['native_processes'],old_native=j['old_native'],stages=[{k:s[k] for k in ['stage','status','exit_code','seconds','log_sha256']} for s in j['stages']],object=objects.get(label),new_acceptance=0))
recovery=dict(schema='p196-support-recovery56-v1',previous_recovery='ac348d4cab948f9534a8a8e401f55dc97006639a',base_commit=parent,base_tree=base,accepted=235,acceptance_state_unchanged=True,root_admission='49fa3ee60eee3f7d39bada4b9741e936ec85ab71',source_packets=sources,odd_one_ten_r1_peer='1ee551edbad74973c784548594387bd317d6cd4f',odd_terminal_peer='1b6e9b32ce963bf6a8dd8cecc92e62fb80ce2a3b',audit_continuation_review='e9814512db04197dcf413ee4906e09be12493abc',audit_continuation_status='DATA_PASS357_REJECTIONS12_FINDINGS12_ROOT_OWNS_EXECUTION',original_failures=failures,native_execution_by_support=0,provider_original_acquisition=0,old_accepted_binary_reads=0,authorization='Root authorized one normal-CAS source/recovery checkpoint on the paused research branch from exact f22f8847. No main or workflow change; commit skips CI.',next_scope='Strict U5/Q9 return under SAME selected; preserve U6 selected/Q10 terminal.')
rb=json.dumps(recovery,ensure_ascii=False,indent=2)+'\n';(D/'RECOVERY56.json').write_text(rb);(R/'research_cache/RECOVERY56.json').write_text(rb);add(CP+'/support/RECOVERY56.json',rb,'Recovery only; accepted count unchanged')
manifest=dict(schema='p196-authorized-source-recovery-checkpoint-v1',parent=parent,base_tree=base,branch=branch,accepted_before=235,accepted_after=235,acceptance_credit=0,source_packets=sources,original_failures=failures,audit_control_review=pin((R/'research_cache/audit_continuation_review/REVIEW.json').read_bytes()),reviewer_guard_authorship_disclosed=True,all_previous_state_and_acceptance_bytes_unchanged=True,old_accepted_binary_read_count=0,new_unadmitted_object_preservation_count=2,root_retains_native_authority=True,no_workflow_change=True,no_main_change=True,root_report_replays_reported=['e9814512db04197dcf413ee4906e09be12493abc','1ee551edbad74973c784548594387bd317d6cd4f','1b6e9b32ce963bf6a8dd8cecc92e62fb80ce2a3b'],entries=[{k:v[k] for k in ['path','mode','type','pin','origin']} for v in rows.values()])
mb=json.dumps(manifest,ensure_ascii=False,indent=2)+'\n';(D/'CHECKPOINT_MANIFEST.json').write_text(mb);add(P+'/CHECKPOINT_MANIFEST.json',mb,'Complete bounded publication manifest')
local(P+'/build_checkpoint.py',Path(__file__))
out=dict(schema='p196-source-recovery-tree-input-v1',parent=parent,base_tree=base,branch=branch,tree_elements=[{k:v[k] for k in ['path','mode','type']+(['sha'] if 'sha' in v else ['content'])} for v in rows.values()],inventory=[{k:v[k] for k in ['path','mode','type','pin','origin']} for v in rows.values()])
text=json.dumps(out,ensure_ascii=False,indent=2)+'\n';(D/'TREE_INPUT.json').write_text(text)
meta=dict(tree_input=pin(text),characters=len(text),entry_count=len(rows),inline_count=sum('content' in v for v in rows.values()),existing_blob_references=sum('sha' in v for v in rows.values()),source_packet_count=len(sources),manifest=pin(mb),recovery=pin(rb));(D/'BUILD_META.json').write_text(json.dumps(meta,indent=2)+'\n');print(json.dumps(meta))
