#!/usr/bin/env python3
"""Read-only binding of the original remaining-OuterThree CI artifact; no native commands."""
from pathlib import Path
import argparse,hashlib,io,json,re,zipfile
def sha(b):return hashlib.sha256(b).hexdigest()
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--artifact',type=Path,required=True);ap.add_argument('--config',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);a=ap.parse_args()
    cfg=json.loads(a.config.read_bytes());raw=a.artifact.read_bytes()
    assert len(raw)==cfg['artifact_bytes'] and sha(raw)==cfg['artifact_sha256']
    a.output.mkdir(parents=True,exist_ok=True)
    z=zipfile.ZipFile(io.BytesIO(raw));assert z.testzip() is None
    def get(suffix):
        hits=[n for n in z.namelist() if n==suffix or n.endswith('/'+suffix)]
        assert len(hits)==1,(suffix,hits)
        return z.read(hits[0])
    packet='research/checkpoints/serotine17-three-outer-gate-20261224'
    root='r17-three-outer-run'
    cb=get(packet+'/control.json');assert sha(cb)==cfg['control_sha256']
    c=json.loads(cb);assert get(root+'/control.json')==cb
    for n,pin in c['files'].items():
        b=get(packet+'/'+n);assert len(b)==pin['bytes'] and sha(b)==pin['sha256'],n
    before=json.loads(get(root+'/before.json'));after=json.loads(get(root+'/after.json'))
    assert before['dependencies']==after['dependencies'] and len(before['dependencies'])==6
    assert after['status']=='EXACT_SIX_ACCEPTED_IMPORTS_UNCHANGED' and after['native_processes']==3
    for m,pin in c['dependencies'].items():
        s=get(root+'/work/'+m.replace('.','/')+'.lean');o=get(root+'/work/'+m.replace('.','/')+'.olean')
        row=before['dependencies'][m]
        assert sha(s)==pin['source_sha256']==row['source_sha256'] and sha(o)==pin['object_sha256']==row['object_sha256'],m
        if 'original_trace_sha256' in row:assert sha(get(root+'/work/'+m.replace('.','/')+'.trace'))==row['original_trace_sha256']
    hydration=json.loads(get(root+'/runtime-hydration.json'))
    assert hydration['status']=='EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH'
    assert hydration['records_verified']==5145 and hydration['native_processes_launched']==0
    assert hydration['source_workflow_catalogue_failure_preserved'] is True
    result=json.loads(get(root+'/result.json'))
    assert result['status']=='ONE_MODULE_FOUR_ENDPOINTS_PASS' and result['source_commit']==cfg['source_commit'] and str(result['workflow_run'])==str(cfg['run_id'])
    assert result['native_processes']==3 and result['dependency_compilations']==result['dependency_replays']==0
    assert len(result['accepted_modules'])==1
    accepted=[];native_seconds=0
    axioms_re=re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",re.S)
    for i,row in enumerate(c['modules']):
        m=row['module'];stem=m.replace('.','/');base=root+'/modules/'+('%02d-'%i)+row['short']
        source=get(root+'/work/'+stem+'.lean');obj=get(root+'/work/'+stem+'.olean');audit=get(root+'/work/'+row['short']+'Audit.lean')
        assert sha(source)==row['source_sha256'] and sha(audit)==row['audit_sha256']
        item=json.loads(get(base+'/result.json'));assert item==result['accepted_modules'][i]
        assert item['module']==m and item['source_sha256']==sha(source) and item['object_sha256']==sha(obj) and item['object_bytes']==len(obj)
        assert item['source_commit']==cfg['source_commit'] and str(item['workflow_run'])==str(cfg['run_id'])
        assert item['endpoints']==row['endpoints'] and item['native_processes']==3 and item['dependency_compilations']==item['dependency_replays']==item['fabricated_traces']==0
        assert [x['stage'] for x in item['records']]==['compile','replay','audit']
        for rec in item['records']:
            name=rec['stage'];stage_raw=get(base+'/evidence/'+name+'.json');log=get(base+'/evidence/'+name+'.log')
            assert json.loads(stage_raw)==rec and rec['status']=='PASS' and rec['exit_code']==0
            assert rec['source_sha256']==sha(source) and rec['object_sha256']==sha(obj) and rec['audit_source_sha256']==sha(audit)
            assert sha(log)==rec['log_sha256'] and rec['limits']['memory_bytes']==8589934592 and rec['LEAN_NUM_THREADS']=='1'
            assert rec['limits']['combined_budget_seconds']==1200 and 0<rec['limits']['wall_seconds']<=1200
            assert rec['dependency_reuse_sha256']==sha(get(base+'/evidence/dependency-reuse.json'))
            if name!='compile':assert rec['input_object_sha256']==sha(obj)
            if name=='replay':assert rec['command']==['/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker','-v',m]
            else:
                assert rec['command'][0]=='/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean'
                assert all(flag in rec['command'] for flag in ['-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true','-j1'])
                assert '--root='+rec['cwd'] in rec['command']
            native_seconds+=rec['seconds']
            out=a.output/row['short']/'evidence';out.mkdir(parents=True,exist_ok=True)
            (out/(name+'.json')).write_bytes(stage_raw);(out/(name+'.log')).write_bytes(log)
        log=get(base+'/evidence/audit.log').decode();pairs=axioms_re.findall(log)
        actual={n:[t.strip() for t in ax.split(',') if t.strip()] for n,ax in pairs}
        assert len(pairs)==4 and set(actual)==set(row['endpoints']) and actual==item['axioms']
        assert not axioms_re.sub('',log).strip() and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in actual.values())
        d=a.output/row['short'];(d/(row['short']+'.lean.txt')).write_bytes(source);(d/'ImportedAudit.lean.txt').write_bytes(audit);(d/'result.json').write_bytes(get(base+'/result.json'))
        accepted.append({'module':m,'source_sha256':sha(source),'object_sha256':sha(obj),'object_bytes':len(obj),'audit_sha256':sha(audit),'endpoints':row['endpoints'],'axioms':actual,'actual_commands':[r['command'] for r in item['records']]})
    assert native_seconds<=result['combined_native_seconds']<=1201
    for n in ['before.json','after.json','result.json','runtime-hydration.json','preparation.json','control.json']:
        (a.output/n).write_bytes(get(root+'/'+n))
    receipt={'status':'READ_ONLY_ORIGINAL_ARTIFACT_BINDING_PASS','source_commit':cfg['source_commit'],'run_id':cfg['run_id'],'job_id':cfg['job_id'],'artifact_id':cfg['artifact_id'],'artifact_bytes':len(raw),'artifact_sha256':sha(raw),'archive_members':len(z.infolist()),'control_sha256':sha(cb),'modules':accepted,'old_imports_unchanged':6,'new_modules':1,'new_endpoints':4,'actual_native_stages':3,'native_stage_seconds':native_seconds,'dependency_compilations':0,'dependency_replays':0,'native_commands_in_binder':0,'whole196_resolved':False}
    (a.output/'artifact-binding.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':receipt['status'],'modules':1,'endpoints':4,'old_imports_unchanged':6,'native_commands_in_binder':0}))
if __name__=='__main__':main()
