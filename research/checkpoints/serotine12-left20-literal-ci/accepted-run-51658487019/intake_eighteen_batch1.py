#!/usr/bin/env python3
"""Intake an existing hosted artifact; no compilation, replay, or remote mutation."""
from pathlib import Path,PurePosixPath
import hashlib,json,re,sys,zipfile

ROOT=Path('/workspace/scratch/a43c7950c7f3')
OUT=ROOT/'lean-work/evidence/ci-run-51658487019'
STAGE=ROOT/'eighteen-batch1-stage'
SOURCE='0b2a6804ae2c8bd0a36319e38d5cb6f87a56266f'
RUN=51658487019
ALLOWED={'propext','Classical.choice','Quot.sound'}
sha=lambda b:hashlib.sha256(b).hexdigest()
def save(path,value):path.write_text(json.dumps(value,indent=2)+'\n')

def main():
    archive=Path(sys.argv[1]);metadata=json.loads((OUT/'artifact_metadata.json').read_text())
    data=archive.read_bytes();assert sha(data)==metadata['sha256'];assert len(data)==metadata['bytes']
    spec=json.loads((STAGE/'research/checkpoints/serotine12-left20-literal-ci/inputs.json').read_text())
    assert len(spec['target_modules'])==77 and spec['registered_endpoint_count']==77
    extracted=OUT/'extracted';extracted.mkdir(parents=True,exist_ok=True);members={};mapping=[]
    with zipfile.ZipFile(archive) as z:
        for item in z.infolist():
            name=item.filename;relative=PurePosixPath(name)
            assert not relative.is_absolute() and '..' not in relative.parts and '\\' not in name
            assert name not in members
            if item.is_dir():continue
            content=z.read(item);members[name]=content
            stored=name+'.txt' if name.endswith('.lean') else name
            path=extracted/stored;path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(content)
            mapping.append({'archive_member':name,'stored_path':stored,'sha256':sha(content),'bytes':len(content)})
    save(OUT/'archive-map.json',mapping)
    parse=lambda n:json.loads(members[n]) if n in members else None
    wrapper=parse('wrapper_receipt.json');report=parse('verification.json');checks=parse('input_check.json');actual_spec=parse('inputs.json')
    errors=[]
    def require(condition,description):
        if not condition:errors.append(description)
    require(wrapper is not None,'missing wrapper receipt');require(report is not None,'missing canonical report')
    require(checks is not None,'missing actual input-check record');require(actual_spec==spec,'artifact inputs differ from frozen batch1 spec')
    source_records={}
    for module,entry in spec['source_closure'].items():
        name='source/'+entry['path'];body=members.get(name)
        require(body is not None and sha(body)==entry['sha256'],'source mismatch: '+module)
        source_records[module]={'expected_sha256':entry['sha256'],'actual_sha256':sha(body) if body is not None else None}
    if checks:
        require(checks.get('head')==SOURCE,'input-check source head differs')
        require(checks.get('modules')==spec['source_closure'],'input-check closure differs')
        require(checks.get('policy_sha256')==spec['unchanged_policy_sha256'],'actual input policy pins differ')
    objects={}
    if wrapper:
        require(set(wrapper.get('objects',{}))==set(spec['target_modules']),'wrapper target set differs')
        for module in spec['target_modules']:
            row=wrapper.get('objects',{}).get(module,{})
            member='objects/'+module.replace('.','/')+'.olean';body=members.get(member)
            matches=body is not None and len(body)>0 and sha(body)==row.get('object_sha256') and row.get('source_sha256')==spec['source_closure'][module]['sha256']
            objects[module]={'source_sha256':row.get('source_sha256'),'object_exists':body is not None,'object_sha256':sha(body) if body is not None else None,'bytes':len(body) if body is not None else 0,'binding_matches':matches}
            if wrapper.get('status')=='PASS':require(matches,'accepted object binding mismatch: '+module)
        if report:
            require(wrapper.get('official_report_sha256')==sha(members['verification.json']),'canonical report hash mismatch')
        if 'verification.log' in members:require(wrapper.get('log_sha256')==sha(members['verification.log']),'verification log hash mismatch')
        require(wrapper.get('official_verifier_sha256')==spec['unchanged_policy_sha256']['tools/verify.py'],'verifier identity differs')
    claimed_pass=wrapper is not None and report is not None and wrapper.get('status')=='PASS' and wrapper.get('exit_code')==0 and report.get('status')=='passed'
    phases={k:report.get('phases',{}).get(k,{}) for k in ['rules','build','kernel_replay','axioms']} if report else {}
    if claimed_pass:
        for key,value in spec['limits'].items():
            require(wrapper.get(key)==value,'resource limit differs: '+key)
        require(len(wrapper.get('cpu_affinity',[]))==1,'CPU affinity count differs')
        command=wrapper.get('command',[])
        require('--changed' in command and command[command.index('--changed')+1]==spec['base'],'actual command diff base differs')
        require(report.get('source_commit')==SOURCE,'report source commit differs')
        require(report.get('base')==spec['base'],'canonical diff base differs')
        require(all(x.get('status')=='passed' for x in phases.values()),'not every canonical phase passed')
        require(set(report.get('requested_build_modules',[]))==set(spec['target_modules']),'actual selected build modules differ')
        kernel=phases['kernel_replay'];require(kernel.get('module_count')==77,'replay count differs')
        require(kernel.get('incomplete_count')==0,'replay incomplete')
        require(set(kernel.get('accepted_module_keys',{}))==set(spec['target_modules']),'replay accepted-key inventory differs')
        registry=json.loads((STAGE/'lean/registry.d/NeutralNineEighteenLiteralBatch1.json').read_text())['NeutralNineEighteenLiteralBatch1']
        audit=report.get('endpoint_audits',{}).get('NeutralNineEighteenLiteralBatch1',{})
        require(set(audit.get('requested',[]))==set(registry['endpoints']),'audit endpoint request set differs')
        observed=audit.get('observed_axioms',{})
        require(set(observed)==set(registry['endpoints']),'audit observed endpoint set differs')
        require(all(set(xs)<=ALLOWED for xs in observed.values()),'unexpected axiom')
        require(phases['axioms'].get('endpoint_entries_checked')==77,'audit count differs')
        require(set(report.get('allowed_axioms',[]))==ALLOWED,'canonical allowed-axiom policy differs')
    job_log=(OUT/'job.log').read_text() if (OUT/'job.log').exists() else ''
    cache_keys=sorted(set(re.findall(r'Cache saved with key: (lake-[^\s]+-'+str(RUN)+r'-\d+)',job_log)))
    accepted=claimed_pass and not errors
    status='ACTUAL_77_TARGET_CANONICAL_GATE_ACCEPTED' if accepted else 'EVIDENCE_INCONSISTENT_NO_ACCEPTANCE' if claimed_pass else 'CANONICAL_GATE_FAILED_OR_NOT_COMPLETED'
    record={'status':status,'run_id':RUN,'source_commit':SOURCE,'artifact':metadata,'compiler_invocations_locally':0,'checker_invocations_locally':0,'canonical_gate_claimed_pass':claimed_pass,'accepted_after_binding_checks':accepted,'binding_errors':errors,'canonical_phases':{k:v.get('status') for k,v in phases.items()},'source_pins_checked':len(source_records),'expected_target_count':77,'object_bindings':objects,'canonical_command':wrapper.get('command') if wrapper else None,'canonical_report_sha256':sha(members['verification.json']) if report else None,'canonical_log_sha256':sha(members['verification.log']) if 'verification.log' in members else None,'wrapper_sha256':sha(members['wrapper_receipt.json']) if wrapper else None,'cache_saved_keys_observed':cache_keys,'cache_key_available_for_batch2':cache_keys[0] if accepted and len(cache_keys)==1 else None,'whole_workflow_conclusion_is_separate':True,'new_native_execution':False}
    save(OUT/'local_intake_receipt.json',record);save(OUT/'source_binding_review.json',source_records)
    print(json.dumps({k:v for k,v in record.items() if k not in ['object_bindings','artifact','canonical_command']}))
    raise SystemExit(0 if accepted else 1)

if __name__=='__main__':main()
