"""Read actual hosted evidence for the fixed two-module tenth-growth continuation.
This script starts no Lean/compiler/checker process and never upgrades failed stages.
"""
import argparse,hashlib,json,re
from pathlib import Path

def sha(b): return hashlib.sha256(b).hexdigest()
def need(test,message):
    if not test: raise ValueError(message)
def axioms(text):
    rx=re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
    need(not rx.sub('',text).strip(),'unrecognized imported audit stdout')
    out={}
    for m in rx.finditer(text):
        need(m[1] not in out,'duplicate imported audit theorem')
        out[m[1]]=[x.strip() for x in (m[2] or '').split(',') if x.strip()]
    return out

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--evidence',required=True)
    ap.add_argument('--zip',required=True)
    ap.add_argument('--zip-sha256',required=True)
    ap.add_argument('--head',required=True)
    ap.add_argument('--run',required=True)
    ap.add_argument('--output',required=True)
    a=ap.parse_args()
    root=Path(a.evidence)
    raw=(root/'receipt.json').read_bytes()
    p_raw=(root/'pins.json').read_bytes()
    p=json.loads(p_raw);r=json.loads(raw)
    zip_raw=Path(a.zip).read_bytes()
    need(sha(zip_raw)==a.zip_sha256,'exact original artifact ZIP')
    need(r['workflow_commit']==a.head and str(r['workflow_run'])==a.run and str(r['workflow_attempt'])=='1','actual source/run/attempt')
    need(sha(p_raw)=='e0ad61036b8e51ec6134873c4b033601aa03e7ae43acf9871165a3e972d353f6'==r['pins_sha256'],'frozen released pins')
    need(sha((root/'frozen_packet/runner.py').read_bytes())=='00e057c23e77c6a0bd6abe49bd6d3d413406882c948e1c65abb5198e9a95d47c'==r['runner_sha256'],'reviewed executed runner')
    need(p['scope']['new_modules']==2 and p['scope']['new_public_endpoints']==2,'fixed remaining two/two scope')
    for name,h in p['prepared_files'].items():
        need(sha((root/'frozen_packet'/name).read_bytes())==h,'exact prepared input '+name)
    runtime=r['runtime_reuse']
    need(runtime['checker_sha256']==p['runtime']['checker_sha256'] and runtime['compiler_sha256']==p['runtime']['compiler_sha256'] and runtime['checker_source_commit']==p['runtime']['checker_source_commit'],'exact recorded compiler/checker identity')
    steps={s['label']:s for s in r['steps']}
    need(len(steps)==len(r['steps']),'unique native-stage labels')
    states={s['module']:s for s in r['modules']}
    need(len(states)==len(r['modules']),'unique module states')
    checked=[];pending=[];native=[]
    for i,row in enumerate(p['modules']):
        module=row['module'];state=states.get(module)
        if not state or state['status']!='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED':
            pending.append({'module':module,'state':state})
            continue
        source=(root/'frozen_packet'/row['source_file']).read_bytes()
        obj=(root/'candidate_objects'/Path(*module.split('.'))).with_suffix('.olean').read_bytes()
        h=sha(obj)
        need(len(source)==row['source_bytes'] and sha(source)==row['source_sha256']==state['source_sha256'],'same frozen mathematical source')
        need(state['same_object'] is True and all(state[k]==h for k in ['object_sha256_before_replay','object_sha256_after_replay','object_sha256_after_audit']),'same actual object throughout gates')
        audit=(root/'frozen_packet'/row['audit_file']).read_text()
        need(audit=='import '+module+'\n'+''.join('#print axioms '+n+'\n' for n in row['audited_endpoints']),'exact separate imported audit')
        for phase in ['compile','replay','imported_audit']:
            label=str(i).zfill(2)+'_'+module+'_'+phase
            stage=steps[label];log=(root/'logs'/(label+'.log')).read_bytes()
            need(stage['status']=='PASSED' and stage['exit']==0 and not stage['wall_timeout'],'actual passed native stage')
            need(stage['limits']==p['resource_limits'] and sha(log)==stage['log_sha256'],'actual native limits/log digest')
            command=stage['command']
            if phase=='replay':
                need(len(command)==2 and Path(command[0]).name=='lean4checker' and command[1]==module,'sole explicit official replay target')
            elif phase=='compile':
                need(Path(command[0]).name=='lean' and '-o' in command and command[-1].endswith(module.replace('.','/')+'.lean'),'actual mathematical compilation command')
            else:
                need(Path(command[0]).name=='lean' and '-o' not in command,'separate imported audit command')
                found=axioms(log.decode())
                need(found==state['axioms'] and set(found)==set(row['audited_endpoints']),'genuine exact imported audit stdout')
                need(all(set(xs)<=set(row['allowed_axioms']) for xs in found.values()),'only allowed standard axioms')
            native.append({'module':module,'phase':phase,'stage':stage,'log_path':'logs/'+label+'.log'})
        checked.append({'module':module,'source_sha256':sha(source),'object_sha256':h,'object_bytes':len(obj),'axioms':state['axioms']})
    prior=r.get('accepted_research_objects',[])
    if prior:
        expected={x['module']:(x['source_sha256'],x['object_sha256']) for x in p['accepted_research_modules']}
        need(len(prior)==49 and {x['module']:(x['source_sha256'],x['object_sha256']) for x in prior}==expected,'exact49 previously accepted research identities')
        need(all(x['current_native_stages']==0 for x in prior) and r['accepted_research_native_stages_repeated']==0,'accepted native stages not repeated')
    complete=len(checked)==2
    if complete:
        need(r['status']=='ACTUAL196_DELTA_ONE_TENTH_NONGROWTH_CONTINUATION_PASSED' and r['all_requested_module_gates_passed'] is True,'genuine successful aggregate')
        need(r['native_processes_started']==6 and len(native)==6 and len(steps)==6,'exact six remaining native processes')
        need(r['proof_module_compilations']==r['mathematical_module_replays']==r['imported_audit_compilations']==2,'exact three stage types per module')
        need(r['four_column_growth_obstruction_verified'] is True and r['tenth_nongrowth_consumer_verified'] is True,'exact verified scope')
        need(r['p196_proved_or_disproved'] is False,'no full-conjecture claim')
    else:
        need(r['status'] in ['FAILED','HELD_NO_NATIVE'],'preserve unfinished aggregate')
    out={'status':'FULL_SCOPE_NATIVE_EVIDENCE_REVIEW_PASSED' if complete else 'PARTIAL_NATIVE_SUBRESULTS_ONLY',
         'run_id':a.run,'source_commit':a.head,'original_aggregate_status':r['status'],'zip_sha256':a.zip_sha256,
         'zip_bytes':len(zip_raw),'receipt_sha256':sha(raw),'pins_sha256':sha(p_raw),'new_native_processes_started_by_review':0,
         'passed_modules':checked,'unaccepted_modules':pending,'actual_native_steps':native,'scope':p['scope'],
         'p196_proved_or_disproved':False}
    path=Path(a.output);need(not path.exists(),'never overwrite an evidence review')
    path.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'status':out['status'],'passed_modules':len(checked),'unaccepted_modules':len(pending),
                      'review_sha256':sha(path.read_bytes()),'review_bytes':path.stat().st_size}))
if __name__=='__main__':main()
