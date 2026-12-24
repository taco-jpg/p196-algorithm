#!/usr/bin/env python3
"""Reserved RIGHT9 construction domain. Uncompiled filters never justify an exclusion."""
from pathlib import Path
import hashlib,json,os,resource,subprocess,time
HERE=Path(__file__).resolve().parent
OUT=Path(os.environ['RUNNER_TEMP'])/'f86-right9'
assert os.environ['GITHUB_REF_NAME']=='research/f86-spatial684-right9-20261224'
assert os.environ.get('GITHUB_RUN_ATTEMPT','1')=='1','Reconcile retained intervals before any rerun.'
OUT.mkdir(exist_ok=False)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def write(p,x):
    p=Path(p);data=(json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
    with p.open('xb') as f:f.write(data);f.flush();os.fsync(f.fileno())
checkpoint_sequence=0
(OUT/'checkpoints').mkdir()
def save_state(state):
    global checkpoint_sequence
    snapshot=OUT/'checkpoints'/('%06d.json'%checkpoint_sequence)
    write(snapshot,state);checkpoint_sequence+=1
    p=OUT/'CHECKPOINT.json';tmp=p.with_suffix('.partial')
    write(tmp,state);assert sha(tmp)==sha(snapshot);os.replace(tmp,p)
    fd=os.open(str(OUT),os.O_RDONLY)
    try:os.fsync(fd)
    finally:os.close(fd)
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(60,65))
    cpus=sorted(os.sched_getaffinity(0));os.sched_setaffinity(0,{cpus[0]})
def run(label,cmd,timeout=70):
    p=OUT/label;p.mkdir(parents=True,exist_ok=False)
    begin=time.monotonic();code=None;error=None
    with (p/'stdout.log').open('xb') as stdout,(p/'stderr.log').open('xb') as stderr:
        try:code=subprocess.run(cmd,stdout=stdout,stderr=stderr,timeout=timeout,preexec_fn=limits).returncode
        except BaseException as e:error=type(e).__name__+': '+str(e)
    receipt={'command':cmd,'exit_code':code,'error':error,'elapsed_seconds':time.monotonic()-begin,
             'stdout_sha256':sha(p/'stdout.log'),'stderr_sha256':sha(p/'stderr.log')}
    write(p/'exit_receipt.json',receipt)
    assert code==0 and error is None,'Actual failure retained; no query is automatically repeated.'
    return p
pins=json.loads((HERE/'inputs.json').read_bytes())
for row in pins['files']:
    p=HERE/row['path'];assert p.stat().st_size==row['bytes'] and sha(p)==row['sha256']
assert pins['claim']==8034211808 and pins['period']==684 and pins['roots_per_cut']==[207992316,415984632,534837384]
assert pins['total_roots']==1158814332 and pins['side']=='R' and pins['width']==9
review=json.loads((HERE/'SOURCE_REVIEW.json').read_bytes())
assert review['status']=='PASS_RIGHT9_SOURCE_REVIEW'
assert review['source_manifest_sha256']==sha(HERE/'inputs.json')
for row in pins['files']:
    assert review['approved_source_sha256'][row['path']]==row['sha256']
write(OUT/'input_binding.json',{'source_manifest_sha256':sha(HERE/'inputs.json'),
    'source_review_sha256':sha(HERE/'SOURCE_REVIEW.json'),'github_sha':os.environ['GITHUB_SHA'],
    'github_run_id':os.environ['GITHUB_RUN_ID'],'claim':8034211808,
    'status':'RESERVED_CONSTRUCTION_DOMAIN_ONLY_NO_EXCLUSION'})
data_out=OUT/'exact_frame_binding.json'
run('verify_exact_data',['node','--max-old-space-size=96',str(HERE/'validate_data.mjs'),str(HERE),str(data_out)])
assert json.loads(data_out.read_bytes())['status']=='PASS_EXACT_RETAINED_LEAN_AND_ORIGINAL_RIGHT_FRAME_PINS'
binary=OUT/'literal_enum'
build=run('compile',['g++','-O3','-std=c++17',str(HERE/'literal_enum.cpp'),'-o',str(binary)])
write(OUT/'compiled_binary.json',{'source_sha256':sha(HERE/'literal_enum.cpp'),'binary_sha256':sha(binary),'compile_receipt_sha256':sha(build/'exit_receipt.json')})
phases=list(range(228))+[683]
for cut in range(3):
    cases=[]
    for t in phases:
        patterns=[[a]*9 for a in [0,1,8,9,10,17,18]]+[[((5*i+t)%19) for i in range(9)]]
        for q in patterns:cases.append({'cut':cut,'phase':t,'root':q})
    checks=OUT/('checks_input_'+str(cut)+'.txt')
    with checks.open('x') as f:f.write(''.join(str(c['phase'])+' '+' '.join(map(str,c['root']))+'\n' for c in cases))
    job=OUT/('reference_checks_'+str(cut)+'.json');write(job,{'mode':'checks','cases':cases})
    ref=OUT/('reference_checks_'+str(cut)+'_output.json')
    native=run('check_native_'+str(cut),[str(binary),'checks',str(HERE/('R9_cut'+str(cut)+'.frames.txt')),'R','9',str(checks)])
    reference=run('check_reference_'+str(cut),['node','--max-old-space-size=96',str(HERE/'reference.mjs'),str(HERE/'frames.json'),str(HERE/'phase_words.json'),str(job),str(ref)])
    actual=json.loads((native/'stdout.log').read_bytes());expected=json.loads(ref.read_bytes())
    assert len(actual)==len(expected)==1832 and actual==expected
    write(OUT/('differential_'+str(cut)+'.json'),{'status':'PASS_ALL_NEW_WIDTH9_STEP_CASES','cut':cut,'cases':len(cases),'native_output_sha256':sha(native/'stdout.log'),'reference_output_sha256':sha(ref),'binary_sha256':sha(binary),'source_sha256':sha(HERE/'literal_enum.cpp'),'reference_source_sha256':sha(HERE/'reference.mjs')})
state={'status':'SEARCHING_CONSTRUCTION_DOMAIN_NO_LEAN_EXCLUSION','claim':8034211808,'period':684,'source_pins_sha256':sha(HERE/'inputs.json'),'binary_sha256':sha(binary),'runs':[],'domains':{str(c):{'next_index':0,'root_universe':pins['roots_per_cut'][c],'reject_at':[0]*684,'complete_684_trajectories':0,'nonreturn_684':0,'best_surviving_edges':-1,'best_root':None} for c in range(3)},'P196_resolved':False,'Lean_witness':False}
save_state(state)

for stage in ['first20','remainder']:
    if stage=='remainder':
        assert len(state['runs'])==3 and all(state['domains'][str(c)]['next_index']==20 for c in range(3))
        agreements=[]
        for row in state['runs']:
            p=OUT/row['directory']/'independent_trace_agreement.json'
            actual=json.loads(p.read_bytes())
            assert actual['status']=='PASS_EXACT_FULL_TRAJECTORIES' and actual['indices']==list(range(20))
            agreements.append({'cut':row['cut'],'path':str(p.relative_to(OUT)),'sha256':sha(p)})
        assert sorted(x['cut'] for x in agreements)==[0,1,2]
        write(OUT/'FIRST20_GATE.json',{'status':'PASS_ALL_THREE_FIRST20_COMPLETE_REFERENCE_TRACES',
            'roots':60,'agreements':agreements,'parent_checkpoint_sha256':sha(OUT/'CHECKPOINT.json')})
    for cut in range(3):
        d=state['domains'][str(cut)]
        limit=20 if stage=='first20' else d['root_universe']
        while d['next_index']<limit:
            start=d['next_index'];stop=min(start+(20 if stage=='first20' else 50000000),limit)
            seq=len(state['runs'])+1;label='runs/%06d_cut%d'%(seq,cut)
            mode='enumerate_trace' if stage=='first20' else 'enumerate'
            job={'cut':cut,'side':'R','width':9,'period':684,'start':start,'stop':stop,
                 'seconds':30,'index_encoding':pins['root_encoding'],
                 'parent_checkpoint_sha256':sha(OUT/'CHECKPOINT.json'),'source_pins_sha256':state['source_pins_sha256'],
                 'binary_sha256':sha(binary),'frames_sha256':sha(HERE/('R9_cut'+str(cut)+'.frames.txt'))}
            input_path=OUT/('query_%06d.json'%seq);write(input_path,job)
            p=run(label,[str(binary),mode,str(HERE/('R9_cut'+str(cut)+'.frames.txt')),'R','9',str(start),str(stop),'30'])
            result=json.loads((p/'stdout.log').read_bytes())
            assert result['start']==start and start<result['next_index']<=stop
            assert result['tested']==result['next_index']-start
            assert len(result['reject_at'])==684 and all(type(x)is int and x>=0 for x in result['reject_at'])
            assert sum(result['reject_at'])+result['nonreturn_684']+bool(result['candidate'])==result['tested']
            assert result['complete_684_trajectories']==result['nonreturn_684']+bool(result['candidate'])
            if stage=='first20' or result['candidate']:
                indices=list(range(start,result['next_index'])) if stage=='first20' else [result['candidate']['root_index']]
                trace_job=OUT/('trace_query_%06d.json'%seq);write(trace_job,{'mode':'traces','cut':cut,'indices':indices})
                trace_out=OUT/('trace_output_%06d.json'%seq)
                run('reference_traces/%06d'%seq,['node','--max-old-space-size=96',str(HERE/'reference.mjs'),str(HERE/'frames.json'),str(HERE/'phase_words.json'),str(trace_job),str(trace_out)])
                traces=json.loads(trace_out.read_bytes())
                if stage=='first20':
                    assert result['root_traces']==traces
                    reject=[0]*684
                    for t in traces:
                        if t['rejected_edge'] is not None:reject[t['rejected_edge']]+=1
                    assert reject==result['reject_at']
                if result['candidate']:
                    witness=next(t for t in traces if t['root_index']==result['candidate']['root_index'])
                    assert witness['returns_root'] and witness['rejected_edge'] is None and len(witness['rows'])==685
                    assert witness['rows'][:-1]==result['candidate']['rows'] and witness['rows'][0]==witness['rows'][-1]
                write(p/'independent_trace_agreement.json',{'status':'PASS_EXACT_FULL_TRAJECTORIES','indices':indices,'reference_output_sha256':sha(trace_out),'native_output_sha256':sha(p/'stdout.log')})
            result.update(cut=cut,period=684,root_encoding=job['index_encoding'],actual_683_to_0_required=True,cap_rows_identified_at_114_228_456=False,mathematical_exclusion_claimed=False,Lean_witness_claimed=False)
            write(p/'output.json',result)
            d['next_index']=result['next_index']
            d['reject_at']=[a+b for a,b in zip(d['reject_at'],result['reject_at'])]
            for key in ['complete_684_trajectories','nonreturn_684']:d[key]+=result[key]
            if result['best_surviving_edges']>d['best_surviving_edges']:
                d['best_surviving_edges']=result['best_surviving_edges'];d['best_root']=result['best_root']
            row={'directory':label,'cut':cut,'start':start,'next_index':d['next_index'],'tested':result['tested'],
                 'input':input_path.name,'input_sha256':sha(input_path),'output_sha256':sha(p/'output.json'),
                 'exit_receipt_sha256':sha(p/'exit_receipt.json'),'parent_checkpoint_sha256':job['parent_checkpoint_sha256']}
            state['runs'].append(row)
            if result['candidate']:
                state['status']='CANDIDATE_INDEPENDENTLY_MATCHED_LEAN_CHECK_PENDING';state['candidate_output']=label+'/output.json'
            save_state(state);print(json.dumps(row),flush=True)
            if result['candidate']:raise SystemExit(0)
for cut in range(3):
    d=state['domains'][str(cut)]
    assert d['next_index']==d['root_universe']
    assert sum(r['tested'] for r in state['runs'] if r['cut']==cut)==d['root_universe']
assert sum(r['tested'] for r in state['runs'])==1158814332
state['status']='RESERVED_RIGHT9_FILTERED_DOMAINS_COMPUTATIONALLY_EXHAUSTED_NO_LEAN_EXCLUSION'
save_state(state)
write(OUT/'COMPLETED.json',{'status':state['status'],'checkpoint_sha256':sha(OUT/'CHECKPOINT.json'),
    'distinct_roots':sum(x['tested'] for x in state['runs']),'runs':len(state['runs']),
    'domains':state['domains'],'P196_resolved':False,'Lean_witness':False,'mathematical_exclusion_claimed':False})
print(json.dumps({'status':state['status'],'distinct_roots':sum(x['tested'] for x in state['runs'])}),flush=True)
