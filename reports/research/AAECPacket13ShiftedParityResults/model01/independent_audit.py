#!/usr/bin/env python3
"""Independent read-only original-ID audit; imports no producer/provider code."""
import collections
import gzip
import hashlib
import json
import pathlib
import re
import resource
import sys
import time

ROOT = pathlib.Path('/tmp/p196_aaec_packet13_preparation')
MODEL = ROOT / 'model01'
OUTPUT = pathlib.Path('/workspace/scratch/aaec22e94ece/repo_audit_native_review/packet13_actual_audit.json')
OVERLAY = pathlib.Path('/workspace/scratch/aaec22e94ece/native-accepted-overlay')
MODEL_SHA = '0cf3d51ed1d01e3044b868de47e3ca11cfb9afa1d8267f29661c4f8c74394cec'
FREEZE_SHA = 'd3def8392ab665279a494ec89d35781537d0ef43960a1268bea27312038aae61'
INPUT_FREEZE_SHA = 'f3da998cbcbb224a13914ef5f0b2d69d919eb24d110ee49fd4d3072e40e9eeda'
MAP_SHA = '7e52bcbfdebdd16becbac05fa1022532efea90b96b882dbd698c5e495ce5f74e'
PARENT_SHA = 'e7bf8a5f5ec587dcd1b42d8d25e2e32f776a4bfff68f0ab4f0b8c115c6db9eed'
ENCODING_SHA = 'ad2934fc25d0dbb3d83dc734d482fdaf390165cb4ee243abde52d0b4718bc98b'
MAXVAR = 218112
# Positive cube assignments transcribed from the accepted Lean foldCube.
# Clauses below are obtained by excluding the combined guards and WRONG output.
GUARDS = (
    ((0,1),(4,1)), ((0,1),(1,1),(3,1)), ((0,1),(2,1),(3,1)),
    ((0,0),(3,0),(4,0)), ((0,0),(1,0),(2,0),(4,0)),
    ((0,0),(4,1)), ((0,0),(1,1),(3,1)), ((0,0),(2,1),(3,1)),
    ((0,1),(3,0),(4,0)),
)
MOVING = {7,15,22,30,37,45,53,60,68,75}

def digest(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        while b:=f.read(1024*1024): h.update(b)
    return h.hexdigest()

def read_json(p):
    with p.open('r') as f: return json.load(f)

def normalized(raw):
    s=set(raw)
    if 1 in s or any(-v in s for v in s): return None
    s.discard(-1)
    return tuple(sorted(s))

def clause_bytes(c): return (' '.join(map(str,c))+' 0\n').encode()

def native_clause(line):
    a=list(map(int,line.split()))
    assert a and a[-1]==0 and all(1<abs(v)<=MAXVAR for v in a[:-1])
    return tuple(a[:-1])

def main():
    started=time.monotonic()
    resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
    resource.setrlimit(resource.RLIMIT_CPU,(120,120))
    resource.setrlimit(resource.RLIMIT_FSIZE,(32*1024**2,32*1024**2))
    import os
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    assert not OUTPUT.exists()
    pins={}
    def check(p,wanted,size=None):
        p=pathlib.Path(p)
        assert p.is_file() and p.resolve()==p
        got=digest(p)
        assert got==wanted,(str(p),got,wanted)
        if size is not None: assert p.stat().st_size==size
        pins[str(p)]=got
    check(MODEL/'model.cnf.gz',MODEL_SHA,5057776)
    check(MODEL/'freeze_model.json',FREEZE_SHA)
    check(ROOT/'input01/FREEZE_INPUTS.json',INPUT_FREEZE_SHA)
    freeze=read_json(MODEL/'freeze_model.json')
    frozen_inputs=read_json(ROOT/'input01/FREEZE_INPUTS.json')
    assert len(frozen_inputs['files'])==58
    for name,v in frozen_inputs['files'].items(): check(ROOT/'input01'/name,v['sha256'],v['bytes'])
    for name,v in freeze['artifacts'].items(): check(MODEL/name,v['sha256'],v['bytes'])
    check(MODEL/'variables.json',MAP_SHA)
    check(MODEL/'parent12_model.cnf.gz',PARENT_SHA)
    source_review=read_json(MODEL/'source_review.json')
    assert source_review['status']=='PASS' and source_review['scope']=='packet13_exact_source_input_configuration'
    for k,v in freeze['source_pins'].items(): assert source_review[k]==v,(k,v)
    assert digest(MODEL/'source_review.json')==freeze['independent_source_input_review_sha256']
    parent_audit=read_json(MODEL/'parent12_actual_audit.json')
    assert parent_audit['status']=='PASS'
    assert parent_audit['pins']['/tmp/p196_aaec_packet12_preparation/model01/model.cnf.gz']==PARENT_SHA
    assert freeze['fresh_variables']==0 and freeze['residual_or_journal_transport'] is False
    assert freeze['closing_auxiliary_row228_used'] is False
    rows=read_json(MODEL/'variables.json')['rows']
    assert len(rows)==229
    for row in rows:
        assert len(row)==17
        for cell in row:
            assert len(cell)==5 and all(type(v) is int and 1<=abs(v)<=MAXVAR for v in cell)
    clock=read_json(MODEL/'clock_binding.json')
    for d in clock['selected_clock_dependencies']:
        stem=OVERLAY/pathlib.Path(*d['module'].split('.'))
        check(stem.with_suffix('.lean'),d['source_sha256'])
        check(stem.with_suffix('.olean'),d['object_sha256'])
    data=(OVERLAY/'P196/UniformCapPrefixGraph/Data.lean').read_text()
    assert 'def high (t : Fin 228) : Bool := decide (t.val%2=0)' in data
    assert 'def moving (t : Fin 228) : Bool := [7,15,22,30,37,45,53,60,68,75].contains (t.val%76)' in data
    phases=list(range(0,228,2))
    assert clock['eligible_phases']==phases and freeze['phases']==phases
    for t,row in enumerate(clock['all_original_phases']):
        assert row=={'high':t%2==0,'moving':t%76 in MOVING,'phase':t,
                     'target_column_offset':0 if t%76 in MOVING else 1,'target_phase':(t+1)%228}
    assert len(clock['all_original_phases'])==228
    assert sum(t%76 in MOVING for t in phases)==12
    assert clock['last_eligible_source_target']==[226,227]
    check(MODEL/'proof_evidence'/f'{ENCODING_SHA}.lean',ENCODING_SHA)
    for x in range(19):
        matches=[k for k,g in enumerate(GUARDS) if all((x>>b)&1==v for b,v in g)]
        assert bool(matches)==(x!=9)
        for k in matches: assert (x+x//10)%2==(0 if k<5 else 1)
    for a in range(19):
        for q in range(19):
            assert ((q+a//10)%10+(a+q//10)%10)%2==((a+a//10)%2+(q+q//10)%2)%2
    binding=read_json(MODEL/'proof_bindings.json')['shifted_pair_parity']
    assert binding['source_sha256']==ENCODING_SHA
    assert binding['object_sha256']==freeze['source_pins']['shifted_pair_parity_object_sha256']
    assert binding['gate_report_sha256']==freeze['source_pins']['shifted_pair_parity_gate_report_sha256']
    assert binding['gate_manifest_sha256']==freeze['source_pins']['shifted_pair_parity_gate_manifest_sha256']
    assert binding['execution_origin']=='native_exact_source_bytes'
    proof_rows=[]
    for name,stage in binding['acceptance_chain'].items():
        p=stage['pins']
        for key,extension in [('source','lean'),('object','olean'),('gate_report','json'),
                              ('gate_manifest','json'),('runner','py'),('compile_log','log'),('replay_log','log')]:
            check(MODEL/'proof_evidence'/f'{p[key]}.{extension}',p[key])
        report=read_json(MODEL/'proof_evidence'/f"{p['gate_report']}.json")
        assert report['passed'] is True and report['source_sha256']==p['source']
        assert report['object_sha256']==p['object'] and report['dependencies_unchanged'] is True
        assert report['source_unchanged'] is True and report['object_unchanged_during_replay'] is True
        assert len(report['dependencies'])==stage['dependencies']
        assert len(report['steps'])==2
        assert [s['name'] for s in report['steps']]==['compile','kernel_replay']
        assert all(s['exit']==0 and s['native_returncode']==0 for s in report['steps'])
        assert report['axioms']==stage['axioms']
        assert all(set(a)<= {'propext','Classical.choice','Quot.sound'} for a in report['axioms'].values())
        proof_rows.append({'stage':name,'module':stage['module'],'source_sha256':p['source'],
                           'object_sha256':p['object'],'receipt_sha256':p['gate_report'],
                           'dependencies':len(report['dependencies']),'native_exits':[0,0]})
    assert len(proof_rows)==4
    candidates=[];index={};providers=[];taut=internal=raw_count=raw_literals=0
    by_phase=collections.Counter();by_cube=collections.Counter()
    with gzip.open(MODEL/'raw_providers.jsonl.gz','rt',encoding='utf-8') as records:
        for t in phases:
            moving=t%76 in MOVING
            for j in range(16):
                target=j if moving else j+1
                for k,left in enumerate(GUARDS):
                    for l,right in enumerate(GUARDS):
                        classes=[int(k>=5),int(l>=5)]
                        positions=[[t,j,b,1-2*v] for b,v in left]+[[t,j+1,b,1-2*v] for b,v in right]
                        positions.append([t+1,target,0,-1 if classes[0]==classes[1] else 1])
                        raw=[sgn*rows[p][c][b] for p,c,b,sgn in positions]
                        canonical=normalized(raw)
                        actual=json.loads(next(records))
                        expected={'family':'shifted_pair_parity','phase':t,'target_phase':t+1,'j':j,'k':k,'l':l,
                                  'classes':classes,'required_high':True,'moving':moving,'target_column':target,
                                  'width_hypothesis':j+2,'positions':positions,'raw_literals':raw,
                                  'normalized_clause':None if canonical is None else list(canonical),'provider_index':raw_count}
                        assert actual==expected,('provider',raw_count)
                        by_phase[t]+=1;by_cube[(k,l)]+=1;raw_literals+=len(raw)
                        if canonical is None: taut+=1
                        elif canonical in index:
                            internal+=1;providers[index[canonical]].append(raw_count)
                        else:
                            index[canonical]=len(candidates);candidates.append(canonical);providers.append([raw_count])
                        raw_count+=1
        assert records.read()==''
    assert raw_count==147744 and all(v==16*81 for v in by_phase.values())
    assert len(by_cube)==81 and all(v==114*16 for v in by_cube.values())
    parent_hits=collections.defaultdict(list);body_hash=hashlib.sha256();body_bytes=0;parent_count=0
    with gzip.open(MODEL/'parent12_model.cnf.gz','rb') as parent,gzip.open(MODEL/'model.cnf.gz','rb') as final:
        parent_header=parent.readline();final_header=final.readline()
        assert parent_header==b'p cnf 218112 941855\n'
        assert final_header==b'p cnf 218112 1088528\n'
        for line in parent:
            assert final.readline()==line,('parent body byte mismatch',parent_count)
            c=native_clause(line);canon=tuple(sorted(set(c)))
            if canon in index: parent_hits[index[canon]].append(parent_count+1)
            parent_count+=1;body_bytes+=len(line);body_hash.update(line)
        assert parent_count==941855
        appended=0;added_literals=0
        with (MODEL/'added_clauses.cnf').open('rb') as added:
            for i,c in enumerate(candidates):
                if i in parent_hits: continue
                b=clause_bytes(c)
                assert added.readline()==b and final.readline()==b,('append order',i)
                native_clause(b)
                appended+=1;added_literals+=len(c)
            assert added.read()==b'' and final.read()==b''
    assert body_bytes==freeze['parent_body_bytes']
    assert body_hash.hexdigest()==freeze['parent_body_sha256']
    provenance=read_json(MODEL/'candidate_provenance.json')
    assert len(provenance)==len(candidates)
    for i,p in enumerate(provenance):
        assert p=={'appended':i not in parent_hits,'clause':list(candidates[i]),
                  'parent_lines':parent_hits.get(i,[]),'provider_indices':providers[i]},('provenance',i)
    observed={'raw_instances':raw_count,'raw_literals':raw_literals,'tautologies':taut,
              'unique_candidates':len(candidates),'internal_duplicates':internal,
              'existing_parent_duplicates':len(parent_hits),'parent_clauses':parent_count,
              'added_clauses':appended,'added_literals':added_literals,'clauses':parent_count+appended,
              'variables':MAXVAR,'parent_body_bytes':body_bytes}
    for k,v in observed.items():
        if k!='raw_literals': assert freeze[k]==v,(k,v,freeze.get(k))
    assert (taut,internal,len(parent_hits),appended,added_literals)==(1071,0,0,146673,993539)
    for p,h in pins.items(): assert digest(pathlib.Path(p))==h,('changed during audit',p)
    result={'schema':'p196.packet13.independent_actual_model_review.v1','status':'PASS','reviewer':'/root/repo_audit',
            'audit_source_sha256':digest(pathlib.Path(__file__).resolve()),'model_sha256':MODEL_SHA,'freeze_sha256':FREEZE_SHA,
            'independent_method':'Independent positive Lean cube assignments are complemented with a wrong-output bit; every signed original-ID provider record, normalized clause, provenance record, retained parent byte and final DIMACS clause is checked. No producer/provider/helper functions imported.',
            'observed':observed,'parent_body_sha256':body_hash.hexdigest(),'all_58_input_hashes_before_after_checked':True,
            'all_artifact_hashes_before_after_checked':True,'all_gzip_eof_and_trailers_read':True,
            'all_original_parent_body_bytes_preserved':True,'all_19_fold_cube_interpretations_checked':True,
            'all_228_clock_values_checked':True,'eligible_high_phases':114,'moving_high_phases':12,
            'stationary_high_phases':102,'last_eligible_source_target':[226,227],
            'parent_retains_actual_227_to_0':True,'auxiliary_row228_used':False,'original_map_unchanged':True,
            'native_abs1_literals':0,'new_variables':0,'proof_chain':proof_rows,
            'plain_DIMACS_bytes':len(final_header)+body_bytes+(MODEL/'added_clauses.cnf').stat().st_size,
            'formal_DIMACS_compiler_theorem_claimed':False,'producer_executions':0,'native_solver_calls':0,
            'Lean_builds':0,'P196_resolved':False,'pins':pins,'elapsed_seconds':time.monotonic()-started,
            'max_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    with OUTPUT.open('x') as f: json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
    print(json.dumps({'status':'PASS','report':str(OUTPUT),'sha256':digest(OUTPUT),'observed':observed,
                      'seconds':result['elapsed_seconds'],'max_rss_kib':result['max_rss_kib']},sort_keys=True))

if __name__=='__main__': main()
