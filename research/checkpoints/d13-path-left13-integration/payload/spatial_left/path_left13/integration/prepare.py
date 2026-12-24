#!/usr/bin/env python3
"""Prepare a new combined fixed point from the existing headed root. No DFS."""
import hashlib,importlib.util,json,os,shutil
from pathlib import Path
ROOT=Path(__file__).resolve().parent
SPATIAL=ROOT.parent.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
spec=importlib.util.spec_from_file_location('headed_readonly',SPATIAL/'headed_left13/head_control.py')
head=importlib.util.module_from_spec(spec);spec.loader.exec_module(head)
spec=importlib.util.spec_from_file_location('path_foundation',ROOT/'foundation_gate.py')
foundation=importlib.util.module_from_spec(spec);spec.loader.exec_module(foundation)
write=head.write
NODE=os.environ.get('CODEX_PRIMARY_RUNTIME_NODE') or shutil.which('node')


def main():
    assert not (ROOT/'model_manifest.json').exists() and not (ROOT/'ACTIVE.json').exists()
    hcfg,hproof=head.verify_evidence();fproof=foundation.verify()
    controls=read(ROOT/'controls/engineering_0001/receipt.json')
    assert controls['status']=='NATIVE_REFERENCE_COMBINED_GAC_AND_UNDO_CONTROLS_PASS'
    for p,h in controls['sources'].items():assert sha(p)==h
    assert sha(ROOT/'path_engine')==controls['binary_sha256']
    (ROOT/'templates').mkdir(parents=True,exist_ok=True)
    directory=ROOT/'controls/preparation'
    fresh,initial,trace=[ROOT/'templates'/x for x in ['fresh.json','initial.json','initial_trace.json']]
    model,_=head.execute([NODE,'--max-old-space-size=128','--expose-gc',str(ROOT/'path_phase.js'),
                          'model',str(fresh)],directory,'model')
    initialized,_=head.execute([NODE,'--max-old-space-size=128','--expose-gc',str(ROOT/'path_phase.js'),
                                'initialize',str(fresh),str(initial),str(trace)],directory,'initialize')
    c,h,m=read(initial),read(SPATIAL/'headed_left13/templates/initial.json'),read(SPATIAL/'headed_left13/model_manifest.json')
    assert c['stats']['decisions']==0 and c['stack']==[] and c['trail']==[] and c['seedPhase']==53
    for k,digest in m['model_fields_sha256'].items():assert head.digest(c[k])==digest
    assert len(c['dom'])==20547 and len(c['cons'])==14279 and len(c['rels'])==27
    assert all(x&~y==0 for x,y in zip(c['dom'],h['dom']))
    sources={p:sha(p)for p in [str(ROOT/x)for x in ['path_reference.js','path_filter.js','path_runtime.js',
              'path_restore.js','path_phase.js','path_methods.inc','path_engine.cpp','path_mapping.hpp',
              'prepare.py','foundation_gate.py','generate.py']]}
    out={'status':'PATH_INITIAL_FIXED_POINT_PASS' if c['initialOK'] else 'PATH_INITIAL_CONFLICT_COMPUTATIONAL_ONLY',
       'fresh':str(fresh),'fresh_sha256':sha(fresh),'initial':str(initial),'initial_sha256':sha(initial),
       'initial_trace':str(trace),'initial_trace_sha256':sha(trace),'initial_domains':c['dom'],
       'source_pins':sources,'model_fields_sha256':{k:head.digest(c[k])for k in list(m['model_fields_sha256'])+['pathLeft13']},
       'headed_prefix_fields_sha256':m['model_fields_sha256'],
       'headed_manifest_sha256':sha(SPATIAL/'headed_left13/model_manifest.json'),
       'initialOK':c['initialOK'],'initial_stats':c['stats'],'initializer_seedPhase':initialized['natural_seed'],
       'selected_seedPhase':53,'initial_report':initialized,'model_report':model,
       'values_removed_beyond_headed_initial':sum(y.bit_count()-x.bit_count() for x,y in zip(c['dom'],h['dom'])),
       'variables_reduced_beyond_headed_initial':sum(x!=y for x,y in zip(c['dom'],h['dom'])),
       'source_bound_phase_receipts':{str(directory/(x+'.process.json')):sha(directory/(x+'.process.json'))for x in ['model','initialize']},
       'foundation':fproof,'headed_proof':hproof,'core_controls_sha256':sha(ROOT/'controls/engineering_0001/receipt.json'),
       'search_attempts_added':0,'production_modified':False,'cap_certificate_or_exclusion_claimed':False}
    write(ROOT/'model_manifest.json',out)
    print(json.dumps({k:out[k]for k in ['status','initial_stats','values_removed_beyond_headed_initial',
       'variables_reduced_beyond_headed_initial','initializer_seedPhase','search_attempts_added']}))


if __name__=='__main__':main()
