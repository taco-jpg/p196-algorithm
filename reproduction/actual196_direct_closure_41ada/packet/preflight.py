"""Validate the final recovered cursor, Lean theorem and source pins without SAT."""
from pathlib import Path
import argparse,datetime,hashlib,importlib.metadata,importlib.util,json,platform,sys

def sha(raw):return hashlib.sha256(raw).hexdigest()
def require(ok,message):
    if not ok:raise ValueError(message)

def main():
    p=argparse.ArgumentParser();p.add_argument('--root',required=True,type=Path);args=p.parse_args()
    package=Path(__file__).resolve().parent;raw=(package/'manifest.json').read_bytes();m=json.loads(raw)
    root=args.root.resolve()
    require(str(root)==m['required_workspace_root']=='/workspace/scratch/41adaf5a294f','Workspace differs')
    require(m['status']=='REVIEWED_READY_ONE_NEW_ATTEMPT' and m['states']==21,'Unreviewed constructor')
    for name,digest in m['bootstrap_sha256'].items():
        require(sha((package/name).read_bytes())==digest,'Bootstrap source changed: '+name)
    require(__debug__ and sys.version_info[:2]==(3,12) and platform.machine()=='x86_64','Wrong interpreter')
    for row in m['files']:
        b=(root/row['path']).read_bytes();require(len(b)==row['bytes'] and sha(b)==row['sha256'],'Overlay source differs')
    sys.path.insert(0,str(root/'dfa196_search/runtime'));sys.path.insert(0,str(root/'dfa196_search'))
    require(importlib.metadata.version('python-sat')=='1.8.dev24','SAT package version differs')
    path=root/'dfa196_search/run_actual196_direct_closure.py'
    require(sha(path.read_bytes())==m['driver_sha256'],'Driver source differs')
    spec=importlib.util.spec_from_file_location('p196_final_direct_driver',path)
    d=importlib.util.module_from_spec(spec);spec.loader.exec_module(d)
    sources=d.source_manifest();recovery=d.prefix_exclusion.check_binding()
    gate=d.prefix_exclusion.check_four_case_gate();proof=d.prefix_exclusion.check_core_gate(root)
    binding=d.prefix_exclusion.BINDING
    sample=(root/binding['samples']['path']).read_bytes()
    cert=(root/'defect_research/actual196_twenty_prefix_certificate.json').read_bytes()
    report=(root/d.prefix_exclusion.REPORT_PATH).read_bytes()
    cfg={'states':21,'dataset_sha256':binding['samples']['sha256'],
         'probe_cache_sha256':binding['cache']['sha256'],
         'direct_closure_binding_sha256':sha(d.prefix_exclusion.BINDING_PATH.read_bytes()),
         'prefix_certificate_sha256':d.CERTIFICATE_SHA,'prefix_labels':d.four_case_adapter.LABELS}
    rows,pos,neg,prefixes,labels=d.prefix_exclusion.validate_inputs(sample,cert,report,cfg)
    require(len(rows)==213 and len(labels)==20,'Inherited constraints differ')
    review=(root/m['harness_review']['path']).read_bytes()
    require(sha(review)==m['harness_review']['sha256'],'Final harness review differs')
    review_data=json.loads(review)
    require(review_data['status']==m['harness_review']['status']=='PASS_BOUND_HARNESS_INPUTS_AND_GATE',
            'Final bound harness review is incomplete')
    reviewed=review_data['bound_file_sha256']
    required=['dfa196_search/run_actual196_direct_closure.py','dfa196_search/direct_closure_records.py',
              'dfa196_search/direct_query_stream.py','dfa196_search/prefix_exclusion_direct.py',
              'dfa196_search/direct_closure_adapter.py','dfa196_search/four_case_adapter.py',
              'dfa196_search/direct_closure_binding.json',binding['samples']['path'],
              binding['cache']['path'],binding['recovery_receipt']['path'],
              binding['four_case_gate']['report_path']]
    required.extend(binding['four_case_gate']['source_paths'].values())
    for relative in required:
        require(relative in reviewed and sha((root/relative).read_bytes())==reviewed[relative],
                'Final review does not bind current bytes: '+relative)
    require(not any(name.startswith(('pysat','pysolvers','z3')) for name in sys.modules),'Preflight imported a solver')
    receipt={'status':'PASS_BOUND_FULL_CLOSURE_PREFLIGHT','created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
             'manifest_sha256':sha(raw),'driver_sha256':m['driver_sha256'],'sources':sources,
             'input_sha256':binding['samples']['sha256'],'cache_sha256':binding['cache']['sha256'],
             'recovery_receipt_sha256':binding['recovery_receipt']['sha256'],
             'retained_completed_refinements':6805,'four_case_gate':gate,'prefix_gate':proof,
             'harness_review_sha256':sha(review),'native_queries':0,'solver_started':False,
             'lean_replayed_here':False,'p196_status':'UNRESOLVED'}
    with (root/'direct_actions_preflight.json').open('x') as f:json.dump(receipt,f,indent=2);f.write('\n')
    print(json.dumps({k:receipt[k] for k in ('status','driver_sha256','input_sha256','cache_sha256','retained_completed_refinements','native_queries')}))

if __name__=='__main__':main()
