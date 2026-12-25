#!/usr/bin/env python3
"""Apply inspected release metadata; no preparation, proof process, or network."""
import hashlib,json
from pathlib import Path
B=Path(__file__).resolve().parent
CP=B.parent
def pin(b):
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def exact(p,h):
    b=p.read_bytes();assert pin(b)['sha256']==h,(str(p),pin(b));return b
p=B/'packet/control.json'
raw=exact(p,'beb244e2c345dde0c425665df0ea552236613ea25e3de3d600bb74d421e3affe')
c=json.loads(raw)
assert c['root_review']['approved'] is False
assert (B/'pre_release/control.json').read_bytes()==raw
review_raw=exact(B/'controller_review.json','555c653ed3bc1ae5a62a7be99d280bf28ae20d598d8ef1d1e9b285fa3378d626')
review=json.loads(review_raw)
assert review['status']=='PASS_INDEPENDENT_SOURCE_AND_CONTROLLER_REVIEW_NO_NATIVE'
assert review['concrete_defects']==[]
prep_raw=exact(B/'preflight/evidence/preparation.json','92a043bbc4ca2a79bab825d7ba801b7d68c0d8ad0fc8840536e842e66fbc106f')
prep=json.loads(prep_raw)
assert prep['snapshot_file_count']==825 and prep['native_processes']==0
assert prep['new_module_count']==2 and prep['new_endpoint_count']==3
source_reviews={
 'TwoIncoming1110Prefix.v2.frontier-review.json':'413f34815e7c8ad8482cec9e49a2686569effa1bf83bc0733bcdbf3ef8a67f07',
 'Actual196TwoIncomingPrefix.runtime-review.json':'f7140fbf1dd821daca21a134693d2c8198ab607d1656c66d6fef1ac8b73fbba1'}
review_pins={n:pin(exact(CP/'draft'/n,h)) for n,h in source_reviews.items()}
assert c['audit']['sha256']=='82f88b3f86ed105e3d9eb0882851b5ac35b4e4037369fe746d93348fedaa48a7'
assert [x['sha256'] for x in c['targets']]==[
 'f274ba1b34aeb22169348b13baeb67be1e1f5ae4e0e5484aea58cbda60b28d19',
 '93760f63dab822549fa42d5ed0c83ed0506478a47d810c49a6f7f9f17bd7b2a2']
c['root_review']={
 'approved':True,
 'status':'Root reviewed both complete sources and source/API reviews, the complete three-endpoint audit, unchanged helper/runtime policies, full controller and publisher delta, complete workflow, independent controller review, and the single successful preparation. Approval covers exactly two strict compiles, two official same-object replays, and one full three-type audit. All mathematical results remain native pending.',
 'pre_release_control_sha256':pin(raw)['sha256'],
 'independent_controller_review_sha256':pin(review_raw)['sha256'],
 'independent_source_reviews':review_pins,
 'preparation_sha256':pin(prep_raw)['sha256'],
 'preparation_native_processes':0,'planned_native_processes':5,'old_native_processes':0,
 'prior_same_route_run':51689181277,'prior_same_route_job':159783129746,
 'prior_same_route_status':'COMPLETED_FAILURE_ORIGINAL_ARTIFACT_PRESERVED_NO_ACCEPTANCE',
 'frozen_scope':'TwoIncoming1110Prefix and Actual196TwoIncomingPrefix only; no oddcount, scalar, physical-support, or oddblock witness source is added.'}
new=(json.dumps(c,sort_keys=True,indent=2)+'\n').encode()
wf=B/'workflow.yml';old_wf=exact(wf,'59849cf4367a74128feefc7207de5dfdf22bd36838bc9d06198fb235f4ebc76f')
assert old_wf==(B/'pre_release/workflow.yml').read_bytes()
assert old_wf.count(pin(raw)['sha256'].encode())==1
new_wf=old_wf.replace(pin(raw)['sha256'].encode(),pin(new)['sha256'].encode())
assert {k:v for k,v in json.loads(raw).items() if k!='root_review'}=={k:v for k,v in c.items() if k!='root_review'}
p.write_bytes(new);wf.write_bytes(new_wf)
result={
 'status':'ROOT_APPROVED_TWO_SOURCE_THREE_ENDPOINT_FIVE_PROCESS_EXECUTION_NATIVE_PENDING',
 'pre_release_control':pin(raw),'approved_control':pin(new),
 'pre_release_workflow':pin(old_wf),'approved_workflow':pin(new_wf),
 'source_reviews':review_pins,'controller_review':pin(review_raw),'actual_preparation':pin(prep_raw),
 'mutated_fields':['control.root_review','workflow.P196_EXPECTED_CONTROL'],
 'unchanged':['original86 sources/objects/traces/keys','two complete Lean sources','three complete intended types','compiler/checker/runtime identities and resource bounds','controller/publisher/helpers','same isolated branch/workflow/concurrency'],
 'execution_plan':{'fresh_compiles':2,'fresh_official_replays':2,'full_three_type_audits':1,'old_native':0},
 'current_mathematical_status':'All three endpoints native pending; root approval is operational only.',
 'root_native_processes':0,'preparation_repeated':False,'ref_mutations':0}
(B/'root_final_review.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
print(json.dumps(result,indent=2))
