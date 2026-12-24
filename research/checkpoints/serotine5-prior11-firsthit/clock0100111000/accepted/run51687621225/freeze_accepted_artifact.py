#!/usr/bin/env python3
"""Freeze original accepted artifact evidence and the copy-only dependency carrier."""
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
INTAKE=ROOT/'intake'
READER=ROOT.parent.parent/'native-gate/intake'
MODULE='P196.Actual196NongrowthAdjacency.Clock0100111000Control'

def read(path):return json.loads(path.read_bytes())
def pin(path):
    raw=path.read_bytes()
    return {'local_path':str(path),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
        'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

receipt=read(INTAKE/'intake_receipt.json')
observed=read(INTAKE/'observed_members.json')
binding=read(ROOT/'binding.actual.json')
result=read(INTAKE/'original/proof/result.json')
transport=read(ROOT/'clock_dependency_transport_receipt.json')
assert receipt['native_acceptance'] is True and receipt['status']=='ORIGINAL_CLOCK0100111000_TWO_ENDPOINTS_ACCEPTED'
assert receipt['errors']==[] and set(receipt['accepted_targets'])=={MODULE} and len(observed)==41
assert result['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPED_AUDIT_PASS' and result['errors']==[]
assert result['native_proof_invocations']==3 and result['expected_endpoint_count']==2
assert result['old_dependency_builds']==result['old_dependency_replays']==0
assert all(r['status']=='PASS' and r['exit_code']==0 for r in result['records'])
assert binding['source_commit']==receipt['source_commit']=='ca25a674b6f053c892d6c1a11317586d4a981bdf'
assert pin(READER/'intake_original_artifact.py')['sha256']==receipt['reader_sha256']=='a265f08b3c696a352d487ffab4eca04fbf06d02a12f9973063b3f2ebc4d39a78'
assert pin(READER/'independent_reader_delta_review.json')['sha256']=='9aad830a457a6b3f635bb3fddcde3d2ec0ffa48cac472bf06b99f180ccce1d13'
target=receipt['accepted_targets'][MODULE]
assert target['object_sha256']=='0a906f70b3bf2c74363165bc7925fd4ebedd0a932e90f58aa43a3f62f2e05104'
assert target['object_bytes']==251744
files={
    'original-artifact.zip':pin(ROOT/'clock-original-51687621225.zip'),
    'original_job.log':pin(ROOT/'original_job.log'),
    'metadata/binding.actual.json':pin(ROOT/'binding.actual.json'),
    'metadata/run_metadata.json':pin(ROOT/'run_metadata.json'),
    'metadata/jobs_metadata.json':pin(ROOT/'jobs_metadata.json'),
    'metadata/artifacts_metadata.json':pin(ROOT/'artifacts_metadata.json'),
    'intake/intake_receipt.json':pin(INTAKE/'intake_receipt.json'),
    'intake/observed_members.json':pin(INTAKE/'observed_members.json'),
    'intake/accepted_targets.json':pin(INTAKE/'accepted_targets.json'),
    'intake/materialization_receipt.json':pin(ROOT/'materialization_receipt.json'),
    'intake/intake_execution.json':pin(ROOT/'intake_execution.json'),
    'intake/intake_original_artifact.py':pin(READER/'intake_original_artifact.py'),
    'intake/independent_reader_delta_review.json':pin(READER/'independent_reader_delta_review.json'),
    'intake/source_freeze.json':pin(READER/'source_freeze.json'),
    'intake/reader_delta.patch':pin(READER/'reader_delta.patch'),
    'intake/binding.pending.json':pin(READER/'binding.pending.json'),
    'intake/prepare_intake_reader.py':pin(ROOT.parent.parent/'prepare_intake_reader.py'),
    'intake/materialize_and_intake.py':pin(ROOT/'materialize_and_intake.py'),
    'intake/materializer_parse_adjustment.json':pin(ROOT/'materializer_parse_adjustment.json'),
    'intake/actual_intake_preparation.json':pin(ROOT/'actual_intake_preparation.json'),
    'dependency/clock0100111000-accepted-dependency.tar.gz':pin(ROOT/'clock0100111000-accepted-dependency.tar.gz'),
    'dependency/clock_dependency_transport_manifest.json':pin(ROOT/'clock_dependency_transport_manifest.json'),
    'dependency/clock_dependency_transport_receipt.json':pin(ROOT/'clock_dependency_transport_receipt.json'),
    'dependency/make_dependency_transport.py':pin(ROOT/'make_dependency_transport.py'),
    'dependency/carrier_schema_adjustment.json':pin(ROOT/'carrier_schema_adjustment.json'),
    'freeze_accepted_artifact.py':pin(Path(__file__))}
for name,expected in observed.items():
    actual=pin(INTAKE/'original'/name)
    assert {k:actual[k] for k in ['bytes','sha256']}==expected
    files['original/'+name]=actual
assert files['original-artifact.zip']['git_blob']=='6e554c073c82221de9170c8bfd79417a39bf9e95'
assert files['dependency/clock0100111000-accepted-dependency.tar.gz']['sha256']==transport['sha256']=='732f7d9663e212ddbb3bab4a065b6f184e3a1cfa698c936b82cee3cf9e393369'
assert not any('private_download' in row['local_path'] for row in files.values())
manifest={'schema':'p196-original-accepted-artifact-preservation-v1',
    'status':'ORIGINAL_CLOCK0100111000_TWO_ENDPOINTS_ACCEPTED_AND_PRESERVED',
    'source_commit':receipt['source_commit'],'workflow_run':51687621225,'workflow_attempt':1,
    'workflow_job':159777948626,'artifact_id':17809692609,'artifact_digest':binding['artifact']['digest'],
    'original_artifact_members':len(observed),'files':files,
    'native_acceptance':True,'accepted_targets':receipt['accepted_targets'],
    'passive_imports':receipt['passive_imports'],'original_primary_receipt':files['original/proof/result.json'],
    'actual_native_stage_count':3,'actual_accepted_endpoint_count':2,
    'actual_axioms':result['axioms'],'old_dependency_builds':0,'old_dependency_replays':0,
    'dependency_carrier':files['dependency/clock0100111000-accepted-dependency.tar.gz'],
    'new_module_trace':None,'new_module_lake_accepted_key':None,'synthetic_trace_or_key_created':False,
    'root_owned_connector_downloads':1,'local_materializations':1,'actual_intake_calls':1,
    'copy_only_carriers_created':1,'native_calls_in_this_lane':0,'private_uri_excluded':True,
    'git_publication_by_this_lane':False,'mathematical_scope':'The frozen ordinary clock control and its row-one coefficient obstruction only; P196 remains undecided.',
    'publication_note':'All Git blob identities here are computed from preserved bytes. Root owns publication. Reuse the existing exact Foundation/report/control blobs where available.'}
path=ROOT/'publication_manifest.json'
with path.open('x') as stream:stream.write(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':manifest['status'],'files':len(files),'manifest':pin(path),
    'original_zip':files['original-artifact.zip'],'primary_receipt':files['original/proof/result.json'],
    'accepted_object':files['original/'+target['object_member']],
    'dependency_carrier':manifest['dependency_carrier']},sort_keys=True))
