from pathlib import Path
from decimal import Decimal
import base64, gzip, hashlib, json, shutil

root=Path(__file__).resolve().parent
packet=root/'checked_packet'
packet.mkdir(exist_ok=True)
def pin(path):
    b=Path(path).read_bytes()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
report=json.loads((root/'LEAN_VERIFICATION.json').read_text())
assert report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
assert report['native_processes_started']==3 and report['accepted_parent_stages_rerun']==0
assert len(report['stages'])==3
assert [x['stage'] for x in report['stages']]==['compile','official_replay','literal_audit']
obj=root/'objects/UpperTenLowerNineSuccessor.olean'
binding=pin(obj)
for stage in report['stages']:
    assert stage['returncode']==0 and stage['timed_out'] is False and stage['object']==binding
    assert pin(root/stage['log'])==stage['log_binding']
    assert pin(root/stage['resource_file'])==stage['resource_binding']
    assert stage['input_postcheck']=={'input_objects':59,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}
    assert all(set(x['axioms'])<={'propext','Quot.sound','Classical.choice'} for x in stage['query_reports'])
assert Decimal(report['current_charge_seconds'])==sum((Decimal(x['seconds']) for x in report['stages']),Decimal(0))
assert Decimal(report['full_history_cost_lower_bound_seconds'])==Decimal('81.70775184299588')+Decimal(report['current_full_wrapper_seconds'])
assert Decimal(report['comparable_native_history_seconds'])==Decimal('74.92109131599588')+sum((Decimal(x['native_interval_seconds']) for x in report['stages']),Decimal(0))
assert report['comparable_native_measurement_complete'] is True
assert report['historical_first_wrapper_overhead']=='UNKNOWN'
assert binding['sha256']=='65e1709e78d08c9113fdc57933db4c705e2b9c1852648a63b699db4a82a64758'
selected=['BUILD_CHECKED_PACKET.py','PREPARE_CANONICAL_RETRY.py','verify_three_stages.py','INPUT_BINDINGS.json',
          'PRIOR_ATTEMPT_HISTORY.json','RUNNER_EXACT_DELTA.json','ROOT_PREPARATION_REVIEW.json',
          'PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ACTIVATION_CONSUMED.json',
          'ROOT_CLOSED_EXEC_RECEIPTS.json','LEAN_VERIFICATION.json',
          'source/UpperTenLowerNineSuccessor.lean','source/UpperTenLowerNineSuccessorAudit.lean']
for s in report['stages']:selected.extend([s['log'],s['resource_file']])
for name in selected:
    target=packet/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(root/name,target)
raw=obj.read_bytes();compressed=gzip.compress(raw,compresslevel=9,mtime=0);encoded=base64.b64encode(compressed)
assert gzip.decompress(base64.b64decode(encoded))==raw
carrier=packet/'object_segments';carrier.mkdir(exist_ok=True)
parts=[]
for start in range(0,len(encoded),96000):
    f=carrier/('part%03d.b64'%(start//96000));f.write_bytes(encoded[start:start+96000]);parts.append({'path':str(f.relative_to(packet)),**pin(f)})
encoding={'schema':1,'module':'UpperTenLowerNineSuccessor','encoding':'concatenated-base64-of-gzip-mtime0','raw_object':binding,'parts':parts,'exact_roundtrip':True,'canonical_source_object':True,'diagnostic_object_reused':False,'object_recompiled_by_publisher':False}
(packet/'OBJECT_ENCODING.json').write_text(json.dumps(encoding,indent=2)+'\n')
review={'schema':1,'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','closed_session':92032,'source_commit':report['source_commit'],
        'source_readback':report['source_readback'],'prelaunch_commit':report['prelaunch_publication']['commit'],
        'source_files':report['sources'],'object':binding,'stage_seconds':[x['seconds'] for x in report['stages']],
        'current_stage_charge_seconds':report['current_charge_seconds'],'current_full_wrapper_seconds':report['current_full_wrapper_seconds'],
        'comparable_native_history_seconds':report['comparable_native_history_seconds'],
        'full_history_cost_lower_bound_seconds':report['full_history_cost_lower_bound_seconds'],'historical_wrapper_overhead':'UNKNOWN',
        'original_timeout_cause':'UNESTABLISHED','prior_timeout_and_diagnostic_preserved':True,
        'entire_current_source_and_full51_literal_type_checked':True,'generic_theorem_standard_axioms':['propext','Quot.sound'],
        'actual_wrapper_standard_axioms':['propext','Quot.sound','Classical.choice'],'parent_stages_rerun':0,'canonical_pool_admission':False,
        'mathematical_scope':'Same lower-nine successor classification; complete existing actual51 parent retained; existing assumptions exclude next zero and provide strict interior room. Conditional component, no P196 closure.',
        'P196':'UNDECIDED'}
(packet/'CHECKED_COMPONENT.json').write_text(json.dumps(review,indent=2)+'\n')
manifest={str(f.relative_to(packet)):pin(f) for f in sorted(packet.rglob('*')) if f.is_file()}
(root/'CHECKED_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
(root/'ROOT_CLOSED_RESULT_REVIEW.json').write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({'status':review['status'],'files':len(manifest),'carrier_parts':len(parts),'object':binding,'stage_seconds':review['stage_seconds'],'current_full_wrapper_seconds':review['current_full_wrapper_seconds'],'full_history_lower_bound':review['full_history_cost_lower_bound_seconds'],'comparable_native_history_seconds':review['comparable_native_history_seconds']}))
