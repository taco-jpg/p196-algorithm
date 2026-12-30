from pathlib import Path
import json

ROOT=Path('/workspace/scratch/494839441414')
helper=ROOT/'runtime_pending/checkpoint244/seal_root_fifth_return_once.py'
env={}; exec(compile(helper.read_text().split('\nresult=root_packet(',1)[0],str(helper),'exec'),env)
env['OUT']=ROOT/'runtime_pending/checkpoint265/local_custody'
Packet=env['Packet']; pin=env['pin']; encoded=env['encoded']
base=ROOT/'runtime_pending/actual_continuation/phase5_eight_six_fifth'
attempt=base/'local_phase5_eight_six_fifth_attempt01'
cfg=json.loads((base/'CONFIG.json').read_bytes())
assert [x['pin']['git_blob'] for x in cfg['sources']]==['1f12b0514b00d71c14ff32e0f847ba5ca9c0d1e2','761cc8643112ea4e64685ed1a30f713fc2284086']
batch=json.loads((attempt/'BATCH_CONSUMED.json').read_bytes())
intent=json.loads((attempt/'source_0/CONSUMED.json').read_bytes())
assert batch['status']=='CONSUMED_BEFORE_FIRST_COMPILER_INVOCATION'
assert batch['config']==pin((base/'CONFIG.json').read_bytes())
assert intent['status']=='CONSUMED_BEFORE_COMPILER_INVOCATION' and intent['source']==cfg['sources'][0]['pin']
assert intent['batch']==pin((attempt/'BATCH_CONSUMED.json').read_bytes())
assert pin((attempt/'source_0/SOURCE.lean.txt').read_bytes())==intent['source']
assert not (attempt/'RESULT.json').exists() and not (attempt/'source_0/RESULT.json').exists()
assert not (attempt/'source_1').exists()
assert cfg['sources'][1]['depends_on_subjects']==[cfg['sources'][0]['module']]
for s in cfg['sources']:
    obj=attempt/'objects'/Path(*s['module'].split('.')).with_suffix('.olean')
    assert not obj.exists()
assert (attempt/'source_0/STDOUT.txt').read_bytes()==b'' and (attempt/'source_0/STDERR.txt').read_bytes()==b''
runner=base/'run_local_phase5_eight_six_fifth_once.py'
text=runner.read_text()
assert 'if any(m not in passed for m in source["depends_on_subjects"])' in text
assert 'consumed=dump(evidence/"CONSUMED.json",intent,True)' in text
assert text.index('consumed=dump(evidence/"CONSUMED.json",intent,True)')<text.index('subprocess.Popen(')
p=Packet('interrupted_phase5_eight_six_fifth')
for n in ['CONFIG.json','PROJECTION.json','IMPORTS.json','AGENTS_CURRENT.md',runner.name]: p.copy(n,base/n)
for n in ['BATCH_CONSUMED.json']: p.copy('original/'+n,attempt/n)
for n in ['CONSUMED.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']: p.copy('original/source_0/'+n,attempt/'source_0'/n)
observation=p.copy('RECOVERY_OBSERVATION.json',ROOT/'runtime_pending/checkpoint265/INTERRUPTION_RECOVERY_OBSERVATION.json')
p.copy('SEALER.py',Path(__file__)); p.copy('CUSTODY_HELPER.py',helper)
state={
    'schema':'p196-interrupted-original-preservation-v1',
    'source_0':{'source':cfg['sources'][0]['pin'],'status':'CONSUMED_OUTCOME_UNAVAILABLE','consumed':pin((attempt/'source_0/CONSUMED.json').read_bytes()),'result_available':False,'stdout':pin(b''),'stderr':pin(b''),'object_available':False,'accepted':False,'replay_authorized':False},
    'source_1':{'source':cfg['sources'][1]['pin'],'status':'NO_CONSUMED_MARKER_OR_OUTPUT_OBSERVED','consumed_marker_available':False,'result_available':False,'object_available':False,'dependency_gate':'Source 1 is entered only after source 0 passes and writes its consumed marker before launch.','accepted':False,'old_batch_reentry_authorized':False},
    'recovery_observation':observation,
    'qualification':'Preserves the exact available records. No process exit, failure cause, declaration location, or compiler result is reconstructed. The old session could not be collected after recovery.',
    'custody_compiler_invocations':0,'source_replays':0,'accepted_source_replays':0,'original_endpoint_requests':0,
}
sp=p.add('INTERRUPTION_STATE.json',encoded(state))
result=p.finish({'scope':cfg['scope'],'interruption_state':sp,'source_0_status':'CONSUMED_OUTCOME_UNAVAILABLE','source_1_status':'NO_CONSUMED_MARKER_OR_OUTPUT_OBSERVED','accepted_objects':0,'source_replays':0,'accepted_source_replays':0})
print(json.dumps(result))
