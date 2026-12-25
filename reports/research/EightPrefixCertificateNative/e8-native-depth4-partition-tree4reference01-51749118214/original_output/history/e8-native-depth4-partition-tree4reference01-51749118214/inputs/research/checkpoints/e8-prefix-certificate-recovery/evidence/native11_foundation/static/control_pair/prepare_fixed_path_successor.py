#!/usr/bin/env python3
"""Record the fixed checkpoint-source path correction without invoking controls."""
from pathlib import Path
import ast,copy,difflib,hashlib,json

N=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
OLD=N/'tooling/native11_depth4_literal_control_v1'
OUT=Path(__file__).resolve().parent

def sha(b): return hashlib.sha256(b).hexdigest()
def read(p,h=None):
    b=p.read_bytes()
    if h is not None: assert sha(b)==h,(str(p),sha(b))
    return b
def enc(x): return (json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
files=[]
def put(name,b):
    p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb') as f:f.write(b)
    assert p.read_bytes()==b
    item={'path':name,'sha256':sha(b),'bytes':len(b)};files.append(item);return item
def funcs(b):
    lines=b.decode().splitlines(True)
    return {x.name:''.join(lines[x.lineno-1:x.end_lineno]).encode() for x in ast.parse(b).body if isinstance(x,ast.FunctionDef)}

if not __debug__: raise RuntimeError('Python optimization is not permitted')
old_packet_raw=read(OLD/'SOURCE_PACKET.json','a5921619d5ff27574a4888470a93aae1816c0308e4a80ac9abb3abcbe26870b2')
old_packet=json.loads(old_packet_raw)
for item in old_packet['files']:
    b=read(OLD/item['path'],item['sha256']);assert len(b)==item['bytes']
    put('history/closed_control_v1/'+item['path'],b)
put('history/closed_control_v1/SOURCE_PACKET.json',old_packet_raw)
review=N/'tooling/native11_depth4_literal_control_review_v1/source_review.frontier_audit.json'
put('history/closed_control_v1/source_review.frontier_audit.json',read(review,'8e256ed9810c38881cff3f7e5d9337be1c0a1cf860263f52ff3d5d4bf88ca6d8'))
before='assert item["path"] == "lean/" + name.replace(".", "/") + ".lean"'
after='assert item["path"] == "research/checkpoints/e8-prefix-certificate-recovery/sources/" + name.replace(".", "/") + ".lean"'
gate_old=read(OLD/'source/gate_native_depth4_partition_v1.py','d14a7d16c8e7320bac9e406769aea90e6cb04231f7c02c5cd599854b51815f4d')
intake_old=read(OLD/'source/intake_native_depth4_partition_v1.py','c536f265abb733e59d4a429d07ef4b6a6a57077010d5f9c67b81af3fa22fa46e')
assert gate_old.decode().count(before)==intake_old.decode().count(before)==1
gate=gate_old.decode().replace(before,after,1).encode()
old_gate_line='NATIVE_GATE_SHA = '+repr(sha(gate_old))
new_gate_line='NATIVE_GATE_SHA = '+repr(sha(gate))
assert intake_old.decode().count(old_gate_line)==1
intake=intake_old.decode().replace(before,after,1).replace(old_gate_line,new_gate_line,1).encode()
assert gate.decode().replace(after,before,1).encode()==gate_old
assert intake.decode().replace(new_gate_line,old_gate_line,1).replace(after,before,1).encode()==intake_old
assert {k for k,v in funcs(gate_old).items() if funcs(gate)[k]!=v}=={'partition_literal'}
assert {k for k,v in funcs(intake_old).items() if funcs(intake)[k]!=v}=={'partition_literal'}
assert funcs(gate)['partition_profile']==funcs(intake)['partition_profile']
assert funcs(gate)['partition_literal']==funcs(intake)['partition_literal']
gb=put('source/gate_native_depth4_partition_v2.py',gate)
ib=put('source/intake_native_depth4_partition_v2.py',intake)
put('fixed_path_gate.diff',''.join(difflib.unified_diff(gate_old.decode().splitlines(True),gate.decode().splitlines(True),fromfile='gate.d14a.py',tofile='gate.fixed_checkpoint_path.py')).encode())
put('fixed_path_intake.diff',''.join(difflib.unified_diff(intake_old.decode().splitlines(True),intake.decode().splitlines(True),fromfile='intake.c536.py',tofile='intake.fixed_checkpoint_path.py')).encode())
for item in old_packet['files']:
    if item['path'].startswith(('evidence/','references/')) or item['path']=='FIXED_LITERAL_PROFILE.json':
        put(item['path'],read(OLD/item['path'],item['sha256']))
pair=json.loads(read(OLD/'CONTROL_PAIRING.json'))
pair['status']='SOURCE_ONLY_FIXED_CHECKPOINT_PATH_SUCCESSOR_PENDING_INDEPENDENT_REVIEW'
pair['runner'].update(path='research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v2.py',sha256=gb['sha256'],bytes=gb['bytes'])
pair['result_intake'].update(path='research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py',sha256=ib['sha256'],bytes=ib['bytes'])
put('CONTROL_PAIRING.json',enc(pair))
contract=json.loads(read(OLD/'CONTRACT.json'))
contract['schema']='e8-depth4-literal-control-revision-contract-v2'
contract.update(runner_path=pair['runner']['path'],runner_sha256=gb['sha256'],result_intake_path=pair['result_intake']['path'],result_intake_sha256=ib['sha256'])
contract['profile_admission']=[s.replace('canonical lean path','canonical preserved checkpoint-source path') for s in contract['profile_admission']]
contract['fixed_path_successor']={'reason':'Actual bc928/a19 source records use the existing non-active checkpoint source tree. The initial lean/P196 requirement would introduce an unrelated active-registry migration.', 'old_path_prefix':'lean/','new_path_prefix':'research/checkpoints/e8-prefix-certificate-recovery/sources/','gate_delta':'One fixed path string.','intake_delta':'The same fixed path string plus the exact resulting gate hash.','other_source_logic_byte_identical':True,'original_closed_packet_sha256':sha(old_packet_raw),'original_independent_review_sha256':'8e256ed9810c38881cff3f7e5d9337be1c0a1cf860263f52ff3d5d4bf88ca6d8'}
put('CONTRACT.json',enc(contract))
replacements={'gate':[{'before':before,'after':after}],'intake':[{'before':before,'after':after},{'before':old_gate_line,'after':new_gate_line}]}
put('EXACT_FIXED_PATH_REPLACEMENTS.json',enc(replacements))
reconcile={'status':'AST_AND_EXACT_REPLACEMENT_REVIEW_ONLY_NOT_INVOKED','gate':{'before_sha256':sha(gate_old),'after':gb,'replacement_groups':1,'inverse_byte_identical':True},'intake':{'before_sha256':sha(intake_old),'after':ib,'replacement_groups':2,'inverse_byte_identical':True},'changed_function_in_each':['partition_literal'],'all_other_function_texts_unchanged':True,'shared_profile_and_validators_identical':True,'fixed_23_identities_unchanged':True,'originals_untouched':True,'candidate_imports':0,'candidate_invocations':0}
put('SOURCE_RECONCILIATION.json',enc(reconcile))
put('ACTUAL_BASE_SOURCE_PATH_BINDING.json',enc({'source_plan':{'path':str(N/'repo/research/ci/e8_prefix_certificate_recovery/native10_source_pins.json'),'sha256':'bc9288f6ef2522e5672ebb4e11ad4350bde30eb3befd80664254080687169f4d'},'original_records':{name:json.loads(read(N/'repo/research/ci/e8_prefix_certificate_recovery/native10_source_pins.json','bc9288f6ef2522e5672ebb4e11ad4350bde30eb3befd80664254080687169f4d'))['modules'][name] for name in ['P196.NeutralNineCap.RankDataRecovered.Depth4','P196.NeutralNineCap.RetainedTreeRecovered.Depth4','P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4']},'no_original_source_modified':True}))
files.append({'path':Path(__file__).name,'sha256':sha(read(Path(__file__))),'bytes':Path(__file__).stat().st_size})
packet={'schema':'e8-depth4-literal-control-source-packet-v2','status':'SOURCE_ONLY_PENDING_INDEPENDENT_FIXED_PATH_REVIEW','files':sorted(files,key=lambda x:x['path']),'control_pairing':pair,'new_accepted_modules':0}
pb=put('SOURCE_PACKET.json',enc(packet))
print(json.dumps({'gate':gb,'intake':ib,'packet':pb,'members':len(packet['files']),'status':reconcile['status']},sort_keys=True))
