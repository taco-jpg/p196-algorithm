#!/usr/bin/env python3
"""Derive one first-compile harness with exact accepted import guards."""
import ast, hashlib, json
from pathlib import Path
ROOT=Path('/workspace/scratch/41adaf5a294f')
HERE=ROOT/'inactive_tail_canonicalization/native_witness'
H=HERE/'harness'
TARGET='P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTailNativeWitness'
PARENT_SHA='5e4948900b2e224e8fc5375df084bbb4ec92d8b064a49466d4ca6891adba7a36'
INPUT_SHA='cd8775d5920b5f7f0f72d763a6367c7a73c79a94779e0456d39eaa0f6b39026a'
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(x):return (json.dumps(x,indent=2)+'\n').encode()
def write(path,data):
    if isinstance(data,str):data=data.encode()
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():
        if path.read_bytes()!=data:raise RuntimeError('refuse overwrite: '+str(path))
    else:path.write_bytes(data)
def main():
    raw=(ROOT/'inactive_tail_canonicalization/harness/compile_new_module.py').read_bytes()
    if sha(raw)!=PARENT_SHA:raise RuntimeError('parent harness pin')
    original=raw.decode();inputs_raw=(H/'execution_inputs.json').read_bytes()
    if sha(inputs_raw)!=INPUT_SHA:raise RuntimeError('frozen inputs changed')
    inputs=json.loads(inputs_raw)
    extra='    extra_path=ROOT/"inactive_tail_canonicalization/native_witness/harness/execution_inputs.json"\n'
    extra+='    if sha(extra_path)!="'+INPUT_SHA+'":raise RuntimeError("native witness execution input pin")\n'
    extra+='    extra=json.loads(extra_path.read_bytes())\n'
    extra+='    if extra["status"]!="FROZEN_ACCEPTED_IMPORTS_ONLY" or extra["dependency_count"]!=66 or extra["complete_closure_count"]!=67:raise RuntimeError("native witness import scope")\n'
    extra+='    if sha(target)!=extra["source_sha256"]:raise RuntimeError("reviewed native witness source changed")\n'
    extra+='    for row in extra["protected_files"]:\n        p=pathlib.Path(row["path"])\n        if not p.is_file() or sha(p)!=row["sha256"]:raise RuntimeError("native witness accepted input changed: "+str(p))\n        checked[str(p)]=row["sha256"]\n'
    edits=[
      ('STAGING = ROOT / "inactive_tail_canonicalization/compile_staging"','STAGING = ROOT / "inactive_tail_canonicalization/native_witness/compile_staging"'),
      ('if args.module not in {"P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTail"}:','if args.module not in {"'+TARGET+'"}:'),
      ('history=ROOT/"inactive_tail_canonicalization"/"compile_history"/args.group','history=ROOT/"inactive_tail_canonicalization/native_witness"/"compile_history"/args.group'),
      ('    return checked\n',extra+'    return checked\n')]
    new=original
    for a,b in edits:
        if new.count(a)!=1:raise RuntimeError('nonunique exact edit')
        new=new.replace(a,b)
    inverse=new
    for a,b in reversed(edits):
        if inverse.count(b)!=1:raise RuntimeError('nonunique inverse')
        inverse=inverse.replace(b,a)
    if inverse!=original:raise RuntimeError('inverse mismatch')
    ast.parse(new)
    write(H/'compile_new_module.py',new)
    write(H/'history/compile_new_module.inactive_tail.py.txt',original)
    write(H/'source_derivation.json',enc({'schema':'p196-inactive-native-compile-harness-derivation-v1','parent_sha256':PARENT_SHA,'source_sha256':sha(new.encode()),'edits':[{'before':a,'after':b,'occurrences':1} for a,b in edits],'inverse_byte_exact':True,'python_ast':'PASS','harness_executions':0,'proof_calls':0}))
    endpoints=['native_rows_reset_tail','safety_rows_reset_tail','restricted_witnesses_active','restricted_witnesses_inactive','native_auxiliary_witness_reset_tail']
    plan={'schema':'p196-inactive-native-first-compile-plan-v1','status':'PENDING_INDEPENDENT_EXECUTION_REVIEW','module_count':1,'endpoint_count':5,'module':TARGET,'endpoints':['Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.NativeWitness.'+e for e in endpoints],'source_sha256':inputs['source_sha256'],'source_bytes':12178,'harness_sha256':sha(new.encode()),'execution_inputs_sha256':INPUT_SHA,'import_inventory_sha256':sha((H/'import_inventory.json').read_bytes()),'accepted_inactive_tail_report_sha256':inputs['accepted_inactive_tail_report_sha256'],'restoration_sha256':inputs['restoration_sha256'],'source_review_sha256':'633511dc1872c8f53c7e427cd8ddbe3eb86227642ba0fa351327e690ab8144e8','limits':{'address_space_bytes':8*1024**3,'timeout_seconds_max':1200,'stack_kib_max':262144,'lean_threads':1,'warnings_as_errors':True},'first_command':['python3','-B',str(H/'compile_new_module.py'),TARGET,'--group','native_witness','--seconds','300','--stack-kib','262144'],'old_import_compiles':0,'old_import_replays':0,'official_replays_by_this_helper':0,'solver_queries':0}
    write(H/'plan.json',enc(plan))
    print(json.dumps({'status':'FROZEN_PENDING_INDEPENDENT_EXECUTION_REVIEW','plan_sha256':sha(enc(plan)),'harness_sha256':sha(new.encode()),'inputs_sha256':INPUT_SHA,'inventory_sha256':plan['import_inventory_sha256'],'new_compile_calls':0}))
if __name__=='__main__':main()
