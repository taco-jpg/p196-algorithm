#!/usr/bin/env python3
"""One authorized metadata-only native evidence copy/readback; no proof execution."""
from pathlib import Path
import hashlib, importlib.util, json, sys, traceback
sys.dont_write_bytecode = True
BASE=Path('/workspace/scratch/41adaf5a294f/inactive_tail_canonicalization/native_binding')
EXPECTED_GUARD='3694471c69bf90e8bb7c4de827379c1624566a34fdf9f84e057bb9ce139b7aa4'
EXPECTED_PIN='e8b92694b74b3c6c19f2305ae8288c6b2461ea77437a357703d4f2f5a0776ac9'
EXPECTED_REVIEW='d7c9d2020d2e1149b0ed6f804bacb54214b36547bb8dfc0dae70d2324c072451'
def sha(raw): return hashlib.sha256(raw).hexdigest()
def inventory(root):
    return {str(p.relative_to(root)):{'bytes':p.stat().st_size,'sha256':sha(p.read_bytes())}
            for p in sorted(root.rglob('*')) if p.is_file()}
def write(path,value):
    with path.open('xb') as f: f.write((json.dumps(value,sort_keys=True,indent=2)+'\n').encode())
def main():
    source=BASE/'source'
    guard=source/'dfa196_search/inactive_tail_gate.py'
    pin_path=BASE/'inactive_tail_pin.json'
    review_path=BASE/'independent_source_review.json'
    if sha(guard.read_bytes())!=EXPECTED_GUARD or sha(pin_path.read_bytes())!=EXPECTED_PIN:
        raise ValueError('Frozen binding identity changed')
    if sha(review_path.read_bytes())!=EXPECTED_REVIEW:
        raise ValueError('Independent source review changed')
    parent=BASE/'readback'
    attempt=parent/'attempt_0001'
    if attempt.exists(): raise ValueError('Prior metadata readback exists')
    attempt.mkdir(parents=True)
    output=attempt/'copied_run'
    output.mkdir()
    pin=json.loads(pin_path.read_bytes())
    before=inventory(source)
    receipt={'schema':'p196-inactive-tail-native-actual-readback-v1','status':'RUNNING',
             'guard_sha256':EXPECTED_GUARD,'pin_sha256':EXPECTED_PIN,
             'independent_review_sha256':EXPECTED_REVIEW,'api_calls':[],
             'compile_calls':0,'checker_calls':0,'solver_calls':0,'old_controls':0,
             'proof_replays':0,'source_root':str(source),'copied_run':str(output)}
    write(attempt/'started.json',receipt)
    try:
        spec=importlib.util.spec_from_file_location('actual_inactive_tail_gate',guard)
        module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
        receipt['api_calls'].append('check_gate')
        identity=module.check_gate(source,pin)
        receipt['api_calls'].append('copy_gate_receipts')
        copied=module.copy_gate_receipts(source,output,pin)
        receipt['api_calls'].append('check_run_gate')
        readback=module.check_run_gate(output,pin)
        if identity!=copied or identity!=readback: raise ValueError('Actual copied identity differs')
        after=inventory(source)
        if before!=after: raise ValueError('Original binding files changed')
        files=inventory(output)
        if len(before)!=38 or len(files)!=40: raise ValueError('Complete evidence copy count')
        for path,item in before.items():
            if files.get(path)!=item: raise ValueError('Copied evidence bytes differ: '+path)
        receipt.update(status='PASS_ACTUAL_INACTIVE_TAIL_COPY_READBACK',identity=identity,
                       source_files=before,copied_files=files,copied_file_count=len(files),
                       source_file_count=len(before),original_inputs_unchanged=True,
                       module_count=2,endpoint_count=19,proof_groups={'inactive_tail':[1,14],'native_witness':[1,5]})
        write(attempt/'readback.json',receipt)
        print(json.dumps({'status':receipt['status'],'receipt':str(attempt/'readback.json'),
                          'sha256':sha((attempt/'readback.json').read_bytes()),
                          'copied_file_count':len(files),'source_file_count':len(before),
                          'api_calls':receipt['api_calls'],'proof_replays':0}))
    except BaseException as e:
        receipt.update(status='FAILED_METADATA_READBACK',error=repr(e),
                       traceback=traceback.format_exc(),observed_copied_files=inventory(output),
                       original_inputs_unchanged=(before==inventory(source)))
        write(attempt/'failure.json',receipt)
        raise
if __name__=='__main__': main()

