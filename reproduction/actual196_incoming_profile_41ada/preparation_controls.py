#!/usr/bin/env python3
"""Static packet and new relative-path controls; no proof helper is invoked."""
from pathlib import Path
import ast, hashlib, importlib.util, json, subprocess, yaml
ROOT=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    if not __debug__:raise RuntimeError('Python optimization forbidden')
    result=ROOT/'preparation_controls.json'
    if result.exists():raise RuntimeError('Preserve the completed new controls; do not repeat')
    parsed=[]
    for p in sorted(ROOT.rglob('*.py')):
        ast.parse(p.read_text());parsed.append(str(p.relative_to(ROOT)))
    w=yaml.load((ROOT/'workflow.yml').read_text(),Loader=yaml.BaseLoader)
    assert w['on']['push']['branches']==['research/41ada-incoming-profile-hosted']
    commands=[s['run']for s in w['jobs']['proof']['steps']if'run'in s]
    for cmd in commands:
        q=subprocess.run(['bash','-n'],input=cmd,text=True,capture_output=True)
        assert q.returncode==0,q.stderr
    spec=importlib.util.spec_from_file_location('incoming_path_metadata_control',ROOT/'common.py')
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    positives=['sources/P196/Example.lean.txt','payload/object.olean.gz']
    negatives=['/tmp/x','../x','a/../x','a//b','a'+chr(92)+'b','']
    for p in positives:m.safe(p)
    for p in negatives:
        try:m.safe(p)
        except Exception:pass
        else:raise AssertionError('Unsafe path accepted: '+repr(p))
    plan=json.loads((ROOT/'plan.json').read_text())
    assert len(plan['imports'])==25 and len(plan['targets'])==2
    assert sum(len(t['endpoints'])for t in plan['targets'])==9
    assert len({x['module']for x in plan['imports']})==25
    assert not({x['module']for x in plan['imports']}&{x['module']for x in plan['targets']})
    checked=[]
    for name,row in plan['files'].items():
        p=ROOT/name
        if p.is_file():
            assert p.stat().st_size==row['bytes']and sha(p)==row['sha256'],name
            checked.append(name)
    original=(ROOT/'history/replay_helper.before.py').read_text()
    current=(ROOT/'replay_owned_module.py').read_text()
    derivation=json.loads((ROOT/'history/replay_namespace_derivation.json').read_text())
    restored=current
    for row in reversed(derivation['changes']):
        assert restored.count(row['after'])==1
        restored=restored.replace(row['after'],row['before'])
    assert restored==original
    receipt={'status':'PASS_NEW_PACKET_STATIC_AND_PATH_GUARD_CONTROLS',
      'tested_plan_sha256':sha(ROOT/'plan.json'),'workflow_sha256':sha(ROOT/'workflow.yml'),
      'controls_source_sha256':sha(Path(__file__)),'python_files':parsed,'bash_blocks':len(commands),
      'valid_paths':len(positives),'rejected_paths':len(negatives),'modules':2,'endpoints':9,
      'protected_imports':25,'exact_replay_namespace_inverse':True,
      'locally_checked_file_pins':checked,'Lean_invocations':0,'solver_invocations':0,
      'download_invocations':0,'proof_helper_invocations':0,
      'scope':'New packet syntax, source partitions, helper inverse and relative-path guard only; imported source/object byte readback is a separate pinned transport gate.'}
    with result.open('x')as out:json.dump(receipt,out,indent=2,sort_keys=True);out.write('\n')
    print(json.dumps({'status':receipt['status'],'positive':2,'negative':6,'python_files':len(parsed),'bash_blocks':len(commands),'receipt_sha256':sha(result)}))
if __name__=='__main__':main()
