#!/usr/bin/env python3
"""Independent exact trigger-removal review; no native or network operation."""
from pathlib import Path
import copy
import hashlib
import json
import yaml

ROOT=Path('/workspace/scratch/e7d374d77b0e/work59/workflow_retirement')
SPECS={
    'local37':('aaad69f1a8d125808f97216c2218a5a2a469a0be4c0080c7a360792ff93127ea',
               '97b2fe476ed7148b5dc580e62cd1113b48337597340823dcb41c32b78e14cd85',5),
    'originalbindings37':('b9cc06025e8774be2dd7da8c8b5c6928baef940412c0ffc8c49e7a33d4552308',
                         'd08b4df6fd6c3f73706e36a95912dcea9fc4ef91347731f826f93e9cf451086d',7),
    'originalcore37':('b25a9e842a97d95e107332758d436fb3eda75b19aa20d9b9912f0c83ecd46697',
                     '0507be242d1457718f9181b36f126fc6d0463741b1b1cdb3d6fb146287b48d42',6),
    'remaining27':('e1b5cd01a03ef3aa77bd9a8dd9a4301c6b2b2ae83f3df7c07cc0ed6f76752e43',
                   '1a14d9f7d08477f1d3f6fd1877caa0ef6fb193446f5d07361b49483200992de0',6),
}
checks=[]
def check(value,label):
    if not value:raise AssertionError(label)
    checks.append(label)
def sha(raw):return hashlib.sha256(raw).hexdigest()
rows=[]
for name,(before_pin,after_pin,removed_lines) in SPECS.items():
    original=ROOT/(name+'.original.yml');revised=ROOT/(name+'.revised.yml')
    a,b=original.read_bytes(),revised.read_bytes()
    check(sha(a)==before_pin and sha(b)==after_pin,'Exact original/revised pins '+name)
    start=a.index(b'  push:\n');end=a.index(b'  workflow_dispatch:\n')
    check(start<end and a.count(b'  push:\n')==1 and a.count(b'  workflow_dispatch:\n')==1,
          'Single trigger stanza '+name)
    deleted=a[start:end]
    check(b==a[:start]+a[end:] and len(deleted.splitlines())==removed_lines,
          'Exact push-only deletion '+name)
    check(a[end:]==b[b.index(b'  workflow_dispatch:\n'):],
          'Manual dispatch through all jobs byte-identical '+name)
    # BaseLoader preserves unquoted `on` as a key. PyYAML's default YAML1.1
    # boolean resolution would incorrectly interpret that GitHub event key.
    before=yaml.load(a,Loader=yaml.BaseLoader);after=yaml.load(b,Loader=yaml.BaseLoader)
    check(set(before['on'])=={'push','workflow_dispatch'} and set(after['on'])=={'workflow_dispatch'},
          'Exactly one remaining event '+name)
    expected=copy.deepcopy(before);del expected['on']['push']
    check(after==expected,'YAML structure differs only by deleted push event '+name)
    check(after['on']['workflow_dispatch']['inputs']['authorization_reference']['required']=='true',
          'Required manual coordination input preserved '+name)
    check(before['jobs']==after['jobs'] and before['permissions']==after['permissions'],
          'All job bodies and permission policy unchanged '+name)
    authored=json.loads((ROOT/(name+'.json')).read_bytes())
    check(authored['original_sha256']==before_pin and authored['revised_sha256']==after_pin
          and authored['removed_push_lines']==removed_lines
          and authored['manual_dispatch_and_jobs_byte_identical'] is True,
          'Authored hash record independently confirmed '+name)
    rows.append({'workflow':name,'original_path':str(original),'revised_path':str(revised),
                 'original_bytes':len(a),'revised_bytes':len(b),'original_sha256':before_pin,
                 'revised_sha256':after_pin,'removed_lines':removed_lines,
                 'removed_push_stanza':deleted.decode(),'unchanged_dispatch_and_jobs_sha256':sha(a[end:]),
                 'remaining_events':['workflow_dispatch'],'job_names':list(after['jobs'])})
report={'schema':'p196-r59-workflow-push-retirement-independent-review-v1',
        'status':'PASS_EXACT_PUSH_STANZA_REMOVALS_ONLY','reviewer':'root/bindings_closure',
        'checks_passed':len(checks),'workflows':rows,
        'conclusion':'All four revisions remove only the on.push event. Manual dispatch and every job body remain byte-identical, including theorem source pins, verifier calls, resource limits, reuse rules, permissions and always-retained artifacts. These revised definitions do not subscribe to push events.',
        'semantic_limit':'This source review does not cancel, inspect or attest any existing workflow run. Previously created runs are outside this trigger-only change.',
        'yaml_note':'String-preserving YAML parsing avoids the YAML1.1 on-as-boolean artifact; exact byte deletion independently establishes the complete change.',
        'theorem_source_changes':0,'verifier_changes':0,'policy_body_changes':0,'native_runs':0,
        'network_calls':0,'ref_mutations':0,'review_script_sha256':sha(Path(__file__).read_bytes())}
out=ROOT/'independent_review.json';raw=(json.dumps(report,indent=2)+'\n').encode();out.write_bytes(raw)
print(json.dumps({'status':report['status'],'checks_passed':len(checks),'path':str(out),
                  'bytes':len(raw),'sha256':sha(raw),'script_sha256':report['review_script_sha256']},indent=2))
