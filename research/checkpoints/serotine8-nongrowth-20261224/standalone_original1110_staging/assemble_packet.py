#!/usr/bin/env python3
"""Prepare the complete original1110 four-module/six-endpoint frozen packet.

This copies accepted controller policy and original evidence, without executing
Lean or changing any accepted source, receipt, dependency, runtime, or helper.
"""
import hashlib,json,re
from pathlib import Path

HERE=Path(__file__).resolve().parent
CP=HERE.parent
OLD=CP/'standalone1110_staging'
PACKET=HERE/'packet'

def pin(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def put(path,raw):
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():
        assert path.read_bytes()==raw, f'Existing evidence must remain exact: {path}'
    else:
        path.write_bytes(raw)

def substitute(text,pairs):
    for before,after in pairs:
        assert before in text, f'Missing controller substitution: {before}'
        text=text.replace(before,after)
    return text

assert not (PACKET/'control.json').exists(), 'Initial assembly only'
assert pin((PACKET/'dependency_manifest.json').read_bytes())['sha256']=='5ef9146269b19fb3288debc30b92570030bc726d35aa503de8ff5da42f7d8a2b'

gate=(OLD/'packet/gate.py').read_text()
assert pin(gate.encode())['sha256']=='806f12b35db7e1f547027fef61fd5d62188dbdbee250e8f1c63a8d453df5ccdb'
gate=substitute(gate,[
    ('Frozen5/7','Frozen4/6'),('incoming1110','original1110'),
    ('==len(c["targets"])==5 and c["new_endpoint_count"]==7,"Scope5/7"',
     '==len(c["targets"])==4 and c["new_endpoint_count"]==6,"Scope4/6"'),
    ('c["original_module_count"]==78,"Original pool78"',
     'c["original_module_count"]==82,"Original pool82"'),
    ('==7,"Exactly seven distinct endpoints"','==6,"Exactly six distinct endpoints"'),
    ('==7,"Seven expanded intended-type applications"','==6,"Six expanded intended-type applications"'),
    ('source_object_count==156,"All78 source/object pairs"',
     'source_object_count==164,"All82 source/object pairs"'),
    ('"module_count":78','"module_count":82'),
    ('"source_object_count":156','"source_object_count":164'),
    ('"new_module_count":5,"new_endpoint_count":7','"new_module_count":4,"new_endpoint_count":6'),
    ('"original_module_count":78','"original_module_count":82'),
    ('h.NATIVE_PROCESSES==11,"Exactly five compile, five replay, one expanded audit processes"',
     'h.NATIVE_PROCESSES==9,"Exactly four compile, four replay, one expanded audit processes"'),
    ('FIVE_SOURCE_SEVEN_ENDPOINT_STRICT_STANDALONE_PASS','FOUR_SOURCE_SIX_ENDPOINT_STRICT_STANDALONE_PASS'),
    ('"modules":5,"endpoints":7','"modules":4,"endpoints":6')
])
put(PACKET/'gate.py',gate.encode())

publisher=(OLD/'packet/publish_receipt.py').read_text()
assert pin(publisher.encode())['sha256']=='64d9d27f9a5632507ab6a07729de4efe5a66d6b208087cadaee20f0c586301c3'
publisher=substitute(publisher,[
    ('frozen5/7','frozen4/6'),
    ('FIVE_SOURCE_SEVEN_ENDPOINT_STRICT_STANDALONE_PASS','FOUR_SOURCE_SIX_ENDPOINT_STRICT_STANDALONE_PASS'),
    ('result["new_module_count"]==5 and result["new_endpoint_count"]==7 and result["native_processes"]==11',
     'result["new_module_count"]==4 and result["new_endpoint_count"]==6 and result["native_processes"]==9'),
    ('result["original_module_count"]==78','result["original_module_count"]==82'),
    ('["compile","replay"]*5+["audit"]','["compile","replay"]*4+["audit"]'),
    ('len(result["axioms"])==7,"Seven endpoints"','len(result["axioms"])==6,"Six endpoints"'),
    ('len(result["targets"])==5,"Five target results"','len(result["targets"])==4,"Four target results"'),
    ('Direct196Incoming1110','Direct196Original1110'),
    ('incoming1110-five-module-seven-endpoint','original1110-four-module-six-endpoint'),
    ('"module_count":5,"audited_endpoint_count":7','"module_count":4,"audited_endpoint_count":6'),
    ('"original_dependency_count":78','"original_dependency_count":82'),
    ('"native_processes":11','"native_processes":9'),
    ('Five standalone Lean4.19.0','Four standalone Lean4.19.0')
])
put(PACKET/'publish_receipt.py',publisher.encode())

specs=[
 ('OriginalOverflowNineRuns','8806c5af5fb80794724a948749cf1cadad75766441641b0cc507b1ebd6679052',[
   'original_overflow_emission_iff','original_overflow_nine_run_iff']),
 ('Original1110Grammar','8a27e52b8b990aa1e1ed14b66eea1eaf2532f5dc8b2d101279fb6b0d043fd7cd',[
   'overflow_then_original110_iff_original1110']),
 ('Original1110Canonical','6bfe1652a006a16675fc0e5901cfa27ab54a49cc01321638ecd275ff87031aa7',[
   'canonical_three_overflows_fourth_palindrome_iff_original',
   'actual196_three_overflows_fourth_palindrome_iff_original']),
 ('OriginalFourStepLanguages','f7c114d2e2cb746290c521fa805b45aafd349a454d3b7a960bf532669489cab5',[
   'actual196_four_step_growth_tail_source_languages'])
]
targets=[]
for name,sha,endpoints in specs:
    raw=(CP/'draft'/f'{name}.lean.txt').read_bytes()
    assert pin(raw)['sha256']==sha
    rel=f'sources/P196/Direct196Nongrowth/{name}.lean'
    put(PACKET/rel,raw)
    targets.append({'module':'P196.Direct196Nongrowth.'+name,'source_path':rel,**pin(raw),
       'imports':re.findall(r'^import (\S+)$',raw.decode(),re.M),
       'endpoints':['Direct196Nongrowth.'+e for e in endpoints],
       'verification_status':'UNVERIFIED_NEW_SOURCE_PENDING_NATIVE_GATE'})

audit=(CP/'draft/Original1110Expanded.audit.lean.txt').read_bytes()
assert pin(audit)['sha256']=='13f7a896990e75d41de8db64ed058f98e952d8d6f9d1019c9c573a1c7b55fb7c'
put(PACKET/'ImportedExpandedAudit.lean',audit)
control=json.loads((OLD/'packet/control.json').read_text())
control.update({
 'schema':'p196-original1110-frozen-standalone-gate-v1',
 'status':'FROZEN_FOUR_SOURCE_SIX_ENDPOINT_NATIVE_PENDING',
 'new_module_count':4,'new_endpoint_count':6,'original_module_count':82,
 'planned_native_processes':9,
 'prior_accepted_source_commit':'2419c4bcb4dabaff5607f40c953f1839aeef39d0',
 'prior_accepted_receipt_commit':'f317a3b923687cdd387ce9b8178ea5de933eaf86',
 'required_source_ancestor':'f317a3b923687cdd387ce9b8178ea5de933eaf86',
 'original_archives':json.loads((HERE/'original_archives.json').read_text()),
 'targets':targets,
 'audit':{'path':'ImportedExpandedAudit.lean',**pin(audit),
    'endpoints':[e for t in targets for e in t['endpoints']],
    'statement_review':'Six fully expanded intended types: exact scalar, complete maximal interval, full original1110 language, canonical and actual196 iff, exclusive actual196 growth-tail classification without a first-carry premise'},
 'root_review':{'approved':False,'status':'Source and intended-type reviews complete. Exact controller and original82 preparation reviews pending; no native acceptance.'}
})
control['packet_files']={p.relative_to(PACKET).as_posix():pin(p.read_bytes())
    for p in sorted(PACKET.rglob('*')) if p.is_file()}
put(PACKET/'control.json',(json.dumps(control,sort_keys=True,indent=2)+'\n').encode())

workflow=(OLD/'workflow.yml').read_text()
assert pin(workflow.encode())['sha256']=='25a267b45f26a9e090dea69b28c0a31698426264b0d89fccca90b1d9a71c29e8'
workflow=substitute(workflow,[
 ('research-serotine8-incoming1110','research-serotine8-original1110'),
 ('standalone1110_staging','standalone_original1110_staging'),
 ('6e6ee44bdb4381f7b366e1aa35e502d396d5652657713b74b66795ba46cbbe9a',pin((PACKET/'control.json').read_bytes())['sha256']),
 ('1d6a3bb6c60f647acb370be7ec09d8793e653788','f317a3b923687cdd387ce9b8178ea5de933eaf86'),
 ('Direct196Incoming1110','Direct196Original1110'),
 ('c["new_module_count"]==5 and c["new_endpoint_count"]==7 and c["original_module_count"]==78',
  'c["new_module_count"]==4 and c["new_endpoint_count"]==6 and c["original_module_count"]==82'),
 ('r8-1110-','r8-original1110-'),
 ('Five strict builds and same-object replays with seven expanded endpoint audits',
  'Four strict builds and same-object replays with six expanded endpoint audits'),
 ('incoming1110 five-source seven-endpoint','original1110 four-source six-endpoint'),
 ('serotine8-incoming1110-${{','serotine8-original1110-${{')
])
put(HERE/'workflow.yml',workflow.encode())
report={'status':'ASSEMBLED_SOURCE_ONLY_ROOT_APPROVAL_FALSE','source_parent':control['required_source_ancestor'],
 'old_control':pin((OLD/'packet/control.json').read_bytes()),'new_control':pin((PACKET/'control.json').read_bytes()),
 'old_gate':pin((OLD/'packet/gate.py').read_bytes()),'new_gate':pin(gate.encode()),
 'old_publisher':pin((OLD/'packet/publish_receipt.py').read_bytes()),'new_publisher':pin(publisher.encode()),
 'old_workflow':pin((OLD/'workflow.yml').read_bytes()),'new_workflow':pin(workflow.encode()),
 'targets':targets,'audit':control['audit'],'original_module_count':82,'new_module_count':4,
 'new_endpoint_count':6,'planned_native_processes':9,'native_processes_launched':0,
 'immutable_policies':['same publisher branch and concurrency','original runtime and official checker',
  'one CPU,8GiB,1200s per stage','strict warnings','only propext,Classical.choice,Quot.sound',
  'full intended types','exact original-source/object and same-new-object replay identities',
  'zero accepted dependency native invocations','reports-only receipt commit','no main publication']}
put(HERE/'assembly_review.json',(json.dumps(report,sort_keys=True,indent=2)+'\n').encode())
print(json.dumps({k:report[k] for k in ('status','new_control','new_gate','new_publisher','new_workflow','original_module_count','new_module_count','new_endpoint_count','planned_native_processes')}))
