#!/usr/bin/env python3
"""Prepare new inert profile-support reader sources; execute no reader or binder."""
from pathlib import Path
import ast
import difflib
import hashlib
import json
import pprint
import re

HERE=Path(__file__).resolve().parent
WORK=HERE.parents[1]
OLD=WORK/'inactive_tail_constructor/derivative/terminal_intake_preparation_actual_dispatch'
PACKET=HERE/'packet'
OUT=HERE/'terminal_intake_preparation'
OLD_COMMIT='5ccbb14937f20ded7d653c6c97f7fe87190604da'
OLD_TEMPLATE='36c8b43784eafe1506b900db073084df9e1f76a19d55dde7471d80139c79a8e8'
OLD_BINDER='02dc876aa30b45ee13e88db796d102a387594da4c0fd1fd7fc0653a9dcfbb0ec'
OLD_UNKNOWN='3d8212b89d479c42fcfd741d5ae728fd273857c03de97e60a9c5b6e42c9c9daf'
MANIFEST='d9902317f95bc5a4b701200e1dd90fcd18d92c22e46b21d5f7e9f5d6d536a241'
OPERATIONS='2d1a3d4b55f7a4d551fc62595242a1a501708d6e29a17447486d38de117f9c26'
SOURCE_REVIEW='c241d016165911b021e3ff03af0fcdf8fd344e566c97b5e15d579865b573a8e2'
PROFILE_PIN='63245a3e353e15f3d577d5f31e0f7326ff1c5ee85df45f90ede9104b144491ee'
PROFILE_READBACK='7179d9bd8abea5549a389a1ebc59aa288182cbc7234a4f91c1da6b79318d85b1'
PROFILE_GUARD='73c079b8d6648aa03a7a221ba8aef9beadfff3ccb9769656fdd25726245c6583'
PROFILE_CONTROLS='756d1424cd702907c983ec66b670498c33d006efeab2cef6f08ae0b046dd29bd'
PROFILE_ORDER='anchor20-profile27-rc-both-coordinates-raw4-active-support'
COLLECTOR_ORDER='existing-pool-collector-support-left-before-right-diagonal-once'
PREDECESSOR_QUERY='23c933e4786a0d2769b66ed7563d390ab33d66eae7bb82eb2727b46ee92cbf9f'
ACTUAL_DISPATCH='97ee5b04593332285dca18a30ad763811f968e839fc616dec4f06582f78fe63c'
PREPARATION_METADATA='442f1fe15adcd8fed6b66bcdd4ec4a18a0276ab496cda276a5592e520ff1ad19'
PREPARATION_INTAKE='816b6348ee4eaa1512a0aa1c5e6c900e1fee65c2c6faf99fe4b86e9122c2caf6'
PREPARATION_PASS='418527304e736c837f89c4e53a667ec109c06c4c342fe17a8c62d2e81700a2a8'
ACTUAL_RUN_ID=51716457918
ACTUAL_SOURCE_COMMIT='743d8932ba21192f39e7b144edfb29d93678dea9'
PENDING={}

def need(ok,message):
    if not ok:raise ValueError(message)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def enc(value):return (json.dumps(value,indent=2,sort_keys=True)+'\n').encode()
def bound(path,expected):
    need(path.is_file() and not path.is_symlink(),'Regular source required: '+str(path))
    raw=path.read_bytes();need(sha(raw)==expected,'Exact source differs: '+str(path));return raw
def save(name,raw):
    need(name not in PENDING,'Duplicate prepared path: '+name);PENDING[name]=raw
def declaration(text,name,kind='function'):
    nodes=[n for n in ast.parse(text).body if
       (kind=='function' and isinstance(n,ast.FunctionDef) and n.name==name) or
       (kind=='assignment' and isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets))]
    need(len(nodes)==1,'Unique declaration required: '+name)
    n=nodes[0];return ''.join(text.splitlines(True)[n.lineno-1:n.end_lineno]).rstrip('\n')

class Edit:
    def __init__(self,path,expected):
        self.path=path;self.original=bound(path,expected).decode();self.text=self.original;self.edits=[]
    def replace(self,before,after,count=1):
        pattern=('(?m)^' if before.startswith('    ') else '')+re.escape(before)
        positions=[m.start() for m in re.finditer(pattern,self.text)]
        need(before!=after and len(positions)==count and count>0,'Exact edit differs: '+repr(before[:100]))
        for offset in reversed(positions):
            self.edits.append({'offset':offset,'before':before,'after':after})
            self.text=self.text[:offset]+after+self.text[offset+len(before):]
    def all(self,before,after):self.replace(before,after,self.text.count(before))
    def constant(self,name,value):
        self.replace(declaration(self.text,name,'assignment'),name+' = '+repr(value))
    def finish(self,name,label):
        ast.parse(self.text,filename=name);back=self.text
        for e in reversed(self.edits):
            at=e['offset'];need(back[at:at+len(e['after'])]==e['after'],'Inverse offset differs')
            back=back[:at]+e['before']+back[at+len(e['after']):]
        need(back==self.original,'Original source inverse differs')
        save(name,self.text.encode());save('history/'+label+'.txt',self.original.encode())
        report={'status':'SOURCE_ONLY_EXACT_INVERSE','old_commit':OLD_COMMIT,'old_path':str(self.path.relative_to(WORK)),
            'old_sha256':sha(self.original.encode()),'new_path':name,'new_sha256':sha(self.text.encode()),
            'edits':self.edits,'inverse_restores_original':True,'reader_calls':0,'binder_calls':0,
            'guard_calls':0,'proof_calls':0,'query_scans':0,'controls_repeated':0,'native_queries':0}
        save('derivations/'+label+'.json',enc(report))
        save('derivations/'+label+'.diff',''.join(difflib.unified_diff(self.original.splitlines(True),self.text.splitlines(True),fromfile=label+'.original',tofile=name)).encode())
        return report

def names(e):
    for before,after in [('direct36_tail','direct36_profile'),('direct36-tail','direct36-profile'),
       ('DIRECT36_TAIL','DIRECT36_PROFILE'),('First36-tail','First36-profile'),
       ('first36_tail','first36_profile'),('FIRST36_TAIL','FIRST36_PROFILE'),
       ('Original36-tail','Original36-profile'),('original36_tail','original36_profile'),
       ('DISTINCT36_TAIL','DISTINCT36_PROFILE'),('unknown_query36_tail','unknown_query36_profile')]:
        if before in e.text:e.all(before,after)
    for before,after in [('p196-reviewed-inactive-tail-direct36-dispatch-v1','p196-reviewed-inactive-profile-direct36-dispatch-v1'),
       ('LAUNCHING_ONE_REVIEWED36_INACTIVE_TAIL_QUERY','LAUNCHING_ONE_REVIEWED36_INACTIVE_PROFILE_QUERY'),
       ('"source_groups": 36','"source_groups": 40')]:
        if before in e.text:e.all(before,after)

def support_constants():
    return '\nPROFILE_ORDER = '+repr(PROFILE_ORDER)+'\nCOLLECTOR_ORDER = '+repr(COLLECTOR_ORDER)+\
       '\nPROFILE_READBACK_SHA = '+repr(PROFILE_READBACK)+'\nPROFILE_CONTROLS_SHA = '+repr(PROFILE_CONTROLS)

def support_fields(indent,profile_value=None):
    rows=[]
    if profile_value is not None:rows.append('"inactive_profile_gate": '+profile_value+',')
    rows += ['"inactive_profile_order": PROFILE_ORDER, "inactive_collector_order": COLLECTOR_ORDER,',
      '"inactive_profile_lean_status": "FULL_PASS_1_SOURCE_9_ENDPOINTS",',
      '"inactive_profile_clauses": 30736, "inactive_profile_new_variables": 0,',
      '"inactive_profile_literals": 61472, "inactive_profile_maximum_clause_length": 2,',
      '"inactive_collector_clauses": 361552, "inactive_collector_new_variables": 0,',
      '"inactive_collector_literals": 723104, "inactive_collector_maximum_clause_length": 2,',
      '"profile_support_added_clauses": 392288, "profile_support_added_variables": 0,',
      '"inactive_profile_controls_sha256": PROFILE_CONTROLS_SHA,']
    return '\n'.join(indent+s for s in rows)

def derive_terminal(manifest,sources,ops):
    records=bound(PACKET/'source/dfa196_search/direct36_profile_records.py',sources['dfa196_search/direct36_profile_records.py']).decode()
    unknown=Edit(OLD/'reader_sources/unknown_query36_tail.py',OLD_UNKNOWN)
    names(unknown)
    unknown.replace('from inactive_tail_gate import check_run_gate as check_inactive_run_gate',
       'from inactive_tail_gate import check_run_gate as check_inactive_run_gate\nfrom inactive_profile_gate import check_run_gate as check_profile_support_run_gate')
    complete=declaration(records,'audit_history')
    suffix="    proof = audit_native_proof(rd, cfg, query['query_sha256'])\n    history['native_proof_sha256'] = proof['sha256']\n"
    need(complete.count(suffix)==1,'Exact native proof suffix differs')
    query_only=complete.replace('def audit_history(','def audit_unknown_history(',1).replace(suffix,'',1)
    unknown.replace(declaration(unknown.text,'audit_unknown_history'),query_only)
    unknown.finish('reader_sources/unknown_query36_profile.py','unknown_query36_tail')
    save('derivations/unknown_from_direct36_profile.json',enc({'status':'EXACT_COMPLETE_HISTORY_WITH_FINAL_NATIVE_PROOF_SUFFIX_OMITTED',
       'source_sha256':sources['dfa196_search/direct36_profile_records.py'],'source_function':'audit_history',
       'renamed_function':'audit_unknown_history','omitted_exact_text':suffix,
       'original_function_sha256':sha(complete.encode()),'new_function_sha256':sha(query_only.encode()),
       'query_scans':0,'native_proof_verdict_claimed':False}))
    terminal=Edit(OLD/'intake_original36_tail.py.txt',OLD_TEMPLATE);names(terminal)
    for key,value in [('MANIFEST_SHA',MANIFEST),('DRIVER_SHA',sources['dfa196_search/run_actual196_direct36_profile.py']),
       ('BINDING_SHA',sources['dfa196_search/direct36_profile_binding.json']),
       ('SOURCE_COMMIT','__ACTUAL_PROFILE_SOURCE_COMMIT__'),('DISPATCH_SHA','__ACTUAL_PROFILE_DISPATCH_SHA256__'),
       ('PREPARATION_SOURCE_COMMIT','__ACTUAL_PROFILE_PREPARATION_SOURCE__'),
       ('CONSTRUCTION_PARENT_COMMIT','__ACTUAL_PROFILE_CONSTRUCTION_PARENT__'),('OLD_QUERY_SHA',PREDECESSOR_QUERY)]:terminal.constant(key,value)
    marker='INACTIVE_READBACK_SHA = '+repr('bbbb60662a669161e786c53026a8520612f584ff670d714b8d235be6881ef6d7')
    terminal.replace(marker,marker+support_constants())
    old_map=declaration(terminal.text,'READER_SHA','assignment');reader_map=ast.literal_eval(ast.parse(old_map).body[0].value)
    reader_map['intake_preparation']=ops['intake_preparation.py'];reader_map['direct36_profile_records']=sources['dfa196_search/direct36_profile_records.py']
    reader_map['unknown_query36_profile']=sha(unknown.text.encode())
    ordered={}
    for key,value in reader_map.items():
        if key=='direct36_profile_records':ordered['inactive_profile_gate']=PROFILE_GUARD
        ordered[key]=value
    reader_map=ordered;terminal.replace(old_map,'READER_SHA = '+json.dumps(reader_map,indent=4))
    terminal.replace('def checked_packet(package, proof_raw, anchored_raw, reachable_raw, inactive_raw, modules):',
       'def checked_packet(package, proof_raw, anchored_raw, reachable_raw, inactive_raw, profile_raw, modules):')
    terminal.replace('prep.check_packet(package, proof_raw, anchored_raw, reachable_raw, inactive_raw)',
       'prep.check_packet(package, proof_raw, anchored_raw, reachable_raw, inactive_raw, profile_raw)')
    terminal.replace('manifest_raw, manifest, prepare_sha, proof, anchored, reachable, inactive, binding = values',
       'manifest_raw, manifest, prepare_sha, proof, anchored, reachable, inactive, profile, binding = values')
    marker='    need(digest(inactive_raw) == INACTIVE_READBACK_SHA, "Actual inactive-tail2/19 readback differs")'
    terminal.replace(marker,marker+'\n    need(digest(profile_raw) == PROFILE_READBACK_SHA, "Actual simultaneous profile1/9 readback differs")')
    marker='                         "inactive_tail_literals": 960, "inactive_tail_maximum_clause_length": 2,'
    terminal.replace(marker,marker+'\n'+support_fields('                         ','profile["identity"]'))
    marker='    expected_sources["inactive_tail_lean_gate"] = inactive["identity"]'
    terminal.replace(marker,marker+'\n    expected_sources["inactive_profile_lean_gate"] = profile["identity"]')
    terminal.replace('reachable=reachable, inactive=inactive, binding=binding,',
       'reachable=reachable, inactive=inactive, profile=profile, binding=binding,')
    terminal.replace('packet["reachable"], packet["inactive"], packet["binding"],',
       'packet["reachable"], packet["inactive"], packet["profile"], packet["binding"],')
    marker='                     "inactive_tail_order": INACTIVE_ORDER,'
    terminal.replace(marker,marker+'\n                     "inactive_profile_gate": packet["profile"]["identity"],\n'
       '                     "inactive_profile_order": PROFILE_ORDER, "inactive_collector_order": COLLECTOR_ORDER,\n'
       '                     "inactive_profile_controls_sha256": PROFILE_CONTROLS_SHA,')
    marker='                 "inactive_tail_order": INACTIVE_ORDER,'
    terminal.replace(marker,marker+'\n                 "inactive_profile_gate": binding["inactive_profile_gate"],\n'
       '                 "inactive_profile_order": PROFILE_ORDER, "inactive_collector_order": COLLECTOR_ORDER,')
    terminal.replace('Original36-profile cannot reuse the completed original36 query',
       'Original36-profile cannot reuse the completed original36-tail query')
    terminal.replace('    need(type(history["total_clauses"]) is int and history["total_clauses"] >= 15247441 + 97633 + 23956 + 12951 + 480\n'
       '         and type(history["total_variables"]) is int and history["total_variables"] > 0,',
       '    need(type(history["total_clauses"]) is int and history["total_clauses"] == 24990243\n'
       '         and type(history["total_variables"]) is int and history["total_variables"] == 638502,')
    marker='    parser.add_argument("--inactive-proof-readback", type=Path, required=True)'
    terminal.replace(marker,marker+'\n    parser.add_argument("--profile-proof-readback", type=Path, required=True)')
    marker='    inactive_raw = small(args.inactive_proof_readback)'
    terminal.replace(marker,marker+'\n    profile_raw = small(args.profile_proof_readback)')
    terminal.replace('checked_packet(args.package, proof_raw, anchored_raw, reachable_raw, inactive_raw, modules)',
       'checked_packet(args.package, proof_raw, anchored_raw, reachable_raw, inactive_raw, profile_raw, modules)')
    marker='    immutable(args.output / "accepted_inactive_proof_readback.json", inactive_raw)'
    terminal.replace(marker,marker+'\n    immutable(args.output / "accepted_profile_support_proof_readback.json", profile_raw)')
    terminal.replace('# Existing readers check separate copied 9/62, 4/16, 4/10 and 2/19 evidence.',
       '# Existing readers check separate copied 9/62, 4/16, 4/10, 2/19 and 1/9 evidence.')
    marker=('        need(exact(cfg["sources"]["inactive_tail_lean_gate"], packet["inactive"]["identity"]),\n'
       '             "Actual copied2/19 identity differs from the accepted readback")')
    terminal.replace(marker,marker+'\n        need(exact(cfg["sources"]["inactive_profile_lean_gate"], packet["profile"]["identity"]),\n'
       '             "Actual copied1/9 identity differs from the accepted readback")')
    marker='            "inactive_tail_order": INACTIVE_ORDER,'
    terminal.replace(marker,marker+'\n            "inactive_profile_proof_readback_sha256": PROFILE_READBACK_SHA,\n'
       '            "inactive_profile_gate": packet["profile"]["identity"],\n'
       '            "inactive_profile_order": PROFILE_ORDER, "inactive_collector_order": COLLECTOR_ORDER,\n'
       '            "inactive_profile_controls_sha256": PROFILE_CONTROLS_SHA,')
    terminal.finish('intake_original36_profile.py.txt','intake_original36_tail')
    return terminal,reader_map

def derive_binder(terminal,manifest,ops,dispatch):
    binder=Edit(OLD/'bind_original_run.py',OLD_BINDER);names(binder)
    for key,value in [('TEMPLATE_SHA',sha(terminal.text.encode())),('MANIFEST_SHA',MANIFEST),
       ('SOURCE_REVIEW_SHA',SOURCE_REVIEW),('ACTUAL_DISPATCH_SHA',ACTUAL_DISPATCH),
       ('ACTUAL_PREPARATION_METADATA_SHA',PREPARATION_METADATA),
       ('ACTUAL_PREPARATION_INTAKE_SHA',PREPARATION_INTAKE),('ACTUAL_RUN_ID',ACTUAL_RUN_ID),
       ('ACTUAL_SOURCE_COMMIT',ACTUAL_SOURCE_COMMIT),('PREPARE_SHA',ops['prepare.py']),
       ('LAUNCH_SHA',ops['launch.py']),
       ('WORKFLOW_SHA',ops['workflow_drafts/research-41ada-direct36-profile-construct.yml'])]:
        binder.constant(key,value)
    binder.replace('RESOURCES = ',support_constants().lstrip('\n')+'\nRESOURCES = ')
    binder.replace('    need(is_hex(SOURCE_REVIEW_SHA, 64), "Pin the actual completed independent source review")',
       '    need(SOURCE_REVIEW_SHA == '+repr(SOURCE_REVIEW)+', "Exact completed independent source review differs")')
    calls=[node for node in ast.walk(ast.parse(binder.text)) if isinstance(node,ast.Call)
       and isinstance(node.func,ast.Name) and node.func.id=='need' and node.args
       and isinstance(node.args[0],ast.Call) and isinstance(node.args[0].func,ast.Name)
       and node.args[0].func.id=='exact' and node.args[0].args
       and isinstance(node.args[0].args[0],ast.Name) and node.args[0].args[0].id=='dispatch']
    need(len(calls)==1,'Unique original exact dispatch literal required')
    binder.replace(ast.get_source_segment(binder.text,calls[0]),
       'need(exact(dispatch, '+pprint.pformat(dispatch,width=100,sort_dicts=True)+'), "Exact actual original36-profile dispatch differs")')
    marker='        "inactive_tail_literals": 960, "inactive_tail_maximum_clause_length": 2,'
    binder.replace(marker,marker+'\n'+support_fields('        '))
    marker='         "Original actual2/19 readback differs")'
    binder.replace(marker,marker+'\n    need(sha(read_file(package, "inactive_profile_proof_readback.json")) == PROFILE_READBACK_SHA,\n'
       '         "Original actual1/9 readback differs")\n'
       '    need(sha(read_file(package, "inactive_profile_controls/result.json")) == PROFILE_CONTROLS_SHA,\n'
       '         "Original completed new controls differ")\n'
       '    fields(prep_intake, {"inactive_profile_order": PROFILE_ORDER, "inactive_collector_order": COLLECTOR_ORDER,\n'
       '        "inactive_profile_controls_sha256": PROFILE_CONTROLS_SHA}, "Original profile-support preparation intake")')
    binder.replace('                          ("inactive_tail_proof_readback.json", "inactive_tail_gate")]:',
       '                          ("inactive_tail_proof_readback.json", "inactive_tail_gate"),\n'
       '                          ("inactive_profile_proof_readback.json", "inactive_profile_gate")]:')
    binder.replace('len(rows) == 204, "Incomplete36-tail source/evidence manifest"',
       'len(rows) == 233, "Incomplete36-profile source/evidence manifest"')
    binder.replace('len(reader_sha) == 13, "Wrong original reader set"',
       'len(reader_sha) == 14, "Wrong original reader set"')
    binder.all('__ACTUAL_TAIL_','__ACTUAL_PROFILE_')
    marker='        "inactive_tail_proof_readback_sha256": '+repr('bbbb60662a669161e786c53026a8520612f584ff670d714b8d235be6881ef6d7')+','
    binder.replace(marker,marker+'\n        "inactive_profile_proof_readback_sha256": PROFILE_READBACK_SHA,\n'
       '        "inactive_profile_controls_sha256": PROFILE_CONTROLS_SHA,\n'
       '        "expected_query_clauses": 24990243, "expected_query_variables": 638502,')
    binder.finish('bind_original_run.py','bind_original36_tail')
    return binder

def copy_readers(reader_map,ops,sources):
    for module,expected in reader_map.items():
        name='reader_sources/'+module+'.py'
        if name in PENDING:
            need(sha(PENDING[name])==expected,'Prepared reader hash differs: '+module);continue
        if module=='intake_preparation':path=PACKET/'intake_preparation.py'
        elif module in ('direct36_profile_records','inactive_profile_gate'):
            path=PACKET/'source/dfa196_search'/f'{module}.py'
        else:path=OLD/'reader_sources'/f'{module}.py'
        raw=bound(path,expected);ast.parse(raw);save(name,raw)
    name='reader_sources/source_manifest.json'
    save(name,bound(OLD/name,'7e2d3ca78e82c26fddae6a23748453bca47364fcbafa8856aa1add3fc0bcb307'))

def main():
    need(not OUT.exists(),'Prepared packet already exists; do not repeat its source derivation')
    manifest_raw=bound(PACKET/'manifest.json',MANIFEST);manifest=json.loads(manifest_raw)
    operation_raw=bound(PACKET/'operations_derivation.json',OPERATIONS);operation=json.loads(operation_raw)
    need(len(manifest['files'])==233,'Expected exact233 source/evidence bindings')
    sources={row['path']:row['sha256'] for row in manifest['files']}
    need(len(sources)==233,'Duplicate source/evidence binding')
    ops={name:row['child_sha256'] for name,row in operation['deltas'].items()}
    for name,expected in ops.items():bound(PACKET/name,expected)
    dispatch_raw=bound(HERE/'dispatch_preparation/dispatch.json',ACTUAL_DISPATCH);dispatch=json.loads(dispatch_raw)
    need(dispatch['manifest_sha256']==MANIFEST and dispatch['source_review_sha256']==SOURCE_REVIEW,
       'Actual reviewed dispatch disagrees with the frozen packet')
    prep_meta=bound(HERE/'preparation_result/run_metadata.json',PREPARATION_METADATA)
    prep_intake=bound(HERE/'preparation_result/artifact_readback.json',PREPARATION_INTAKE)
    prep_pass=bound(HERE/'preparation_result/preparation_pass.json',PREPARATION_PASS)
    need(dispatch['preparation_receipt_sha256']==sha(prep_pass) and
       dispatch['preparation_intake_sha256']==sha(prep_intake),'Actual preparation binding differs')
    terminal,reader_map=derive_terminal(manifest,sources,ops)
    binder=derive_binder(terminal,manifest,ops,dispatch)
    copy_readers(reader_map,ops,sources)
    save('inputs/manifest.json',manifest_raw)
    save('inputs/operations_derivation.json',operation_raw)
    save('inputs/dispatch.json',dispatch_raw)
    save('inputs/preparation_original_run.json',prep_meta)
    save('inputs/preparation_artifact_readback.json',prep_intake)
    save('inputs/preparation_pass.json',prep_pass)
    save('inputs/source_review.json',bound(HERE/'review/full_packet_attempt_0001/source_review.json',SOURCE_REVIEW))
    save('inputs/inactive_profile_proof_readback.json',bound(PACKET/'inactive_profile_proof_readback.json',PROFILE_READBACK))
    save('inputs/inactive_profile_controls.json',bound(PACKET/'inactive_profile_controls/result.json',PROFILE_CONTROLS))
    save('derive_terminal_reader.py',Path(__file__).read_bytes())
    save('README.md',('''# Original36 profile-support terminal reader preparation

This packet contains inert reader source and an actual-run-bound binder for the distinct36
profile-support constructor. It preserves the corrected completed36-tail archive, query and
candidate checks and adds the separate accepted ProfileWitness1/9 identity and original new-control
result. The expected saved query has24,990,243 clauses and638,502 variables. Unknown, computational
UNSAT and a recorded validated candidate remain different outcomes. No original-DFA theorem or
candidate certificate is claimed here.

The successful original preparation and reviewed dispatch are bound exactly. The sole new native
run is51716457918, source743d8932ba21192f39e7b144edfb29d93678dea9, whose single parent is the original
preparation resultc5abde95d2f938d23dd7e59ab4b9958c79bff218. After independent source review, the binder
requires the two original provider run/commit objects plus the exact completed preparation metadata.
It replaces only five original-run identity constants in the reader. This source preparation does
not invoke the binder, reader, guard, solver, proof, existing control or completed artifact intake.
Root owns the sole actual original-artifact intake and all native activation.

The native budgets remain6,144MiB/1,800s total/1,500s solve/512MiB storage reserve. The existing small
workspace-receipt and /tmp original-intake strategy remains available. No completed artifact was
downloaded or rescanned. The distinct36_profile candidate consumer remains separately pending.
''').encode())
    files=[{'path':name,'bytes':len(raw),'sha256':sha(raw)} for name,raw in sorted(PENDING.items())]
    plan={'schema':'p196-direct36-profile-terminal-reader-source-preparation-v1',
       'status':'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_FIRST_BINDER_INVOCATION',
       'old_packet_commit':OLD_COMMIT,'old_binder_sha256':OLD_BINDER,'old_template_sha256':OLD_TEMPLATE,
       'manifest_sha256':MANIFEST,'source_review_sha256':SOURCE_REVIEW,'actual_dispatch_sha256':ACTUAL_DISPATCH,
       'original_preparation_metadata_sha256':PREPARATION_METADATA,'original_preparation_intake_sha256':PREPARATION_INTAKE,
       'template_sha256':sha(terminal.text.encode()),'binder_sha256':sha(binder.text.encode()),
       'reader_modules':reader_map,'source_files':233,'source_groups':40,
       'expected_query_clauses':24990243,'expected_query_variables':638502,
       'proof_groups':{'incoming_profile':[9,62],'anchored_successor':[4,16],'reachable_cutoff':[4,10],
          'inactive_tail':[2,19],'inactive_profile':[1,9]},
       'profile_controls_sha256':PROFILE_CONTROLS,'profile_readback_sha256':PROFILE_READBACK,
       'actual_native_run_id':ACTUAL_RUN_ID,'actual_native_source_commit':ACTUAL_SOURCE_COMMIT,
       'actual_native_parent_commit':dispatch['expected_parent_commit'],
       'binder_calls':0,'reader_calls':0,'guard_calls':0,'artifact_intakes':0,'query_scans':0,
       'Lean_calls':0,'solver_calls':0,'old_controls_repeated':0,
       'candidate_consumer':'PENDING_DISTINCT36_PROFILE','files':files}
    save('source_preparation.json',enc(plan))
    for name,raw in PENDING.items():
        path=OUT/name;path.parent.mkdir(parents=True,exist_ok=True)
        with path.open('xb') as handle:handle.write(raw)
    actual={p.relative_to(OUT).as_posix():p.read_bytes() for p in OUT.rglob('*') if p.is_file()}
    need(actual==PENDING,'Prepared source readback differs')
    print(json.dumps({'status':plan['status'],'files':len(actual),'template_sha256':plan['template_sha256'],
       'binder_sha256':plan['binder_sha256'],'source_preparation_sha256':sha(PENDING['source_preparation.json']),
       'binder_calls':0,'reader_calls':0,'query_scans':0},sort_keys=True))

if __name__=='__main__':main()
