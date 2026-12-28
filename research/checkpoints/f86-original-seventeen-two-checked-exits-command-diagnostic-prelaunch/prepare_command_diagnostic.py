#!/usr/bin/env python3
"""DATA-only marker preparation; no Lean or controller invocation."""
from pathlib import Path
import hashlib, json, re

BASE = Path(__file__).resolve().parent
INPUT = Path('/home/agent/uniform-original17-two-checked-exits-review-0001/input')
ROOT153 = Path('/workspace/scratch/root468-original-two-checked-exit-successors-full153')

def binding(data):
    if isinstance(data, str): data = data.encode()
    return dict(bytes=len(data), sha256=hashlib.sha256(data).hexdigest(),
                git_blob_sha1=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest())

def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2)+'\n')

types = json.loads((INPUT/'PUBLIC_TYPES.json').read_text())
source = (INPUT/types['source']['file']).read_bytes()
audit = (INPUT/types['audit']['file']).read_bytes()
assert binding(source)['sha256'] == '15af0cc393dbda4e521bbe4ee06db9d15d1440e7fe9ae15d07f53f7319de37dd'
assert binding(audit)['sha256'] == '3492d49eeb22bec3466e54cabe7d4ad3e8d8345b3131888a2d1a246d3213c3da'
s = source.decode()
declarations = list(re.finditer(r'(?m)^(?:private )?theorem (\w+)', s))
queries = list(re.finditer(r'(?m)^#print axioms [^\n]+\n', s))
assert len(declarations)==4 and len(queries)==1
imports = list(re.finditer(r'(?m)^import [^\n]+\n',s))
events = [(imports[-1].end(), 'after_imports')]
for i, m in enumerate(declarations):
    events.append((m.start(), 'before_'+m.group(1)))
    end = declarations[i+1].start() if i+1<len(declarations) else queries[0].start()
    events.append((end, 'after_'+m.group(1)))
for i,m in enumerate(queries):
    events += [(m.start(),'before_axioms_'+str(i)),(m.end(),'after_axioms_'+str(i))]
events.append((len(s),'source_complete'))
by_position={}
for pos,label in events: by_position.setdefault(pos,[]).append(label)
operations=[]
for pos,labels in sorted(by_position.items()):
    lines=''.join('#eval IO.FS.writeFile "ORIGINAL153_COMMAND_PROGRESS_0001.txt" '+json.dumps(label+'\n')+'\n' for label in labels)
    operations.append(dict(character_offset=pos,byte_offset=len(s[:pos].encode()),
                           original_line=s[:pos].count('\n')+1,labels=labels,inserted=lines))
effective=s
for op in reversed(operations): effective=effective[:op['character_offset']]+op['inserted']+effective[op['character_offset']:]
recovered=effective
for op in operations:
    assert recovered.count(op['inserted'])==1
    recovered=recovered.replace(op['inserted'],'',1)
assert recovered.encode()==source
assert re.findall(r'(?m)^#print axioms [^\n]+',effective)==re.findall(r'(?m)^#print axioms [^\n]+',s)
(BASE/'history/ORIGINAL_3629_SOURCE.lean.txt').write_bytes(source)
(BASE/'history/ORIGINAL_3629_LITERAL_AUDIT.lean.txt').write_bytes(audit)
(BASE/'diagnostic/Original153CommandDiagnostic.lean').write_text(effective)
report=(ROOT153/'target_12/RUN.json').read_bytes()
(BASE/'history/ROOT153_FAILED_RUN.json').write_bytes(report)
(BASE/'history/ROOT153_CURRENT.json').write_bytes((ROOT153/'CURRENT.json').read_bytes())
write_json(BASE/'diagnostic/COMMAND_DIAGNOSTIC_PREPARATION.json',dict(
    schema=1,status='PREPARED_DISABLED_NOT_EXECUTED',candidate='3629bea6544b29515a2b8036f68a59fbde30c65d',
    source=binding(source),literal_audit=binding(audit),effective_source=binding(effective),
    exact_original_after_marker_stripping=True,source_proof_or_type_edits=0,axiom_query_edits=0,
    markers=operations,marker_count=len(events),marker_path='ORIGINAL153_COMMAND_PROGRESS_0001.txt',
    compiler_invocations=0,replay_invocations=0,audit_invocations=0,
    prior_failed_run=binding(report),prior_failure_status_unchanged=True,
    cause='UNESTABLISHED',new_native_authorization=None,
    qualification='Markers localize completed commands only; no inference about the uncompleted command cause is made.'))
write_json(BASE/'history/TASK_TRANSITION.json',dict(
    schema=1,task='p196-f86-original17-upper-four-sixrows-attachment',owner_agent_number=468,
    fence=1,scope_event=13547,authority_kind='EXPLICIT_PARENT_HANDOFF',issued_at=None,expires_at=None,
    next_source_status='SOURCE_ONLY_UNCOMPILED',new_attachment_draft_before_failure_notice=None,
    failed3629_is_not_an_accepted_parent=True,
    checked_recovery_parent='e1ea9bbf6fcddac563b8033528b53dd92394d3ea',
    keep_both_intended_actual51_branches=True,keep_new_six_rows=True,
    caller_binders=17,caller_premises=14,conclusion_implications=5,
    same_witnesses=['a','p','V','W'],require_literal_equivalence_bridge=True,
    native_authorization=False))
print(json.dumps(dict(status='PREPARED_DISABLED',diagnostic=binding(effective),markers=len(events)),indent=2))
