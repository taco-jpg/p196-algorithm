import hashlib, json, pathlib, re

B=pathlib.Path(__file__).resolve().parent
def fp(p):
    d=pathlib.Path(p).read_bytes()
    return {'bytes':len(d),'sha256':hashlib.sha256(d).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest(),'mode':'100644'}
report=json.loads((B/'LEAN_VERIFICATION.json').read_text())
assert report['status']=='RUNNING' and len(report['stages'])==3
assert [s['stage'] for s in report['stages']]==['compile','official_replay','imported_audit']
assert report['source']==fp(B/'MiddlePredecessorScalarIsolated.lean')
assert report['audit']==fp(B/'MiddlePredecessorScalarIsolatedAudit.lean')
assert report['object']==fp(B/'MiddlePredecessorScalarIsolated.olean')
for s in report['stages']:
    assert s['returncode']==0 and not s['timed_out']
    assert fp(B/s['log'])['sha256']==s['log_sha256'] and fp(B/s['resource_receipt_file'])==s['resource_receipt']
    assert s['object']==report['object']
assert (B/'official_replay.log').read_bytes()==b''
axioms=set()
for name,decl in [('compile.log','P196.Research.MiddlePredecessorScalarIsolated.checked_middle_predecessor_scalar'),('imported_audit.log','P196.Research.MiddlePredecessorScalarIsolatedAudit.literal')]:
    data=(B/name).read_text()
    pattern="'"+re.escape(decl)+r"' depends on axioms: \[([A-Za-z0-9_.,\s]+)\]\n"
    match=re.fullmatch(pattern,data)
    assert match is not None and 'sorryAx' not in data
    found={s.strip() for s in match.group(1).split(',') if s.strip()}
    assert found<={'propext','Classical.choice','Quot.sound'}
    axioms|=found
qualification={'kind':'POSTPROCESSOR_LOG_LINE_WRAPPING_SELECTOR_CORRECTION','original_driver':fp(B/'verify_new_component.py'),'original_report':fp(B/'LEAN_VERIFICATION.json'),'failure':'Original final selector required one line; actual valid Lean axiom print wraps the two-name list over two lines.','source_changed':False,'audit_changed':False,'object_changed':False,'stages_repeated':0,'whole_logs_revalidated':3,'finalizer':fp(__file__)}
report['status']='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'
report['axioms']=sorted(axioms);report['postprocessor_qualification']=qualification
with (B/'LEAN_VERIFICATION_COMPLETED.json').open('x') as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'object':report['object'],'axioms':report['axioms'],'stages_repeated':0}))
