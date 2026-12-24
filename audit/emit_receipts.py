#!/usr/bin/env python3
"""Emit exact hosted receipts without writing into the candidate repository."""
import hashlib,json,pathlib,subprocess,sys
root=pathlib.Path(sys.argv[1]).resolve()
out=pathlib.Path(sys.argv[2]).resolve()
def git(*args):
    return subprocess.check_output(['git','-C',str(root),*args]).decode().strip()
assert git('rev-parse','HEAD')=='6d65a8afa21ba01341beec96df552d2ea03e02ef'
assert git('rev-parse','HEAD^{tree}')=='5b19d9de6cc96bf49477f04f097fb33ba04c68c8'
subprocess.run(['git','-C',str(root),'diff','--exit-code'],check=True)
subprocess.run(['git','-C',str(root),'diff','--cached','--exit-code'],check=True)
assert not git('ls-files','--others','--exclude-standard')
raw=(out/'independent-final-audit.json').read_bytes()
audit=json.loads(raw)
assert audit['status']=='passed' and not audit['errors']
counts=audit['counts']
assert counts['expected_git_tree']=='5b19d9de6cc96bf49477f04f097fb33ba04c68c8'
assert counts['source_tree_fingerprint']=='900a357424aa070dfcadaa79676408ea0fb8071374af57e0cd33ba909ee16802'
assert (counts['files'],counts['sources'],counts['lean'],counts['groups'],counts['endpoint_registrations'],counts['unique_endpoints'])==(14141,2589,6660,535,11690,11093)
reference_raw=(out/'final-reference-audit.json').read_bytes()
reference=json.loads(reference_raw)
assert not reference['errors'] and not reference['unresolved_literal_paths']
summary={key:reference[key] for key in ['document_count','archived_document_count','reference_count','status_counts']}
summary.update(errors=len(reference['errors']),unresolved_literal_paths=len(reference['unresolved_literal_paths']),report_sha256=hashlib.sha256(reference_raw).hexdigest(),report_bytes=len(reference_raw),log_sha256=hashlib.sha256((out/'final-reference-audit.log').read_bytes()).hexdigest())
compact=dict(audit)
compact.update(candidate_commit='6d65a8afa21ba01341beec96df552d2ea03e02ef',candidate_tree=counts['expected_git_tree'],intended_final_parents=['4caf3a4c0df09ee679f38b08d32ac9ecd78cfc13','3976c6d79ffb355ce8793fdd7adb1d011eb749ef'],full_report_sha256=hashlib.sha256(raw).hexdigest(),full_report_bytes=len(raw),reference_gate=summary)
compact_raw=(json.dumps(compact,sort_keys=True,separators=(',',':'))+'\n').encode()
(out/'independent-final-audit.compact.json').write_bytes(compact_raw)
print('P196_FINAL_REFERENCE_SUMMARY_JSON_BEGIN')
print(json.dumps(summary,sort_keys=True,separators=(',',':')))
print('P196_FINAL_REFERENCE_SUMMARY_JSON_END')
print('P196_FINAL_INDEPENDENT_AUDIT_JSON_BEGIN')
print(compact_raw.decode(),end='')
print('P196_FINAL_INDEPENDENT_AUDIT_JSON_END')
print('P196_FINAL_RECEIPT_HASHES_JSON_BEGIN')
print(json.dumps({'compact_sha256':hashlib.sha256(compact_raw).hexdigest(),'compact_bytes':len(compact_raw),'full_sha256':hashlib.sha256(raw).hexdigest(),'reference_sha256':hashlib.sha256(reference_raw).hexdigest()},sort_keys=True))
print('P196_FINAL_RECEIPT_HASHES_JSON_END')
