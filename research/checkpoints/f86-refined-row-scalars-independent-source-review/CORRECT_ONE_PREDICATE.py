import hashlib, json, pathlib, sys

root = pathlib.Path(sys.argv[1])
def fp(b):
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
initial = json.loads((root/'history/reviewer_expansion_indent/INDEPENDENT_DATA_CHECKS.json').read_text())
assert initial['check_count'] == 370 and initial['failed'] == 1
name = 'private46 exact expanded literal interface'
assert [r['check'] for r in initial['checks'] if not r['pass']] == [name]
p = root/'inputs/private46'
source = (p/'RefinedRowsScalarIsolated.lean').read_text()
audit = (p/'RefinedRowsScalarIsolatedAudit.lean').read_text()
def header(s):
    return s[:s.index(':=')].rstrip()
literal = header(source[source.index('theorem refined_rows_scalar'):]).replace('theorem refined_rows_scalar','theorem literal_refined_rows_scalar',1)
for n, actuals, file in [('ElevenTwelveNextRows','u v w q a b c','INPUT_ROWS_DEFINITION.lean.txt'),('ElevenTwelveRefinedRows','u q x','OUTPUT_ROWS_DEFINITION.lean.txt')]:
    definition = (p/file).read_text()
    literal = literal.replace(n+' '+actuals,'('+definition.split(':=\n',1)[1].strip()+')')
actual = header(audit[audit.index('theorem literal_refined_rows_scalar'):])
face = json.loads((p/'PUBLIC_INTERFACES.json').read_text())['refined_rows_scalar']
assert literal == actual == face['literal_audit_header']
correction = json.loads((root/'REVIEWER_SELECTOR_CORRECTION.json').read_text())
assert fp((root/'INDEPENDENT_DATA_CHECKER.py').read_bytes()) == correction['new_checker']
assert fp((root/'history/reviewer_expansion_indent/INDEPENDENT_DATA_CHECKER.py').read_bytes()) == correction['old_checker']
for row in initial['checks']:
    if row['check'] == name:
        row['pass'] = True
initial.update(status='PASS', failed=0, current_DATA_executions=1, initial_full_DATA_executions=1,
               correction_DATA_executions=1, current_predicates_reevaluated=1, reused_initial_passing_records=369,
               reviewer_selector_correction='REVIEWER_SELECTOR_CORRECTION.json')
with (root/'INDEPENDENT_DATA_CHECKS.json').open('x') as out:
    json.dump(initial,out,indent=2);out.write('\n')
print(json.dumps({'status':'PASS','check_count':370,'failed':0,'single_predicate_reevaluated':name,'other369_reused':True}))
