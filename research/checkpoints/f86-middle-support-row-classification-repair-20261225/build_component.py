import hashlib, json, pathlib, re

root = pathlib.Path(__file__).resolve().parent
original_path = pathlib.Path('/workspace/scratch/cap-middle-declaration-progress-0001/packet/history/R98_FAILED_SOURCE.lean.txt')
original = original_path.read_text()
start = original.index('private theorem middle_row_support\n')
end = original.index('private theorem thirteen_six_scalar\n', start)
before = original[start:end]
header = before[:before.index(':= by')]
definition_start = original.index('def TwentiethMiddleRows ')
definition_end = original.index('\nprivate theorem first_eight_coordinates', definition_start)
definition = original[definition_start:definition_end].rstrip() + '\n'
proof = ''':= by
  have hx : x = 11 ∨ x = 12 ∨ x = 13 := by
    clear ha hb hc hv hw hq h19 hF16 hF17 hNotAB hNotZero
    omega
  have hA : a = 0 ∨ a = 1 := by
    clear hxlo hxhi hb hc hv hw hq h19 hF16 hF17 hNotAB hNotZero hx
    omega
  have hB : b = 0 ∨ b = 1 := by
    clear hxlo hxhi ha hc hv hw hq h19 hF16 hF17 hNotAB hNotZero hx hA
    omega
  have hC : c = 0 ∨ c = 1 := by
    clear hxlo hxhi ha hb hv hw hq h19 hF16 hF17 hNotAB hNotZero hx hA hB
    omega
  rcases hx with rfl | rfl | rfl <;>
    rcases hA with rfl | rfl <;>
    rcases hB with rfl | rfl <;>
    rcases hC with rfl | rfl <;>
    subst v w q q19 <;>
    simp_all [TwentiethMiddleRows]


'''
after = header + proof
arguments = 'x q19 v w q a b c hxlo hxhi ha hb hc hv hw hq h19 hF16 hF17 hNotAB hNotZero'
wrapper = header.replace('private theorem middle_row_support', 'theorem checked_middle_row_support') + ':=\n  middle_row_support ' + arguments + '\n'
source = '''import Lean.Elab.Tactic.Omega

namespace P196.Research.MiddleRowSupportIsolated
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

''' + definition + '\n' + after + wrapper + '\n#print axioms checked_middle_row_support\nend P196.Research.MiddleRowSupportIsolated\n'
row_body = definition.split(':=\n', 1)[1].strip()
mapping = {'u20':'x', 'q19':'q19', 'q20':'q', 'cu':'a', 'ct':'b', 'cr':'c'}
row_body = re.sub(r'\b(?:u20|q19|q20|cu|ct|cr)\b', lambda m: mapping[m.group()], row_body)
audit_header = header.replace('private theorem middle_row_support', 'theorem literal').replace('TwentiethMiddleRows x q19 q a b c', '(' + row_body + ')')
audit = '''import MiddleRowSupportIsolated

namespace P196.Research.MiddleRowSupportIsolatedAudit
open P196.Research.MiddleRowSupportIsolated
set_option autoImplicit false
set_option Elab.async false

''' + audit_header + ':=\n  checked_middle_row_support ' + arguments + '\n#print axioms literal\nend P196.Research.MiddleRowSupportIsolatedAudit\n'

def binding(data):
    b = data.encode() if isinstance(data,str) else data
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}

assert binding(before)['sha256'] == '21ed9ae6d6df1036abe1b7f9609ca7a43cecd20448f9d7f4dc313015920f6b69'
assert after[:after.index(':= by')] == header
assert 'TwentiethMiddleRows ' not in audit
for name,text in {'MiddleRowSupportIsolated.lean':source,'MiddleRowSupportIsolatedAudit.lean':audit,'ORIGINAL_DECLARATION.lean.txt':before,'REPAIRED_DECLARATION.lean.txt':after,'EXACT_ROW_DEFINITION.lean.txt':definition}.items():
    with (root/name).open('x') as f: f.write(text)
diagnostic = pathlib.Path('/workspace/scratch/root64-middle-local-diagnostic102/progress/RUN.json').read_text()
with (root/'OBSERVED_LOCAL_DIAGNOSTIC_RUN.json').open('x') as f: f.write(diagnostic)
record = {'schema':1,'status':'NEW_ISOLATED_COMPONENT_UNEXECUTED','original_full_source':{'path':str(original_path),**binding(original)},'original_declaration':binding(before),'replacement_declaration':binding(after),'header_unchanged':True,'row_definition_unchanged':True,'source':binding(source),'expanded_literal_audit':binding(audit),'observed_diagnostic':binding(diagnostic),'scope':'Exact declaration 46, with only proof-body changes. Full original consumer remains uncompiled; no full source has been changed.','diagnostic_qualification':'Local SIGKILL occurred with BEGIN 46 present and BEGIN 47 absent; external kill cause and the R98 failing declaration are not established.','proof_change':'Four finite-bound proofs discard unrelated remainder/division and conditional facts. Existing finite case split substitutes all determined scalar variables before closed simplification. No separate scalar enumeration is run.','full_source_changed':False,'old_scalar_or_native_reruns':0}
with (root/'PREEXECUTION_BINDINGS.json').open('x') as f: f.write(json.dumps(record,indent=2)+'\n')
driver=pathlib.Path('/workspace/scratch/cap-middle-future-scalar-repair-0002/verify_new_component.py').read_text()
driver=driver.replace("module='MiddleFutureScalarIsolated'", "module='MiddleRowSupportIsolated'")
driver=driver.replace('P196.Research.MiddleFutureScalarIsolated.middle_future_scalar','P196.Research.MiddleRowSupportIsolated.checked_middle_row_support')
driver=driver.replace('P196.Research.MiddleFutureScalarIsolatedAudit.literal','P196.Research.MiddleRowSupportIsolatedAudit.literal')
with (root/'verify_new_component.py').open('x') as f: f.write(driver)
print(json.dumps(record,indent=2))
