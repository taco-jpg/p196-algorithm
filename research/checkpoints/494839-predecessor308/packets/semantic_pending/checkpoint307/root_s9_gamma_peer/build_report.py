from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/494839441414')
OUT = Path(__file__).resolve().parent

def pin(path):
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data),
            'git_blob': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'sha256': hashlib.sha256(data).hexdigest()}

def write(name, value):
    path = OUT / name
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False)+'\n')
    return pin(path)

subject_paths = [
    'root_pending/checkpoint307/source/P196/W20ScalarT240/Terminal55SevenNineForwardAlgebra.lean',
    'root_pending/checkpoint307/repairs/s9_forward_scalar_helpers/source/P196/W20ScalarT240/Terminal55SevenNineForwardActual.lean',
]
expected = ['01cb2aa77794f977f8441005e5bdfe7ef7f7c5f0', '4df51f27333be0e56dc352bb4304a987d14726dc']
subjects = [pin(ROOT/p) for p in subject_paths]
assert [p['git_blob'] for p in subjects] == expected
parents = [pin(ROOT/p) for p in [
    'root_pending/checkpoint307/source/P196/W20ScalarT240/Terminal55SevenForwardJoinActual.lean',
    'root_pending/checkpoint306/source/P196/W20ScalarT240/Terminal57FiveHighSixthForwardActual.lean',
    'runtime_pending/phase55_seven_seventh/source/P196/W20ScalarT240/Terminal55SevenSeventhActual.lean',
    'runtime_pending/phase55_seven_sixth/source/P196/W20ScalarT240/Terminal55SevenSixthActual.lean',
    'runtime_pending/moving56_seventh_nine_zero_repair/source/P196/W20ScalarT240/Terminal55SevenNineAlgebra.lean',
    'runtime_pending/moving56_seventh_nine/source/P196/W20ScalarT240/Terminal55SevenNineActual.lean',
]]
evidence = []
for name in ['phase55_seven_nine_forward_algebra_first',
             'phase55_seven_nine_forward_actual_first',
             'phase55_seven_nine_forward_actual_scalar_helpers']:
    directory = ROOT/'root_pending/checkpoint307/native'/name
    receipt = json.loads((directory/'RECEIPT.json').read_text())
    stdout = (directory/'STDOUT.txt').read_text()
    audits = re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)", stdout)
    evidence.append({'directory': str(directory), 'receipt': pin(directory/'RECEIPT.json'),
                     'stdout': pin(directory/'STDOUT.txt'), 'stderr': pin(directory/'STDERR.txt'),
                     'status': receipt['status'], 'source_git_blob': receipt['source_git_blob'],
                     'exit_code': receipt['exit_code'], 'elapsed_seconds': receipt['elapsed_seconds'],
                     'observed_full_stdout_audits': len(audits),
                     'receipt_driver_audit_count': receipt['axiom_prints'],
                     'audit_selectors': audits,
                     'clean_observed_audits': 'sorryAx' not in stdout and 'error:' not in stdout})
assert [e['observed_full_stdout_audits'] for e in evidence] == [8, 0, 4]
assert evidence[0]['source_git_blob'] == expected[0]
assert evidence[2]['source_git_blob'] == expected[1]
assert evidence[0]['status'] == evidence[2]['status'] == 'PASS'
assert evidence[1]['exit_code'] == -9

checks = [
 ('original_caller', 'All four public Actual endpoints retain the same caps/rows/base caller, phase57 third5 and fourth13/17. The nine hypothesis is actual phase56 index6.'),
 ('prior_retention', 'ActualProfile retains the complete accepted Terminal55SevenForwardJoin.ActualProfile, including its incoming profile and full existential forward witness.'),
 ('source_index', 'source_index consumes the accepted source_nine implication with z/r <= 18 and a <= 1. Its Fin3 index represents r=4/9/14 without an added caller premise.'),
 ('source_alpha', 'The source_alpha equality refers to actual phase55 cut7 through p.alpha_cut, separately from prior phase55 cut6.'),
 ('source_u', 'The u56 substitution uses the same source55 seventh and actual cut7, then p.cut55_link identifies the prior actual55 cut6. It does not choose a fresh cut.'),
 ('nine_cut', 'The private scalar helper uses s=9, beta<=1 and (s+beta)/10=b to derive b=beta. These are the retained actual56 cut6/cut7 link.'),
 ('source_x', 'The phase57 fifth equation rewrites only the retained p.fifth_val, the proven b=beta and source_u.'),
 ('source_k', 'The phase57 sixth equation uses p.k_eq with the same phase56 seventh9 and actual56 cut7 beta.'),
 ('incoming_gate', 'IncomingBounds is discharged by p.cut57_link with actual gamma=H57cut6. It equals the existing actual57 cut5 inlet in p.prior.prior.bounds.'),
 ('four_physical_ports', 'Compatible is a direct projection of ordinary, dual, high_dead and low_dead from accepted NinePorts. All actual55/56/57 indices are preserved by the named field rewrites.'),
 ('forward_source_digits', 'F.wval/F.xval/F.yval identify w,x,t with the same actual phase57 fourth/fifth/sixth used by the incoming profile.'),
 ('gamma_identity', 'hf : f=gamma is Fin.ext (F.acut.trans p.gamma_cut.symm). Both sides are exactly H57cut6 on the same rows/base.'),
 ('other_inlets', 'The separate forward witnesses g and h remain actual H58cut6 and H59cut6 through F.bcut/F.ccut; neither is replaced by gamma or beta.'),
 ('whole_row59_identity', 'row_eq unfolds the two exact phase57/58 row definitions and rewrites hw/hx/ht/hf. It identifies complete six-cell row59 values before any projected future gate is used.'),
 ('future_quotient', 'F.pair and F.future are rewritten by the same whole row59 identity. Their quotient retains row59 index5 plus the separate actual59 cut6 witness h.'),
 ('finite_scope', 'The new finite implication retains independent beta/gamma/b/c Fin2 inputs, explicit v=3/7, actual-derived IncomingBounds, physical ports and both accepted future gates. No numerical evaluation was repeated.'),
 ('selected_output', 'The output selects actual phase56 fifth/sixth and actual phase56 cut7/phase57 cut6. The stored full prior remains available with the selection.'),
 ('exclusion_scope', 'The (v,u,s)=(7,9,9) exclusion retains the original phase57 third5/fourth13-or17 caller. It does not claim a global caps contradiction.'),
 ('native_history', 'The accepted 01cb/4df51 originals are separate from this source review. Rejected 761c remains exit-9 with empty logs and no object or declaration attribution. The historical Pure driver count7 is unchanged; full stdout has8 audits.'),
]
report = {'schema':'P196_BOUNDED_SEMANTIC_PEER_V1', 'reviewer':'semantic_review',
          'status':'CLOSED_NO_AMENDMENT', 'scope':'S9 incoming/forward SAME-row gamma and caller join',
          'subjects':subjects, 'retained_called_sources':parents,
          'checks':[{'id':i,'status':'PASS','finding':f} for i,f in checks],
          'check_count':len(checks), 'defect_count':0, 'native_evidence_read_only':evidence,
          'performed':{'source_read':True,'native_receipts_read':True,'compiler_invocations':0,
                       'numerical_evaluations':0,'source_mutations':0,'raw_object_reads_or_exports':0},
          'limits':'Bounded independent source/caller review. Existing Root kernel results establish the finite implications. No new acceptance gate or whole-cap verdict.'}
report_pin = write('REVIEW.json', report)
handoff_pin = write('HANDOFF.json', {'schema':'P196_BOUNDED_PEER_HANDOFF_V1',
    'status':'CLOSED_NO_AMENDMENT','review':report_pin,'subjects':subjects,
    'checks':len(checks),'defects':0,'native_owner':'root','new_native_gate':False})
files = [pin(OUT/'build_report.py'), report_pin, handoff_pin]
index_pin = write('INDEX.json', {'schema':'P196_EXACT_FILE_INDEX_V1','files':files})
print(json.dumps({'report':report_pin,'handoff':handoff_pin,'index':index_pin,'checks':len(checks),'defects':0}))
