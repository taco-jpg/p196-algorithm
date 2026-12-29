from pathlib import Path
import re, json, hashlib

ROOT = Path(__file__).parent
REF = ROOT / 'reference'
DRAFT = ROOT / 'draft'
MODULE = 'OneEightLow111OneFourReturnReduction'
OLD = 'same_low111_one_q_four_finite_odd_return'
NEW = 'same_low111_one_q_four_same_witness_reduction'

def pin(text):
    b = text.encode()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def decl(text, name):
    m = re.search(r'(?m)^(?:private )?(?:theorem|def) '+re.escape(name)+r'\b', text)
    assert m, name
    end = re.search(r'(?m)^(?:private )?(?:theorem|def|abbrev) |^#(?:check|print)', text[m.end():])
    b = len(text) if end is None else m.end()+end.start()
    return text[m.start():b].rstrip()+'\n'

upper = (REF/'OneEightLow111FourteenUpperReturn.lean').read_text()
nine = (REF/'NineZeroLowFutureTransition.lean').read_text()
copies = []
copy_records = []
for name in ['row_bit','row_high','row_low','row_ng','room_after_nonhead','low100_high011_bounded_nine']:
    body = decl(upper,name)
    copies.append(body)
    copy_records.append({'name':name,'from':'reference/OneEightLow111FourteenUpperReturn.lean',
                         'body':body,'binding':pin(body),'new_mathematical_result':False})
body = decl(nine,'row_grow')
copies.insert(4, body)
copy_records.append({'name':'row_grow','from':'reference/NineZeroLowFutureTransition.lean',
                     'body':body,'binding':pin(body),'new_mathematical_result':False})

parent = (REF/'OneEightLow111OneFourOddReturn.lean').read_text()
a = parent.index('theorem '+OLD)
b = parent.index(' :\n', a)
old_header = parent[a:b+2]
new_header = old_header.replace('theorem '+OLD,'theorem '+NEW,1)
public = (ROOT/'PUBLIC_PROOF.lean.part').read_text()
assert public.count('__EXACT_OLD26_HEADER__') == 1
public = public.replace('__EXACT_OLD26_HEADER__', new_header)
marker = '\n#check '+NEW+'\n'
assert public.count(marker) == 1
public = public.replace(marker, '\n'+(ROOT/'RETURN_STEP_PROOF.lean.part').read_text()+marker)
public = public.replace('end P196.Research.'+MODULE,
    '#check same_q4_five_existing_return_step\n#print axioms same_q4_five_existing_return_step\nend P196.Research.'+MODULE)
prefix = '''import OneEightLow111OneFourOddReturn
import OneEightLow111UpperCanonicalFilter
import NormalSixteenSixRowsFutureCut

namespace P196.Research.OneEightLow111OneFourReturnReduction
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenFullPhase
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ActualAncestorPhaseClosure
open P196.Research.OneEightLow111Corridor
open P196.Research.HeadTenTransientPositiveReturn
open P196.Research.HeadTenTransientReflectedCarries
open P196.Research.OneEightLow111OneUpperEntry
open P196.Research.OneEightLow111OneFourOddReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''
source = prefix + '\n'.join(copies) + '\n'
for name in ['FUTURE_PROOFS.lean.part','ENDPOINT_PROOFS.lean.part','REFINEMENT_PROOF.lean.part']:
    source += (ROOT/name).read_text()+'\n'
source += public
(DRAFT/(MODULE+'.lean')).write_text(source)

parent_audit = (REF/'OneEightLow111OneFourOddReturnAudit.lean').read_text()
la = parent_audit.index('theorem literal_'+OLD)
lb = parent_audit.index(' :\n',la)
lc = parent_audit.index(' := by',lb)
literal_header = parent_audit[la:lb+2].replace('literal_'+OLD,'literal_'+NEW,1)
literal_parent = parent_audit[lb+3:lc].strip()
assert literal_parent.count('∃ finish base,') == 1
guard, witness = literal_parent.split('→',1)
guard, witness = guard.strip(), witness.strip()

profile_decl = decl(source,'Q4ReturnProfiles')
profile_body = profile_decl.split(' :=\n',1)[1]
lines = profile_body.splitlines()
lets = []
while lines and lines[0].lstrip().startswith('let '):
    line = lines.pop(0).strip()
    name, value = line[4:].split(' := ',1)
    for old,value_old in lets:
        value = re.sub(r'\b'+re.escape(old)+r'\b', lambda _: '('+value_old+')', value)
    lets.append((name,value))
profile_literal = '\n'.join(lines).strip()
for name,value in lets:
    profile_literal = re.sub(r'\b'+re.escape(name)+r'\b', lambda _: '('+value+')', profile_literal)
profile_at_i = re.sub(r'\bk\b','(i+2)',profile_literal)
literal_result = '('+literal_parent+') ∧\n    ('+guard+' →\n      '+witness+' ∧\n      ('+profile_at_i+'))'

audit = '''import OneEightLow111OneFourReturnReduction
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneEightLow111OneFourReturnReduction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

'''
audit += literal_header+'\n    '+literal_result+' := by\n'
audit += '  exact '+NEW+' P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hFuture hExit hOne hHigh\n\n'
audit += '#check literal_'+NEW+'\n#print axioms literal_'+NEW+'\n\n'
bridge = 'same_q4_delayed_five_future_frame'
bridge_decl = decl(source,bridge)
bridge_header = bridge_decl.split(' := by',1)[0]
bridge_binders = bridge_header.split(' :\n',1)[0].replace('theorem '+bridge,'theorem literal_'+bridge,1)
assert bridge_binders.count('(profiles : Q4ReturnProfiles P U W L k finish base)') == 1
bridge_binders = bridge_binders.replace('(profiles : Q4ReturnProfiles P U W L k finish base)',
    '(profiles : '+profile_literal+')')
q = '(nextColumns (nextColumns (nextColumns U L) L) L)'
B = '(nextColumns '+q+' L)'
C = '(nextColumns '+B+' (L+1))'
frame_literal = '\n    '+q+' (finish+1)=9 ∧ carry '+q+' (finish+1)=0 ∧\n    carry '+q+' (L-(finish+1))=1 ∧ '+B+' (finish+1)=9 ∧\n    carry '+B+' (finish+1)=1 ∧ carry '+C+' (finish+1)=0'
audit += bridge_binders+' :'+frame_literal+' := by\n'
audit += '  exact '+bridge+' P U W L k finish base profiles delayed five\n\n'
audit += '#check literal_'+bridge+'\n#print axioms literal_'+bridge+'\n'
step_name = 'same_q4_five_existing_return_step'
step_decl = decl(source, step_name)
step_header = step_decl.split(' := by',1)[0]
step_binders = step_header.split(' :\n',1)[0].replace('theorem '+step_name,'theorem literal_'+step_name,1)
assert step_binders.count('(profiles : Q4ReturnProfiles P U W L k finish base)') == 1
step_binders = step_binders.replace('(profiles : Q4ReturnProfiles P U W L k finish base)',
    '(profiles : '+profile_literal+')')
old_arrival_header = (REF/'UpperFourLowZeroSuccessor_LITERAL_HEADER.lean.txt').read_text()
old_arrival = old_arrival_header.split(' :\n',1)[1].rsplit(' := by',1)[0].strip()
arrival_alpha = re.sub(r'\bbase\b','nextBase',old_arrival)
arrival_at_next = re.sub(r'\bk\b','(finish+1)',arrival_alpha)
next_frame_literal = frame_literal.strip().replace('(finish+1)','(finish+2)')
audit += '\n'+step_binders+' :\n    '+arrival_at_next+' ∧\n    ('+q+' (finish+2)=9 →\n      ('+next_frame_literal+')) := by\n'
audit += '  exact '+step_name+' P U W L k finish base hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall profiles five\n\n'
audit += '#check literal_'+step_name+'\n#print axioms literal_'+step_name+'\n'
(DRAFT/(MODULE+'Audit.lean')).write_text(audit)

record = {'status':'SOURCE_ONLY_UNCOMPILED','source':pin(source),'audit':pin(audit),
 'old26_header_exact_before_name':old_header,'current_header':new_header,
 'header_inverse':new_header.replace('theorem '+NEW,'theorem '+OLD,1)==old_header,
 'complete_literal_parent':literal_parent,'literal_profile':profile_literal,
 'existing_arrival_literal_before':old_arrival,'existing_arrival_literal_after_alpha':arrival_alpha,
 'existing_arrival_literal_at_next':arrival_at_next,
 'copied_private_declarations':copy_records,'native_runs':0,'old_suites_repeated':0,
 'proof_tests_performed':False}
(ROOT/'SOURCE_ASSEMBLY.json').write_text(json.dumps(record,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'source':record['source'],'audit':record['audit'],'header_inverse':record['header_inverse'],
 'exact_private_copies':len(copies),'native_runs':0}))
