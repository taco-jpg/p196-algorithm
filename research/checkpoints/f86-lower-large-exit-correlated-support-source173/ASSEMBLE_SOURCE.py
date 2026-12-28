from pathlib import Path
import json,shutil,sys
ROOT=Path(__file__).resolve().parent;P=ROOT/'packet'
PARENT=Path('/workspace/scratch/uniform-lower-four-terminal-exclusion-0001/packet')
shutil.copyfile(PARENT/'SOURCE_ASSEMBLY_UTILS.py',ROOT/'SOURCE_ASSEMBLY_UTILS.py')
from SOURCE_ASSEMBLY_UTILS import declaration,fingerprint,literal
GENERIC='same_large_predecessor_double_zero_impossible'
ACTUAL='same_u26_nine_one_fourteen_lower_large_exit_support'
PARENT_NAME='same_u26_nine_one_fourteen_lower_four_exit_interior'
NS='P196.Research.LowerLargeExitSupport'
parent=(PARENT/'LowerFourExitInterior.lean').read_text()
parent_audit=(PARENT/'LowerFourExitInteriorAudit.lean').read_text()
old=json.loads((PARENT/'SOURCE_CONSTRUCTION.json').read_text())
pd=declaration(parent,PARENT_NAME);pa=declaration(parent_audit,'literal_'+PARENT_NAME)
generic=(ROOT/'GENERIC_PROOF.lean.txt').read_text();gd=declaration(generic,GENERIC)
copies=old['copied_private_helpers']['whole_source_span']
header=parent[:parent.index('private theorem row_bit')]
header=header.replace('import LowerLongExitAncestorFilter\n','import LowerFourExitInterior\n',1)
header=header.replace('namespace P196.Research.LowerFourExitInterior','namespace '+NS,1)
header+='open P196.Research.LowerFourExitInterior\n\n'
extra='(41 < j → base = 7 → 2 ≤ Q U L j ∧ Q U L j ≤ 6) ∧\n        (41 < j → base = 8 → 10 ≤ Q U L j ∧ Q U L j ≤ 15)'
extension=old['new_witness_extension']+' ∧\n        '+extra
args=' '.join(pd['args'])
body=(ROOT/'ACTUAL_PROOF.lean.txt').read_text().replace('@PARENT_APPLICATION@','P196.Research.LowerFourExitInterior.'+PARENT_NAME+' '+args)
source=header+copies+generic+'\n\ntheorem '+ACTUAL+pd['telescope']+':\n    ('+pd['conclusion']+') ∧\n    ('+extension+') := by\n'+body
source+='\n#print axioms '+GENERIC+'\n#print axioms '+ACTUAL+'\nend '+NS+'\n'
audit_header=parent_audit[:parent_audit.index('theorem literal_same_terminal_lower_eight_impossible')]
audit_header=audit_header.replace('import LowerFourExitInterior\n','import LowerLargeExitSupport\n',1)+'open '+NS+'\n\n'
audit=audit_header+'theorem literal_'+GENERIC+gd['telescope']+':\n    '+gd['conclusion']+' := by\n  exact '+GENERIC+' '+' '.join(gd['args'])+'\n\n'
audit+='theorem literal_'+ACTUAL+pd['telescope']+':\n    ('+pa['conclusion']+') ∧\n    ('+literal(extension)+') := by\n'
audit+=('  simpa only [Matched, LowerMismatch, UpperMismatch, FourteenNextValues,\n'
 '    FourteenAncestorRows, FourteenFilteredRows, FourteenWrapRows, HighExitBad,\n'
 '    UpperFiveRows, UpperFiveHighProfiles, EightMatchedPorts, UpperTenNextValues,\n'
 '    ElevenZeroProfiles] using ('+ACTUAL+' '+args+')\n\n')
audit+='#print axioms literal_'+GENERIC+'\n#print axioms literal_'+ACTUAL+'\n'
P.mkdir(parents=True,exist_ok=True);(P/'LowerLargeExitSupport.lean').write_text(source);(P/'LowerLargeExitSupportAudit.lean').write_text(audit)
metadata={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','source':fingerprint(source),'audit':fingerprint(audit),
 'actual_arguments':pd['args'],'actual_telescope':pd['telescope'],'generic_arguments':gd['args'],'generic_telescope':gd['telescope'],
 'parent_source_conclusion':pd['conclusion'],'parent_literal_conclusion':pa['conclusion'],'parent_witness_extension':old['new_witness_extension'],
 'new_witness_extension':extension,'new_literal_witness_extension':literal(extension),'new_guarded_consequences':extra,
 'copied_private_helpers':old['copied_private_helpers'],'same_selected_j_base_run':True,'entire_parent_conclusion_retained':True,
 'eight_returned_guards_retained':True,'additional_public_premises':[],'base_zero_retained':True,'interior_lower_mismatch_retained':True,
 'parent_candidate':'8a57e7c6ab51db6cb2649068c3ed318e0368e560','parent_readback':'83ec4e8f509b78c9803fbbb78c18417132bbe71d',
 'parent_genuine_review_pending':True,'native_calls':0,'finite_screening_runs':0,'old_suites_rerun':0,
 'proof_scope':'If the SAME growing predecessor column is at least15, its delayed residue makes the next U at least5. With next lowU0, simultaneous next reflected U/T0 would force nextT both at least10 and below10. The retained long-exit formulas therefore give Qj in2..6 for base7 and10..15 for base8.',
 'complete_logical_dependency_order':old['complete_logical_dependency_order']+['LowerLargeExitSupport'],
 'required_new_compilation_order':[x for x in old['required_new_compilation_order'] if x!='LowerFirstExitCarryPorts']+['LowerLargeExitSupport'],
 'checked_first_exit_reuse':{'commit':'26cbe35a1587687641ae12516133451272af1bc8','readback':'4ce2aea67347e47c7d698ea445b0b61c1b7fa018','module':'LowerFirstExitCarryPorts','object_bytes':4019816,'object_sha256':'1e7f8cfea5f71de830edcc2e9a101b7aefb46820cba5f476a537ee85cb99bcd7','repeat_stages':0},
 'global_admission':False,'P196':'UNDECIDED'}
(P/'SOURCE_CONSTRUCTION.json').write_text(json.dumps(metadata,indent=2)+'\n')
print(json.dumps({'source':metadata['source'],'audit':metadata['audit'],'actual_arity':len(pd['args']),'generic_arity':len(gd['args']),'native_calls':0}))
