from pathlib import Path
import json,re,shutil
ROOT=Path(__file__).resolve().parent;P=ROOT/'packet'
PARENT=Path('/workspace/scratch/uniform-lower-large-exit-support-0001/packet')
shutil.copyfile(PARENT/'SOURCE_ASSEMBLY_UTILS.py',ROOT/'SOURCE_ASSEMBLY_UTILS.py')
from SOURCE_ASSEMBLY_UTILS import declaration,fingerprint,literal
GENERIC='same_four_zero_matched_five_successor'
ACTUAL='same_u26_nine_one_fourteen_lower_four_return_successor'
PARENT_NAME='same_u26_nine_one_fourteen_lower_large_exit_support'
NS='P196.Research.LowerFourReturnSuccessor'
parent=(PARENT/'LowerLargeExitSupport.lean').read_text()
parent_audit=(PARENT/'LowerLargeExitSupportAudit.lean').read_text()
old=json.loads((PARENT/'SOURCE_CONSTRUCTION.json').read_text())
pd=declaration(parent,PARENT_NAME);pa=declaration(parent_audit,'literal_'+PARENT_NAME)
generic=(ROOT/'GENERIC_PROOF.lean.txt').read_text();gd=declaration(generic,GENERIC)
copies=old['copied_private_helpers']['whole_source_span']
header=parent[:parent.index('private theorem row_bit')]
header=header.replace('import LowerFourExitInterior\n','import LowerLargeExitSupport\n',1)
header=header.replace('namespace P196.Research.LowerLargeExitSupport','namespace '+NS,1)
header+='open P196.Research.LowerLargeExitSupport\n\n'
shifted=gd['conclusion'].replace('i + 2','j + 3').replace('i + 1','j + 2')
shifted=re.sub(r'\bi\b','(j + 1)',shifted)
extra='(41 < j → base = 4 → U (j + 1) = 4 →\n    ('+shifted+'))'
extension=old['new_witness_extension']+' ∧\n        '+extra
args=' '.join(pd['args'])
body=(ROOT/'ACTUAL_PROOF.lean.txt').read_text().replace('@PARENT_APPLICATION@','P196.Research.LowerLargeExitSupport.'+PARENT_NAME+' '+args)
source=header+copies+generic+'\n\ntheorem '+ACTUAL+pd['telescope']+':\n    ('+pd['conclusion']+') ∧\n    ('+extension+') := by\n'+body
source+='\n#print axioms '+GENERIC+'\n#print axioms '+ACTUAL+'\nend '+NS+'\n'
audit_header=parent_audit[:parent_audit.index('theorem literal_same_large_predecessor_double_zero_impossible')]
audit_header=audit_header.replace('import LowerLargeExitSupport\n','import LowerFourReturnSuccessor\n',1)+'open '+NS+'\n\n'
audit=audit_header+'theorem literal_'+GENERIC+literal(gd['telescope'])+':\n    '+literal(gd['conclusion'])+' := by\n'
audit+='  simpa only [Matched, LowerMismatch] using ('+GENERIC+' '+' '.join(gd['args'])+')\n\n'
audit+='theorem literal_'+ACTUAL+pd['telescope']+':\n    ('+pa['conclusion']+') ∧\n    ('+literal(extension)+') := by\n'
audit+=('  simpa only [Matched, LowerMismatch, UpperMismatch, FourteenNextValues,\n'
 '    FourteenAncestorRows, FourteenFilteredRows, FourteenWrapRows, HighExitBad,\n'
 '    UpperFiveRows, UpperFiveHighProfiles, EightMatchedPorts, UpperTenNextValues,\n'
 '    ElevenZeroProfiles] using ('+ACTUAL+' '+args+')\n\n')
audit+='#print axioms literal_'+GENERIC+'\n#print axioms literal_'+ACTUAL+'\n'
P.mkdir(parents=True,exist_ok=True)
(P/'LowerFourReturnSuccessor.lean').write_text(source)
(P/'LowerFourReturnSuccessorAudit.lean').write_text(audit)
metadata={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','source':fingerprint(source),'audit':fingerprint(audit),
 'actual_arguments':pd['args'],'actual_telescope':pd['telescope'],'generic_arguments':gd['args'],'generic_telescope':gd['telescope'],
 'generic_literal_telescope':literal(gd['telescope']),'generic_conclusion':gd['conclusion'],'generic_literal_conclusion':literal(gd['conclusion']),
 'parent_source_conclusion':pd['conclusion'],'parent_literal_conclusion':pa['conclusion'],'parent_witness_extension':old['new_witness_extension'],
 'new_witness_extension':extension,'new_literal_witness_extension':literal(extension),'new_guarded_consequence':extra,
 'generic_instantiation_at_j_plus_one':shifted,'copied_private_helpers':old['copied_private_helpers'],
 'same_selected_j_base_run':True,'entire_parent_conclusion_retained':True,'eight_returned_guards_retained':True,
 'additional_public_premises':[],'base_zero_retained':True,'interior_lower_mismatch_retained':True,
 'new_lower_u14_branch_terminal_room_not_asserted':True,
 'parent_candidate':'dc031ab2200af28ef466bf22e66757e3e27b4791','parent_readback':'1adf03d16762f8b0f7a3d6cb1bd0d7588b74604a',
 'parent_genuine_review':'e9f82db76168bdbf7f658610c264cde9b19ffcc7','parent_genuine_readback':'c3a50e9f9fe8f8ac9357145c4132b92cb350e073',
 'ancestor_failed_native':'436a37b74dd05ede0d3ec6649caedad14baf05e8','ancestor_current_repair':'52042a889d0adf5d7d2955828878dc9db5690e4d',
 'ancestor_current_repair_readback':'8c8aa407d31bbdc3551bf6a752c6858ccff80f40','ancestor_current_repair_uncompiled':True,
 'native_calls':0,'old_suites_rerun':0,'accepted_parent_stage_repeats':0,
 'required_new_compilation_order':['LowerLongExitAncestorFilter','LowerFourExitInterior','LowerLargeExitSupport','LowerFourReturnSuccessor'],
 'complete_logical_dependency_order':old['complete_logical_dependency_order']+['LowerFourReturnSuccessor'],
 'lower_full_history_lower_bound_seconds':'832.00232754599588','lower_comparable_native_seconds':'564.53848449399588',
 'historical_first_wrapper_overhead':'UNKNOWN','global_admission':False,'P196':'UNDECIDED'}
(P/'SOURCE_CONSTRUCTION.json').write_text(json.dumps(metadata,indent=2)+'\n')
print(json.dumps({'source':metadata['source'],'audit':metadata['audit'],'actual_arity':len(pd['args']),'generic_arity':len(gd['args']),'native_calls':0}))
