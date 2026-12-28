from pathlib import Path
import hashlib,json,shutil
R=Path(__file__).resolve().parent;P=R/'packet'
PARENT=Path('/workspace/scratch/uniform-lower-large-exit-support-0001')
REPAIR=Path('/workspace/scratch/uniform-lower-ancestor-filter-scalar-repair174')
FAILED=Path('/workspace/scratch/uniform-lower-ancestor-filter-first-failure174')
PHASE=Path('/workspace/scratch/root468-original-two-checked-exit-successors-full153/supplier_evidence/two_exit_increment/ActualAncestorPhaseClosure')
from SOURCE_ASSEMBLY_UTILS import fingerprint
references={
 'PARENT_SOURCE.lean':PARENT/'packet/LowerLargeExitSupport.lean',
 'PARENT_LITERAL_AUDIT.lean':PARENT/'packet/LowerLargeExitSupportAudit.lean',
 'PARENT_SOURCE_CONSTRUCTION.json':PARENT/'packet/SOURCE_CONSTRUCTION.json',
 'PARENT_READBACK.json':PARENT/'readback/SOURCE_READBACK.json',
 'PARENT_HANDOFF.json':PARENT/'readback/FINAL_HANDOFF.json',
 'CURRENT_ANCESTOR_REPAIR_HANDOFF.json':REPAIR/'readback/FINAL_HANDOFF.json',
 'CURRENT_ANCESTOR_REPAIR_READBACK.json':REPAIR/'readback/SOURCE_READBACK.json',
 'FAILED_ANCESTOR_CURRENT_SCOPE.json':FAILED/'packet/CURRENT_RESULT_SCOPE.json',
 'CHECKED_PHASE_SOURCE.lean':PHASE/'source.lean',
 'CHECKED_PHASE_LITERAL_AUDIT.lean':PHASE/'audit.lean',
 'CHECKED_PHASE_NATIVE_REPORT.json':PHASE/'LEAN_VERIFICATION.json'}
bindings={}
for name,path in references.items():
 out=P/'reference'/name;out.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,out)
 bindings[name]={'local_source':str(path),**fingerprint(out.read_text())}
for name in ['PARENT_GENUINE_REVIEW.json','PARENT_GENUINE_READBACK.json']:
 bindings[name]={'immutable_commit':'e9f82db76168bdbf7f658610c264cde9b19ffcc7' if name=='PARENT_GENUINE_REVIEW.json' else 'c3a50e9f9fe8f8ac9357145c4132b92cb350e073',**fingerprint((P/'reference'/name).read_text())}
(P/'REFERENCE_BINDINGS.json').write_text(json.dumps({'schema':1,'files':bindings},indent=2)+'\n')
scope={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','actual_arguments':51,'generic_arguments':33,
 'new_public_premises':[],'same_selected_A_P_U_V_W_L_j_base_run':True,'whole_parent_source_and_full_literal_retained':True,
 'eight_returned_guards_retained':True,'base_zero_retained':True,'prior_large_exit_support_retained':True,
 'new_guard':'41 < j -> base = 4 -> U(j+1) = 4',
 'new_successor_pairs':[[9,9],[14,4],[17,7],[18,8]],
 'new_successor_ancestor_cases':['Matched base4','LowerMismatch','Matched base2','Matched base3'],
 'lower_mismatch_terminal_case_retained':True,'future_c_frame_not_assumed':True,
 'parent_candidate':'dc031ab2200af28ef466bf22e66757e3e27b4791','parent_readback':'1adf03d16762f8b0f7a3d6cb1bd0d7588b74604a',
 'parent_genuine_review':'e9f82db76168bdbf7f658610c264cde9b19ffcc7','parent_genuine_readback':'c3a50e9f9fe8f8ac9357145c4132b92cb350e073',
 'ancestor_native_failure':'436a37b74dd05ede0d3ec6649caedad14baf05e8','ancestor_native_failure_readback':'83d282e65145c2a215a0f501adcdf3b6d2baa093',
 'ancestor_current_repair':'52042a889d0adf5d7d2955828878dc9db5690e4d','ancestor_repair_readback':'8c8aa407d31bbdc3551bf6a752c6858ccff80f40',
 'parent_dependency_status':'AncestorFilter repair, terminal parent and LargeExit source remain uncompiled. Previously checked carrier, FirstExit and LongExit stages are only reused.',
 'current_genuine_review':None,'native_authority':None,'native_calls':0,'historical_suites_rerun':0,'current_scalar_screen_runs':1,
 'lower_full_history_lower_bound_seconds':'832.00232754599588','lower_comparable_native_seconds':'564.53848449399588','historical_first_wrapper_overhead':'UNKNOWN',
 'original153_separate_ledger':{'consumed_seconds':'1177.128410577997596','residual_seconds':'22.871589422002404','new_charge_seconds':'0'},
 'accepted_parent_stage_repeats':0,'global_pool_admission':False,'branch_closure':False,'P196':'UNDECIDED'}
(P/'SCOPE_AND_PROVENANCE.json').write_text(json.dumps(scope,indent=2)+'\n')
for n in ['SOURCE_ASSEMBLY_UTILS.py','ASSEMBLE_SOURCE.py','GENERIC_PROOF.lean.txt','ACTUAL_PROOF.lean.txt','NEW_SCALAR_HELPERS.lean.txt','PREPARE_PACKET.py','CHECK_SOURCE_PACKET.py']:
 shutil.copy2(R/n,P/n)
for path in sorted((R/'history').glob('*')):
 out=P/'history'/path.name;out.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,out)
shutil.copy2(R/'DRAFT_CHECKPOINT_AFTER_PARENT_FAILURE174.json',P/'history/DRAFT_CHECKPOINT_AFTER_PARENT_FAILURE174.json')
(P/'README.md').write_text('# Same-witness successor after the four-return port\n\nThis source retains the entire LargeExit result 和 its fully expanded literal conclusion. It keeps the same selected j, base 和 run under the same eight guards. For a long base-four first exit with U(j+1)=4, the next U/P pair is 9/9, 14/4, 17/7 or18/8. The matching ancestor cases are base4, LowerMismatch, base2 orbase3. The LowerMismatch terminal possibility remains explicit. At the current returned column T/R/Q are9/9/9; the low U/T/R cuts are000 和 reflected cuts after that column are111. The next U9/14 alternatives retain T/R/Q9/9/9 和 the same reflected111 cuts.\n\nNo FutureNineFrame or low-C hypothesis is added. The generic theorem has33 arguments; the complete actual-history theorem retains51. All four scalar helpers are new local source proofs with bounded arithmetic screening, not accepted Lean proofs. Exact prior failed source/native evidence remains preserved; no native stage was run for this packet.\n')
print(json.dumps({'references':len(bindings),'status':scope['status'],'native_calls':0}))
