from pathlib import Path
import json,shutil
from SOURCE_ASSEMBLY_UTILS import fingerprint
R=Path(__file__).resolve().parent;P=R/'packet';PARENT=Path('/workspace/scratch/uniform-lower-four-return-successor-0001')
references={
 'PARENT_SOURCE.lean':PARENT/'packet/LowerFourReturnSuccessor.lean',
 'PARENT_LITERAL_AUDIT.lean':PARENT/'packet/LowerFourReturnSuccessorAudit.lean',
 'PARENT_SOURCE_CONSTRUCTION.json':PARENT/'packet/SOURCE_CONSTRUCTION.json',
 'PARENT_READBACK.json':PARENT/'readback/SOURCE_READBACK.json',
 'PARENT_HANDOFF.json':PARENT/'readback/FINAL_HANDOFF.json',
 'PARENT_SCALAR_SOURCE.lean.txt':PARENT/'packet/NEW_SCALAR_HELPERS.lean.txt',
 'PARENT_SCALAR_DATA.json':PARENT/'packet/CURRENT_SCALAR_DATA.json',
 'CHECKED_PHASE_SOURCE.lean':PARENT/'packet/reference/CHECKED_PHASE_SOURCE.lean',
 'CHECKED_PHASE_LITERAL_AUDIT.lean':PARENT/'packet/reference/CHECKED_PHASE_LITERAL_AUDIT.lean',
 'CHECKED_PHASE_NATIVE_REPORT.json':PARENT/'packet/reference/CHECKED_PHASE_NATIVE_REPORT.json'}
bindings={}
for n,path in references.items():
 out=P/'reference'/n;out.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,out);bindings[n]={'local_source':str(path),**fingerprint(out.read_text())}
(P/'REFERENCE_BINDINGS.json').write_text(json.dumps({'schema':1,'files':bindings},indent=2)+'\n')
scope={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','public_arities':[24,24,51],'same_actual_A_P_U_V_W_L':True,'same_original_selected_j_base_run':True,
 'entire_parent_source_and_literal_retained':True,'all_eight_guards_retained':True,'additional_public_premises':[],
 'phase_bases':[4,5],'nine_successor_base':'9-base','initial_secondary_index':'j+2',
 'secondary_first_exit_exists':True,'secondary_exit_U_values':[14,17,18],
 'exit_pairs':[[14,4],[17,7],[18,8]],
 'exit_ancestor_cases':['Matched0 or LowerMismatch','Matched2 or Matched3','Matched3 or Matched4'],
 'terminal_lower_mismatch_retained':True,'base_zero_from_parent_retained':True,'future_C_premise_added':False,
 'new_phase_low_UTR':'000','new_phase_reflected_UTR_after':'111',
 'distinct_upper_lane_low_UTR':'011','distinct_upper_lane_reflected_UTR_after':'100',
 'parent_candidate':'bbaa88b8246d9e11b2ea4f163496fb0cba9e415f','parent_readback':'f9ffb7223c68cf70a3a0d5dd154f19c80d7b8682',
 'parent_genuine_review_pending_at_freeze':True,'ancestor_repair_current_disabled_preparation':'d7a46da0d53702fd6571bc6a86c6ef0e08c14113',
 'ancestor_repair_preparation_readback':'2ec078d9f30ef246cb7a45c1319a1abcb82a5110',
 'all_new_modules_uncompiled':True,'current_genuine_review':None,'native_authority':None,'native_calls':0,'historical_suites_rerun':0,
 'lower_full_history_lower_bound_seconds':'832.00232754599588','lower_comparable_native_seconds':'564.53848449399588','earliest_wrapper_overhead':'UNKNOWN',
 'original153_separate_ledger':{'consumed_seconds':'1177.128410577997596','residual_seconds':'22.871589422002404','new_charge_seconds':'0'},
 'global_pool_admission':False,'whole_branch_closure':False,'P196':'UNDECIDED'}
(P/'SCOPE_AND_PROVENANCE.json').write_text(json.dumps(scope,indent=2)+'\n')
for n in ['SOURCE_ASSEMBLY_UTILS.py','ASSEMBLE_SOURCE.py','PREPARE_PACKET.py','CHECK_SOURCE_PACKET.py','PHASE_AND_FINITE_EXIT.lean.txt','GENERIC_PHASE_PROOFS.lean.txt','SCALAR_SUPPLIERS.lean.txt','ACTUAL_PROOF.lean.txt']:
 shutil.copy2(R/n,P/n)
(P/'history').mkdir(exist_ok=True);shutil.copy2(R/'DRAFT_SCOPE.json',P/'history/INITIAL_DRAFT_SCOPE.json')
(P/'README.md').write_text('# Uniform exit from the zero-low matched nine phase\n\nThe full prior actual51 result is retained on the same selected j, base 和 run. Under the existing long-base-four return guards, U(j+1)=4 和 U(j+2)=9 seed a new finite phase. Its same A/P/U witnesses have P/U/T/R/Q all9, low U/T/R000, reflected cuts after111 和 matched ancestor base4 or5. Continued nines alternate the base as9-base.\n\nThe generic successor either preserves this complete phase or exits at U14/P4, U17/P7 orU18/P8 with explicit matched/lower ancestor ports. The finite-exit proof decreases V-i 和 uses the already checked matched-terminal-room theorem. It returns an actual first exit before V, with the entire intermediate phase stated. The U14 lower-mismatch terminal possibility remains open. No future-C carry premise is added, 和 the distinct upper-nine011/100 phase is not used.\n\nThis is a source-only proposal. Both public generic interfaces 和 the full actual51 interface receive fully expanded literal audits, including the two new transparent predicates. Existing scalar evidence is reused exactly; no old screening or native stage is repeated. No global pool admission or complete P196 result is asserted.\n')
