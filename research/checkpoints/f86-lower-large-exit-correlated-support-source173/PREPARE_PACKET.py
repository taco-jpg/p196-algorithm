from pathlib import Path
import hashlib,json,shutil
R=Path(__file__).resolve().parent;P=R/'packet'
PARENT=Path('/workspace/scratch/uniform-lower-four-terminal-exclusion-0001')
ANCESTOR=Path('/workspace/scratch/cap-lower-long-exit-ancestor-filter-independent-review-0001')
CHECKED=Path('/workspace/scratch/uniform-lower-first-exit-consumer-checked172')
ROOT_REVIEW=Path('/workspace/scratch/root468-first-exit-checked-review173')
def pin(path):
 b=Path(path).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
references={
 'PARENT_SOURCE.lean':PARENT/'packet/LowerFourExitInterior.lean',
 'PARENT_LITERAL_AUDIT.lean':PARENT/'packet/LowerFourExitInteriorAudit.lean',
 'PARENT_SOURCE_CONSTRUCTION.json':PARENT/'packet/SOURCE_CONSTRUCTION.json',
 'PARENT_READBACK.json':PARENT/'readback/SOURCE_READBACK.json',
 'PARENT_HANDOFF.json':PARENT/'readback/FINAL_HANDOFF.json',
 'ANCESTOR_GENUINE_REVIEW.json':ANCESTOR/'packet/INDEPENDENT_SOURCE_REVIEW.json',
 'ANCESTOR_GENUINE_READBACK.json':ANCESTOR/'readback/SOURCE_READBACK.json',
 'FIRST_EXIT_CHECKED_SCOPE.json':CHECKED/'packet/CURRENT_RESULT_SCOPE.json',
 'FIRST_EXIT_CHECKED_READBACK.json':CHECKED/'readback/SOURCE_READBACK.json',
 'FIRST_EXIT_OBJECT_ENCODING.json':CHECKED/'packet/OBJECT_ENCODING.json',
 'FIRST_EXIT_ROOT_ACTUAL_REVIEW.json':ROOT_REVIEW/'ROOT_ACTUAL_REVIEW.json'}
for name,path in references.items():
 out=P/'reference'/name;out.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,out)
(P/'REFERENCE_BINDINGS.json').write_text(json.dumps({'schema':1,'files':{n:{'local_source':str(p),**pin(p)} for n,p in references.items()}},indent=2)+'\n')
scope={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','actual_arguments':51,'generic_arguments':17,'new_public_premises':[],
 'same_selected_A_P_U_V_W_L_j_base_run':True,'whole_parent_source_and_full_literal_retained':True,'eight_returned_guards_retained':True,
 'base_zero_retained':True,'base_four_terminal_room_retained':True,'interior_lower_mismatch_retained':True,
 'new_restrictions':'For the same long first exit j>41: base7 gives2<=Qj<=6; base8 gives10<=Qj<=15.',
 'generic_scope':'Same actual growing P->U, current Pi>=15, next lowU0 cannot have both next reflected U/T carries0.',
 'parent_candidate':'8a57e7c6ab51db6cb2649068c3ed318e0368e560','parent_readback':'83ec4e8f509b78c9803fbbb78c18417132bbe71d',
 'parent_review_status':'Current parent source peer pending at freeze; no native acceptance.',
 'ancestor_review':'af9a9eee395311df027d715a509e2a1a905149d9','ancestor_review_readback':'e05cc648ee574b6919738bb9fb8ce1d31c9f3ef1',
 'checked_first_exit':'26cbe35a1587687641ae12516133451272af1bc8','checked_first_exit_readback':'4ce2aea67347e47c7d698ea445b0b61c1b7fa018',
 'first_exit_status':'THREEPASS accepted standalone component; no repeated stage.',
 'long_exit_status':'Reviewed source, disabled first native preparation only.',
 'lower_full_history_lower_bound_seconds':'670.06375538599588','lower_comparable_native_seconds':'450.45655887499588','historical_first_wrapper_overhead':'UNKNOWN',
 'original153_separate_ledger':{'consumed_seconds':'1177.128410577997596','residual_seconds':'22.871589422002404','new_charge_seconds':'0'},
 'native_calls':0,'historical_suites_rerun':0,'finite_screening_runs':0,'cost_reset':False,'global_pool_admission':False,'branch_closure':False,'P196':'UNDECIDED'}
(P/'SCOPE_AND_PROVENANCE.json').write_text(json.dumps(scope,indent=2)+'\n')
for n in ['SOURCE_ASSEMBLY_UTILS.py','ASSEMBLE_SOURCE.py','GENERIC_PROOF.lean.txt','ACTUAL_PROOF.lean.txt','PREPARE_PACKET.py','CHECK_SOURCE_PACKET.py']:shutil.copy2(R/n,P/n)
(P/'README.md').write_text('# Same long-exit support for bases seven and eight\n\nThe whole previous source and full literal conclusion remain the first conjuncts. The same chosen j/base/run is reused. Under the existing long-exit and base guards, the new result restricts Qj to2..6 at base7 and10..15 at base8. The base-zero branch, base-four terminal-room consequence and interior lower-mismatch possibility remain present.\n\nThe new generic actual-column contradiction uses17 parameters: a growing predecessor value at least15 forces next U at least5. With next lowU zero, zero reflected U carry bounds its full next-column sum below10. The actual nongrowth emission then makes next T at least10, contradicting zero reflected T carry. No finite enumeration or new foundational proof is used.\n\nThis source and all downstream statements remain uncompiled. The exact FirstExit component is already checked, while the LongExit attempt is only prepared and disabled. No new native authority, resource reset, global admission or P196 closure is claimed.\n')
print(json.dumps({'references':len(references),'status':scope['status'],'native_calls':0}))
