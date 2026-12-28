from pathlib import Path
B=Path(__file__).resolve().parent
P=Path('/workspace/scratch/cap-normal-sixteen-eighteen-five-return-0002')
M='NormalSixteenFiveNextPorts';E='same_u26_nine_one_nine_five_next_ports';G='nine_after_five_next_support'
old=(P/'CHECK_COMPONENT_DATA.py').read_text()
checker=old[:old.index(' gg,cg,hg=interface')]
checker=checker.replace("M='NormalSixteenEighteenFiveReturn';E='same_u26_nine_one_nine_eighteen_five_return';G='five_with_fourteen_next_support'",f"M='{M}';E='{E}';G='{G}'")
checker=checker.replace('forty_six_dependencies','forty_seven_dependencies').replace('==46 and set(deps)','==47 and set(deps)')
checker=checker.replace('/workspace/scratch/cap-normal-sixteen-eighteen-return-successor-0002/NormalSixteenEighteenReturnSuccessor.olean','/workspace/scratch/cap-normal-sixteen-eighteen-five-return-0002/NormalSixteenEighteenFiveReturn.olean').replace('f47bf399767ab3a86412b59e51c9a7851b2341abaec60919a66ee9e2158b1f9a','7b3cbf40b962d22421d24a68a23567c1ce5c0630c466062a70f077858bd4b032')
checker=checker.replace('same_u26_nine_one_nine_eighteen_return_successor','same_u26_nine_one_nine_eighteen_five_return')
checker+=r''' gg,cg,hg=interface(s,G);gag,cag,hag=interface(a,'literal_'+G)
 ck('generic16_interface',gg==gag and len(names(gg))==16 and names(gg)==api['generic']['argument_names'])
 ck('generic_exact_headers',hg==api['generic']['source_header'] and hag==api['generic']['literal_audit_header'])
 ck('generic_literal_expansion',cg==bound['generic_source_conclusion'] and cag==bound['generic_literal_conclusion'] and cg.replace('NineFiveNextSupport (q (i + 1))','('+re.sub(r'\bq\b','(q (i + 1))',bound['generic_support_definition'])+')')==cag)
 ck('generic_exact_literal_application','P196.Research.'+M+'.'+G+' '+' '.join(names(gg)) in a);ck('generic_strict_room','(hi : i + 1 < L)' in gg)
 ck('new_literal_aliases_expanded','FiveNextRows' not in ca and 'NineFiveNextSupport' not in cag)
 copies=J('EXACT_PRIVATE_COPIES.json');ck('six_exact_private_copies',len(copies)==6)
 for c in copies:
  t=spans(T('references/PARENT_SOURCE.lean'))[c['name']];ck('copy.'+c['name'],c['supplier']=='NormalSixteenEighteenFiveReturn' and fp(t)==c['span'] and s.count(t)==1)
 for label in ['PARENT','TERMINAL_ROOM']:
  rr=J('references/'+label+'_LEAN_VERIFICATION.json');ck('supplier_checked.'+label,rr['status'] in ['PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'] and fp(T('references/'+label+'_SOURCE.lean'))==rr['source'])
 roomgroups,roomconclusion,_=interface(T('references/TERMINAL_ROOM_SOURCE.lean'),'matched_terminal_room');ck('actual_terminal_room_API',len(names(roomgroups))==8 and roomconclusion=='i + 1 < V')
 decls=spans(s);ck('eighteen_declarations',len(decls)==18)
 ck('twelve_new_declarations',list(decls)[-12:]==['NineFiveNextSupport','FiveNextRows','bounded_eighteen_cases','nine_cut_scalar','fourteen_carry_scalar','nine_five_future_scalar',G,'five_next_triple_scalar','five_next_predecessor_scalar','four_transfer_matched','four_transfer_upper',E])
 ck('no_forbidden_placeholders',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s+'\n'+a));ck('exact_new_helpers',s.count(T('NEW_HELPERS.lean.txt'))==1);ck('exact_public_proof',s.count(T('PUBLIC_PROOF.lean.txt'))==1)
 proof=decls[E].split(':= by',1)[1]
 for n,t in [('same_parent','same_u26_nine_one_nine_eighteen_five_return'),('whole_parent_retained','refine ⟨current, ?_⟩'),('same_actual_history','current.2 q30nine u31nine q32eighteen u33twelve q3418 q355'),('new_generic_actual_application','nine_after_five_next_support (Q U L) L 36 hQ hB'),('same_P_to_U','row_grow P W 36 hP'),('same_ancestor_transfer','same_matched_ancestor_transfer A P V 36 4'),('actual_terminal_room','matched_terminal_room A V 37 (P 37 - 4)'),('upper_terminal_exclusion','low0.symm.trans hGrowA'),('correlated_triple','five_next_triple_scalar _ _ _ _ _ _ _'),('same_P37_scalar','five_next_predecessor_scalar _ _ _'),('honest_frame_mismatch','have notStandard : ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 37')]:ck(n,t in proof)
 for t in ['FiveNextRows (U 37)','U 37 = 0 ∨ U 37 = 1 ∨ U 37 = 4 ∨ U 37 = 9','P 37 = 9 ∨ P 37 = 10 ∨ P 37 = 11 ∨ P 37 = 14','Matched A V 37 (P 37 - 4)','P 37 = 14 → A 37 = 9','carry A 38 = 0','39 ≤ V','41 ≤ L','carry P 38 = P 37 / 10','Q U L 37 = 9 → carry (Q U L) (L - 37) = 1','¬ P196.Research.FutureNineFrame.Frame']:ck('appendix.'+t,t in bound['appendix'])
 ck('conditional_only',rep['mathematical_consequence']['arbitrary_iteration_claimed'] is False and rep['mathematical_consequence']['realizability_claimed'] is False and rep['mathematical_consequence']['whole_parent_retained'])
 finite=J('NEW_PORT_ENUMERATION.json');ck('saved_new_enumeration_bound',fp(T('NEW_PORT_ENUMERATION.json'))==rep['saved_arithmetic_report'])
 ck('single_new_enumeration',finite['enumeration_executions']==1 and finite['prior_enumerations_repeated']==finite['Lean_calls']==0 and finite['future_input_ports']==finite['triple_input_ports']==152)
 ck('saved_future_support',finite['Q37_support']==[0,1,2,5,6,7,9,10,11,14,15,16]);ck('saved_actual_support',finite['actual_Q37_support']==[7,9,10,11,14,15,16] and finite['actual_U37_support']==[0,1,4,9]);ck('ten_saved_rows',len(finite['triple_rows'])==10)
 body=decls['FiveNextRows'].split(':=',1)[1].strip();ck('exact_rows_definition',body==bound['rows_definition'])
 for i,row in enumerate(finite['triple_rows']):
  vals=[row['U37'],row['T37'],row['R37'],row['Q37'],*row['back_UTR38']];text=' ∧ '.join(f'{name} = {value}' for name,value in zip(['u','t','r','q','a','b','c'],vals));ck('saved_row_literal.'+str(i),'('+text+')' in body)
 ck('truthful_process_counts',run['native_processes_started']==run['launch_attempts']==rep['current_source_actual_processes']==rep['total_component_actual_processes']==3 and rep['failed_attempts']==[])
 ck('no_enumeration_repeat_in_DATA',rep['external_finite_enumeration_runs']==1 and rep['external_finite_enumeration_repeated'] is False)
'''
tail=old[old.index(" enc=J('OBJECT_ENCODING.json')"):]
tail=tail.replace("scope['actual_arguments']==51 and scope['generic_arguments']==16 and scope['total_declarations']==16 and scope['exact_private_copies']==7","scope['actual_arguments']==51 and scope['generic_arguments']==16 and scope['total_declarations']==18 and scope['exact_private_copies']==6")
checker+=tail
final=(P/'FINALIZE_DATA_METADATA.py').read_text().replace('f86-general-normal-sixteen-eighteen-five-return','f86-general-normal-sixteen-five-next-ports').replace('ee791c1e3a23c1de735a4d4d43437785fbd930ea','b0e3e74f8546c1ec53bf1227be8fc2aa8d7aca70')
for n,t in [('CHECK_COMPONENT_DATA.py',checker),('FINALIZE_DATA_METADATA.py',final)]:
 assert not (B/n).exists();(B/n).write_text(t)
print('Prepared current saved-data checker; no Lean or historical suite executed.')
