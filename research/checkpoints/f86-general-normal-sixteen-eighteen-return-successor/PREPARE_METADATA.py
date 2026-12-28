from pathlib import Path
B=Path(__file__).resolve().parent
OLD=Path('/workspace/scratch/cap-normal-sixteen-zero-next-nine-exclusion-0001')
M='NormalSixteenEighteenReturnSuccessor';E='same_u26_nine_one_nine_eighteen_return_successor'
checker=(OLD/'CHECK_COMPONENT_DATA.py').read_text()
checker=checker[:checker.index(' gg,cg,hg=interface')]
checker=checker.replace("M='NormalSixteenZeroNextNineExclusion';E='same_u26_nine_one_nine_zero_next_excludes_nine';G='eighteen_nine_with_high_B_forces_eighteen'",f"M='{M}';E='{E}'")
checker=checker.replace('for endpoint in [G,E]:','for endpoint in [E]:').replace('whole_exact_two_reports','whole_exact_report')
checker=checker.replace('forty_four_dependencies','forty_five_dependencies').replace('==44 and set(deps)','==45 and set(deps)')
checker=checker.replace('/workspace/scratch/cap-normal-sixteen-zero-return-successor-0002/NormalSixteenZeroSuccessorAncestors.olean','/workspace/scratch/cap-normal-sixteen-zero-next-nine-exclusion-0001/NormalSixteenZeroNextNineExclusion.olean').replace('bebc10363e76c76474150d583d323af4e288ddaa73a055be53c6302c6cd1a1d5','dfa1159657e0284563e722630182e993f634d7aed2bf936ee58fea963a40f0f0')
checker=checker.replace('same_u26_nine_one_nine_zero_successor_ancestors','same_u26_nine_one_nine_zero_next_excludes_nine')
checker+=r''' copies=J('EXACT_PRIVATE_COPIES.json');ck('six_exact_private_copies',len(copies)==6)
 for c in copies:
  t=spans(T('references/PARENT_SOURCE.lean'))[c['name']];ck('copy.'+c['name'],c['supplier']=='NormalSixteenZeroNextNineExclusion' and fp(t)==c['span'] and s.count(t)==1)
 for label in ['PARENT','TERMINAL_ROOM']:
  rr=J('references/'+label+'_LEAN_VERIFICATION.json');ck('supplier_checked.'+label,rr['status'] in ['PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'] and fp(T('references/'+label+'_SOURCE.lean'))==rr['source'])
 roomgroups,roomconclusion,_=interface(T('references/TERMINAL_ROOM_SOURCE.lean'),'matched_terminal_room')
 ck('actual_terminal_room_API',len(names(roomgroups))==8 and not any('Admissible' in g for g in roomgroups) and roomconclusion=='i + 1 < V')
 decls=spans(s);ck('thirteen_declarations',len(decls)==13);ck('seven_new_declarations',list(decls)[-7:]==['matched_five_output_bounds','eight_next_bounds','eighteen_return_low_carries','zero_return_scalar','five_return_lower_bound','ten_transfer_matched',E]);ck('no_forbidden_placeholders',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s+'\n'+a));ck('exact_new_helpers',s.count(T('NEW_HELPERS.lean.txt'))==1);ck('exact_public_proof',s.count(T('PUBLIC_PROOF.lean.txt'))==1)
 proof=decls[E].split(':= by',1)[1]
 for n,t in [('same_parent','same_u26_nine_one_nine_zero_next_excludes_nine'),('whole_parent_retained','refine ⟨current, ?_⟩'),('same_previous_eighteen','current.2 q30nine u31nine q32eighteen u33twelve'),('same_previous_ancestors','current.1.2 q30nine u31nine q32eighteen u33twelve'),('same_A_to_P','row_grow A V 35 hA'),('same_P_to_U','row_grow P W 35 hP'),('same_ancestor_transfer','same_matched_ancestor_transfer A P V 35 5'),('actual_terminal_room','matched_terminal_room A V 36 5 (by omega) (Nat.le_of_eq hA0) hGrowA matched36'),('zero_numeric_rows','zero_return_scalar _ _ _ _ _ _ _'),('five_retained_bound','five_return_lower_bound _ _ _ _')]:ck(n,t in proof)
 for t in ['4 ≤ P 36','P 36 ≤ 15','9 ≤ U 36','U 36 ≤ 18','Q U L 35 = 0 →','P 36 = 10','Matched A V 36 5','38 ≤ V','40 ≤ L','Q U L 35 = 5 → 14 ≤ U 36']:ck('appendix.'+t,t in bound['appendix'])
 ck('eighteen_and_five_retained',rep['mathematical_consequence']['Q34_eighteen_retained'] and rep['mathematical_consequence']['Q35_five_retained']);ck('conditional_only',rep['mathematical_consequence']['arbitrary_iteration_claimed'] is False and rep['mathematical_consequence']['realizability_claimed'] is False)
 prior=J('history/attempt1/LEAN_VERIFICATION.json');hist=J('FAILED_ATTEMPT_BINDINGS.json');delta=J('EXACT_ATTEMPT2_REPAIR.json');old=T('history/attempt1/'+M+'.lean')
 for n,pin in hist['complete_preserved_paths'].items():ck('history.'+n,fp(T('history/attempt1/'+n))==pin)
 ck('actual_first_failure',prior['status']=='FAILED' and prior['native_processes_started']==1 and len(prior['stages'])==1 and prior['stages'][0]['returncode']==1 and not prior['stages'][0]['timed_out'] and 'object' not in prior)
 ck('failed_log_bound',fp(T('history/attempt1/compile.log'))==prior['stages'][0]['log_binding']);ck('failed_sorry_rejected','sorryAx' in T('history/attempt1/compile.log') and not hist['object_created']);ck('three_actual_diagnostics',T('history/attempt1/compile.log').count(': error:')==3)
 ck('three_repair_operations',[o['name'] for o in delta['operations']]==['clear_after_t_substitution','clear_after_r_substitution','exact_terminal_room_API']);ck('whole_before_after',fp(old)==delta['baseline'] and fp(s)==delta['current'])
 forward=old
 for o in delta['operations']:
  ck('repair_hashes.'+o['name'],fp(o['before'])==o['before_binding'] and fp(o['after'])==o['after_binding']);ck('repair_unique_before.'+o['name'],forward.count(o['before'])==1);forward=forward.replace(o['before'],o['after'])
 ck('exact_forward',forward==s)
 for o in reversed(delta['operations']):ck('repair_unique_after.'+o['name'],forward.count(o['after'])==1);forward=forward.replace(o['after'],o['before'])
 ck('exact_inverse',forward==old);olddecl=spans(old);ck('all13_headers_unchanged',list(olddecl)==list(decls) and all(olddecl[n].split(':=',1)[0]==decls[n].split(':=',1)[0] for n in decls));ck('other11_whole_declarations',all(olddecl[n]==decls[n] for n in decls if n not in ['zero_return_scalar',E]));ck('failed_literal_audit_preserved',a==T('history/attempt1/'+M+'Audit.lean'))
 ck('truthful_process_counts',run['native_processes_started']==run['launch_attempts']==rep['current_source_actual_processes']==3 and rep['total_component_actual_processes']==4 and prior['native_processes_started']==1)
 ck('no_external_enumeration',rep['external_finite_enumeration_runs']==0 and rep['external_finite_enumeration_repeated'] is False)
'''
tail=(OLD/'CHECK_COMPONENT_DATA.py').read_text();tail=tail[tail.index(" enc=J('OBJECT_ENCODING.json')"):]
tail=tail.replace("scope['actual_arguments']==51 and scope['generic_arguments']==10 and scope['total_declarations']==17 and scope['exact_private_copies']==12","scope['actual_arguments']==51 and scope['total_declarations']==13 and scope['exact_private_copies']==6")
checker+=tail
final=(OLD/'FINALIZE_DATA_METADATA.py').read_text().replace('f86-general-normal-sixteen-zero-next-nine-exclusion','f86-general-normal-sixteen-eighteen-return-successor').replace('6ab1c5276ff905b7e4b57fffe8a49d9d40ece2da','8d078ebae14123f584a679013cf71ff74644c13d')
for n,t in [('CHECK_COMPONENT_DATA.py',checker),('FINALIZE_DATA_METADATA.py',final)]:
 assert not (B/n).exists();(B/n).write_text(t)
print('Prepared metadata-only checker and finalizer; no saved DATA or Lean suite executed.')
