from pathlib import Path
B=Path(__file__).resolve().parent
P=Path('/workspace/scratch/cap-normal-sixteen-eighteen-return-successor-0002')
M='NormalSixteenEighteenFiveReturn';E='same_u26_nine_one_nine_eighteen_five_return';G='five_with_fourteen_next_support'
old=(P/'CHECK_COMPONENT_DATA.py').read_text()
checker=old[:old.index(' copies=J(')]
checker=checker.replace("M='NormalSixteenEighteenReturnSuccessor';E='same_u26_nine_one_nine_eighteen_return_successor'",f"M='{M}';E='{E}';G='{G}'")
checker=checker.replace('for endpoint in [E]:','for endpoint in [G,E]:')
checker=checker.replace('forty_five_dependencies','forty_six_dependencies').replace('==45 and set(deps)','==46 and set(deps)')
checker=checker.replace('/workspace/scratch/cap-normal-sixteen-zero-next-nine-exclusion-0001/NormalSixteenZeroNextNineExclusion.olean','/workspace/scratch/cap-normal-sixteen-eighteen-return-successor-0002/NormalSixteenEighteenReturnSuccessor.olean').replace('dfa1159657e0284563e722630182e993f634d7aed2bf936ee58fea963a40f0f0','f47bf399767ab3a86412b59e51c9a7851b2341abaec60919a66ee9e2158b1f9a')
checker=checker.replace('same_u26_nine_one_nine_zero_next_excludes_nine','same_u26_nine_one_nine_eighteen_return_successor')
checker+=r''' gg,cg,hg=interface(s,G);gag,cag,hag=interface(a,'literal_'+G)
 ck('generic16_interface',gg==gag and cg==cag and len(names(gg))==16 and names(gg)==api['generic']['argument_names'])
 ck('generic_exact_headers',hg==api['generic']['source_header'] and hag==api['generic']['literal_audit_header'])
 ck('generic_exact_literal_application','P196.Research.'+M+'.'+G+' '+' '.join(names(gg)) in a)
 ck('generic_strict_room','(hi : i + 1 < L)' in gg)
 copies=J('EXACT_PRIVATE_COPIES.json');ck('seven_exact_private_copies',len(copies)==7)
 for c in copies:
  t=spans(T('references/PARENT_SOURCE.lean'))[c['name']];ck('copy.'+c['name'],c['supplier']=='NormalSixteenEighteenReturnSuccessor' and fp(t)==c['span'] and s.count(t)==1)
 for label in ['PARENT','TERMINAL_ROOM']:
  rr=J('references/'+label+'_LEAN_VERIFICATION.json');ck('supplier_checked.'+label,rr['status'] in ['PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'] and fp(T('references/'+label+'_SOURCE.lean'))==rr['source'])
 roomgroups,roomconclusion,_=interface(T('references/TERMINAL_ROOM_SOURCE.lean'),'matched_terminal_room')
 ck('actual_terminal_room_API',len(names(roomgroups))==8 and not any('Admissible' in g for g in roomgroups) and roomconclusion=='i + 1 < V')
 decls=spans(s);ck('sixteen_declarations',len(decls)==16)
 ck('nine_new_declarations',list(decls)[-9:]==['fourteen_row_scalar','fourteen_high_cuts','high_small_one_low_successor','five_growing_next_support',G,'five_return_triple_scalar','eighteen_from_eight_predecessor','nine_transfer_matched',E])
 ck('no_forbidden_placeholders',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s+'\n'+a));ck('exact_new_helpers',s.count(T('NEW_HELPERS.lean.txt'))==1);ck('exact_public_proof',s.count(T('PUBLIC_PROOF.lean.txt'))==1)
 proof=decls[E].split(':= by',1)[1]
 for n,t in [('same_parent','same_u26_nine_one_nine_eighteen_return_successor'),('whole_parent_retained','refine ⟨current, ?_⟩'),('same_current_bounds','current.2 q30nine u31nine q32eighteen u33twelve q3418'),('same_future_history','current.1.1.1.1.2 q30nine u31nine q32eighteen u33twelve'),('new_generic_actual_application','five_with_fourteen_next_support (Q U L) L 35 hQ hB'),('same_P_to_U','row_grow P W 35 hP'),('same_ancestor_transfer','same_matched_ancestor_transfer A P V 35 5'),('actual_terminal_room','matched_terminal_room A V 36 4 (by omega) (Nat.le_of_eq hA0) hGrowA matched36'),('correlated_triple','five_return_triple_scalar _ _ _ _ _ _ _'),('same_P36_scalar','eighteen_from_eight_predecessor _ _ plo phi pn37 emitP'),('honest_frame_mismatch','have notStandard : ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 36')]:ck(n,t in proof)
 for t in ['U 36 = 18','T U L 36 = 17','R U L 36 = 14','Q U L 36 = 9','P 36 = 9','Matched A V 36 4','38 ≤ V','40 ≤ L','carry P 37 = 0','carry P (W - 36) = 1','carry P (W - 37) = 1','carry U 37 = 1','carry (T U L) 37 = 1','carry (R U L) 37 = 1','carry U (L - 37) = 0','carry (T U L) (L - 37) = 0','carry (R U L) (L - 37) = 0','carry (Q U L) 36 = 0','carry (Q U L) 37 = 0','14 + carry (Q U L) (L - 36)','¬ P196.Research.FutureNineFrame.Frame']:ck('appendix.'+t,t in bound['appendix'])
 ck('other_branch_and_parent_retained',rep['mathematical_consequence']['Q34_eighteen_retained'] and rep['mathematical_consequence']['Q35_zero_branch_retained_in_parent'])
 ck('conditional_only',rep['mathematical_consequence']['arbitrary_iteration_claimed'] is False and rep['mathematical_consequence']['realizability_claimed'] is False)
 prior=J('history/attempt1/LEAN_VERIFICATION.json');hist=J('FAILED_ATTEMPT_BINDINGS.json');delta=J('EXACT_ATTEMPT2_REPAIR.json');baseline=T('history/attempt1/'+M+'.lean')
 for n,pin in hist['complete_preserved_paths'].items():ck('history.'+n,fp(T('history/attempt1/'+n))==pin)
 ck('actual_first_failure',prior['status']=='FAILED' and prior['native_processes_started']==1 and len(prior['stages'])==1 and prior['stages'][0]['returncode']==1 and not prior['stages'][0]['timed_out'] and 'object' not in prior)
 ck('failed_log_bound',fp(T('history/attempt1/compile.log'))==prior['stages'][0]['log_binding']);ck('failed_sorry_rejected','sorryAx' in T('history/attempt1/compile.log') and not hist['object_created']);ck('two_actual_diagnostics',T('history/attempt1/compile.log').count(': error:')==2)
 ck('two_repair_operations',[o['name'] for o in delta['operations']]==['explicit_bounded_predecessor_quotient','normalize_closed_growing_sum_leftward']);ck('whole_before_after',fp(baseline)==delta['baseline'] and fp(s)==delta['current'])
 forward=baseline
 for o in delta['operations']:
  ck('repair_hashes.'+o['name'],fp(o['before'])==o['before_binding'] and fp(o['after'])==o['after_binding']);ck('repair_unique_before.'+o['name'],forward.count(o['before'])==1);forward=forward.replace(o['before'],o['after'])
 ck('exact_forward',forward==s)
 for o in reversed(delta['operations']):ck('repair_unique_after.'+o['name'],forward.count(o['after'])==1);forward=forward.replace(o['after'],o['before'])
 ck('exact_inverse',forward==baseline);olddecl=spans(baseline);ck('all16_headers_unchanged',list(olddecl)==list(decls) and all(olddecl[n].split(':=',1)[0]==decls[n].split(':=',1)[0] for n in decls));ck('other14_whole_declarations',all(olddecl[n]==decls[n] for n in decls if n not in ['eighteen_from_eight_predecessor',E]));ck('failed_literal_audit_preserved',a==T('history/attempt1/'+M+'Audit.lean'))
 ck('truthful_process_counts',run['native_processes_started']==run['launch_attempts']==rep['current_source_actual_processes']==3 and rep['total_component_actual_processes']==4 and prior['native_processes_started']==1)
 ck('no_external_enumeration',rep['external_finite_enumeration_runs']==0 and rep['external_finite_enumeration_repeated'] is False)
'''
tail=old[old.index(" enc=J('OBJECT_ENCODING.json')"):]
tail=tail.replace("scope['actual_arguments']==51 and scope['total_declarations']==13 and scope['exact_private_copies']==6","scope['actual_arguments']==51 and scope['generic_arguments']==16 and scope['total_declarations']==16 and scope['exact_private_copies']==7")
checker+=tail
final=(P/'FINALIZE_DATA_METADATA.py').read_text().replace('f86-general-normal-sixteen-eighteen-return-successor','f86-general-normal-sixteen-eighteen-five-return').replace('8d078ebae14123f584a679013cf71ff74644c13d','ee791c1e3a23c1de735a4d4d43437785fbd930ea')
for n,t in [('CHECK_COMPONENT_DATA.py',checker),('FINALIZE_DATA_METADATA.py',final)]:
 assert not (B/n).exists();(B/n).write_text(t)
print('Prepared current metadata-only checker and finalizer; no historical DATA or Lean suite executed.')
