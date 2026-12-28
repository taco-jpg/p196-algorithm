from pathlib import Path
import json
B=Path(__file__).resolve().parent
P=Path('/workspace/scratch/cap-normal-sixteen-zero-future-return-0001')
old='NormalSixteenZeroFutureReturn';new='NormalSixteenZeroReturnRecurrence'
oe='same_u26_nine_one_nine_zero_future_return';ne='same_u26_nine_one_nine_zero_return_recurrence'
generics=['zero_return_frame_not_standard','zero_return_frame_next_support']
seal=(P/'SEAL_COMPONENT.py').read_text().replace(old,new).replace(oe,ne)
seal=seal.replace("parent=Path('/workspace/scratch/cap-normal-sixteen-twelve-matched-return-0001')","parent=Path('/workspace/scratch/cap-normal-sixteen-zero-future-return-0001')")
seal=seal.replace("parent/'NormalSixteenTwelveMatchedReturn","parent/'NormalSixteenZeroFutureReturn")
seal=seal.replace('f8711866139f29a7476edb3999931b182150a981','3e27a4f576d04e4f4381d269b56fc3e857dd5136').replace('f7fb53e51dbbdf053447af59908545da00c84771','67043d96c7f8b0a78c1ea9cd2f8028f28138e91f').replace('f86-general-normal-sixteen-twelve-matched-return','f86-general-normal-sixteen-zero-future-return')
needle="for n,p in refs.items():copy(p,'references/'+n)"
extra="""refs.update({'STANDARD_FRAME_SOURCE.lean':Path('/workspace/scratch/uniform-future-nine-frame-0001/FutureNineFrame.lean'),'STANDARD_FRAME_RESULT.json':Path('/workspace/scratch/uniform-future-nine-frame-0001/RESULT_AND_SCOPE.json'),'STANDARD_FRAME_PUBLICATION.json':Path('/workspace/scratch/uniform-future-nine-frame-0001/PUBLICATION.json'),'STANDARD_FRAME_FINAL_HANDOFF.json':Path('/workspace/scratch/uniform-future-nine-frame-0001/readback/FINAL_HANDOFF.json')})
for n in ['FINALIZE_SAVED_LOGS.py','SAVED_LOG_FORMAT_CORRECTION.json','history/REPORT_BEFORE_LOG_FORMAT_CORRECTION.json','history/DRIVER_WITH_POSITIVE_AXIOM_LIST_ONLY.py']:copy(B/n,n)
"""+needle
assert needle in seal;seal=seal.replace(needle,extra)
start=seal.index("gg,cg,hg=interface(s,'future_zero_with_nine_double_high')");end=seal.index("put('PUBLIC_INTERFACES.json',api)",start)
api="""bound=json.loads((B/'PARENT_BOUNDARY_BINDING.json').read_text());generic=[]
for g in bound['generic_interfaces']:
 gg,cg,hg=interface(s,g['endpoint']);gga,cga,hga=interface(a,'literal_'+g['endpoint'])
 assert gg==g['source_binders'] and gga==g['literal_binders'] and cg==g['source_conclusion'] and cga==g['literal_conclusion']
 generic.append(dict(endpoint='P196.Research.'+M+'.'+g['endpoint'],source_header=hg,literal_audit_header=hga,argument_names=names(gg),argument_count=len(names(gg)),all_frame_aliases_expanded_in_literal_audit=True))
api=dict(schema=1,generic=generic,actual=dict(endpoint='P196.Research.'+M+'.'+E,source_header=hs,literal_audit_header=ha,argument_names=names(gs),argument_count=51),whole_parent_source_and_expanded_literal_conclusions_retained=True,new_actual_public_assumptions=[])
"""
seal=seal[:start]+api+seal[end:]
start=seal.index('mathematical_consequence=dict(');end=seal.index(',selected_stages=',start)
seal=seal[:start]+"mathematical_consequence=dict(guard='Q30=9,U31=9,Q32=18,U33=12 in the SAME original49+hOne+hNine history',generic='The distinct ZeroReturnFrame has separate nine/eighteen next-column supports. If the next q column is zero, the same frame returns two columns later under the explicit strict room hypothesis.',existing_standard_frame_applicable=False,standard_frame_mismatch='For q=9, reflected q carry and low B carry are zero; the existing Frame requires both one. q=18 also fails its q=9 field.',Q34_eighteen_retained=True,Q35_if_Q34_nine=[0,5,6,7,8],Q35_if_Q34_eighteen=[0,5,6,7,8,9,14,15,16,17],conditional_return='Q35=0 implies ZeroReturnFrame at36 and Q36 in {9,18}.',actual_room='Retained L>=38 gives 36<L. No extra actual public room premise.',unconditional_nine_propagation=False,arbitrary_iteration_claimed=False)"+seal[end:]
seal=seal.replace('new_private_proofs=3,new_public_theorems=2,new_public_definitions=1','new_private_proofs=0,new_public_theorems=3,new_public_definitions=1').replace('total_declarations=13','total_declarations=11')
seal=seal.replace('failed_attempts=[],exact_private_copies=7','failed_attempts=[],saved_log_format_correction=json.loads((B/\'SAVED_LOG_FORMAT_CORRECTION.json\').read_text()),exact_private_copies=7')
assert not (B/'SEAL_COMPONENT.py').exists();(B/'SEAL_COMPONENT.py').write_text(seal)
check=(P/'CHECK_COMPONENT_DATA.py').read_text().replace(old,new).replace(oe,ne)
check=check.replace("ck('forty_one_dependencies',len(deps)==run['dependency_count']==41", "ck('forty_two_dependencies',len(deps)==run['dependency_count']==42")
check=check.replace('/workspace/scratch/cap-normal-sixteen-twelve-matched-return-0001/NormalSixteenTwelveMatchedReturn.olean','/workspace/scratch/cap-normal-sixteen-zero-future-return-0001/NormalSixteenZeroFutureReturn.olean').replace('a6a11eb23661c42d7b6d216b24be12c2af8ef60b16a355d3d2d964d7e079d7af','fb1caf26c2260482958254fbed31e353fbb8368e5492d06f08490dcf80310bc5')
check=check.replace('same_u26_nine_one_nine_twelve_returns_matched','same_u26_nine_one_nine_zero_future_return')
start=check.index(' for file,namespace,prefix in');end=check.index(" ck('forty_two_dependencies'",start)
logblock=r''' for file,namespace,prefix in [('compile.log',M,''),('imported_audit.log',M+'Audit','literal_')]:
  names=['zero_return_frame_not_standard','zero_return_frame_next_support',E];log=T(file);pos=0;sets=[];complete=True
  for n in names:
   pattern="'P196.Research."+re.escape(namespace+'.'+prefix+n)+"' (?:does not depend on any axioms\s*|depends on axioms:\s*\[([^\]]*)\]\s*)"
   match=re.compile(pattern).match(log,pos)
   if match is None:complete=False;break
   sets.append({x.strip() for x in (match.group(1) or '').split(',') if x.strip()});pos=match.end()
  ck(file+'.three_whole_axiom_reports',complete and pos==len(log) and 'sorryAx' not in log)
  ck(file+'.standard_axioms',len(sets)==3 and sets[0]==set() and all(x<={'propext','Classical.choice','Quot.sound'} for x in sets) and set().union(*sets)==set(run['axioms']))
'''
check=check[:start]+logblock+check[end:]
oldlit="ck('literal_appendix_expanded',bound['literal_appendix']==bound['appendix'].replace(bound['new_row_application'],bound['new_row_expansion']))"
newlit="ck('literal_appendix_expanded',bound['literal_appendix']==expand(bound['appendix']))"
assert oldlit in check;check=check.replace(oldlit,newlit)
insert=""" def expand(t):
  for x,y in bound['literal_substitutions']:t=t.replace(x,y)
  return t
"""
check=check.replace(" ck('source_bound'",insert+" ck('source_bound'",1)
start=check.index(" gg,cg,hg=interface(s,'future_zero_with_nine_double_high')");end=check.index(" ck('truthful_process_counts'",start)
block=r''' for index,g in enumerate(bound['generic_interfaces']):
  gg,cg,hg=interface(s,g['endpoint']);gga,cga,hga=interface(a,'literal_'+g['endpoint']);gn=[n for x in gg for n in x[1:x.index(':')].split()]
  ck('generic_names_'+str(index),len(gn)==[4,11][index] and gn==api['generic'][index]['argument_names'])
  ck('generic_source_binders_'+str(index),gg==g['source_binders'])
  ck('generic_literal_expanded_binders_'+str(index),gga==[expand(x) for x in gg]==g['literal_binders'])
  ck('generic_literal_expanded_conclusion_'+str(index),cga==expand(cg)==g['literal_conclusion'])
  ck('generic_exact_headers_'+str(index),hg==api['generic'][index]['source_header'] and hga==api['generic'][index]['literal_audit_header'])
  ck('generic_own_exact_audit_call_'+str(index),'P196.Research.'+M+'.'+g['endpoint']+' '+' '.join(gn) in a)
 ck('explicit_generic_room','(hi : i + 2 < L)' in bound['generic_interfaces'][1]['source_binders'])
 ck('new_frame_definition_exact',span(s,'ZeroReturnFrame').split(':=',1)[1].strip()==bound['new_frame_definition'])
 ck('old_frame_definition_exact',span(T('references/STANDARD_FRAME_SOURCE.lean'),'Frame').split(':=',1)[1].strip()==bound['old_frame_definition'])
 ck('old_frame_whole_source_bound',fp(T('references/STANDARD_FRAME_SOURCE.lean'))==bound['standard_frame_source'])
 ck('new_frame_all_literal_expanded','ZeroReturnFrame' not in ca and all('ZeroReturnFrame' not in x['literal_audit_header'] for x in api['generic']))
 ck('old_frame_all_literal_expanded','FutureNineFrame.Frame' not in ca and all('FutureNineFrame.Frame' not in x['literal_audit_header'] for x in api['generic']))
 ck('parent_row_alias_expanded_current','ZeroFutureReturnRows' not in ca)
 copies=J('EXACT_PRIVATE_COPIES.json');ck('seven_complete_private_copies',len(copies)==7)
 for c in copies:
  supplier='references/OLDER_FUTURE_SOURCE.lean' if c['supplier']=='NormalSixteenEighteenFutureSupport' else 'references/PARENT_SOURCE.lean'
  t=span(T(supplier),c['name']);ck('copy.'+c['name'],fp(t)==c['span'] and s.count(t)==1)
 old=J('references/OLDER_FUTURE_LEAN_VERIFICATION.json');ck('older_future_supplier_checked',old['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and fp(T('references/OLDER_FUTURE_SOURCE.lean'))==old['source'])
 sf=J('references/STANDARD_FRAME_FINAL_HANDOFF.json');ck('standard_frame_supplier_binding',fp(T('references/STANDARD_FRAME_SOURCE.lean'))==sf['source'] and sf['component']['commit']==bound['standard_frame_publication']['commit'])
 declarations=re.findall(r'(?m)^(?:private )?(?:theorem|def) (\w+)',s);ck('eleven_current_declarations',len(declarations)==11);ck('new_declaration_set',declarations[-4:]==['ZeroReturnFrame','zero_return_frame_not_standard','zero_return_frame_next_support',E]);ck('no_forbidden_placeholders',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s+'\n'+a));ck('exact_new_helper_fragment',s.count(T('NEW_HELPERS.lean.txt'))==1);ck('exact_new_public_proof_fragment',s.count(T('PUBLIC_PROOF.lean.txt'))==1)
 proof=span(s,E).split(':= by',1)[1];ck('same_parent_application','same_u26_nine_one_nine_zero_future_return' in proof and 'refine ⟨current, ?_⟩' in proof)
 for n,t in [('actual_room_from_same_parent','current.1.2 q30nine u31nine q32eighteen u33twelve'),('actual_current_ports','current.2 q30nine u31nine q32eighteen u33twelve'),('same_future_generic_application','zero_return_frame_next_support (Q U L) L 34 hQ hB (by omega)'),('same_future_global_guards','hcQ hcB hcC hsmall frame'),('standard_frame_incompatible','zero_return_frame_not_standard (Q U L) L 34 frame'),('conditional_zero_return','have returned := next.2.2 q350')]:ck(n,t in proof)
 for t in ['ZeroReturnFrame (Q U L) L 34','¬ P196.Research.FutureNineFrame.Frame (Q U L) L 34','Q U L 34 = 18 →','Q U L 35 = 0 → ZeroReturnFrame (Q U L) L 36','Q U L 36 = 9 ∨ Q U L 36 = 18']:ck('appendix.'+t,t in bound['appendix'])
 ck('eighteen_not_excluded','Q U L 34 ≠ 18' not in bound['appendix'] and report['mathematical_consequence']['Q34_eighteen_retained'] is True)
 ck('not_unconditional_or_infinite',report['mathematical_consequence']['unconditional_nine_propagation'] is False and report['mathematical_consequence']['arbitrary_iteration_claimed'] is False)
 hist=J('SAVED_LOG_FORMAT_CORRECTION.json');before=J('history/REPORT_BEFORE_LOG_FORMAT_CORRECTION.json')
 ck('saved_format_report_bound',fp(T('SAVED_LOG_FORMAT_CORRECTION.json'))==run['saved_log_format_finalization']['binding'])
 ck('original_driver_report_retained',fp(T('history/REPORT_BEFORE_LOG_FORMAT_CORRECTION.json'))==hist['original_report'] and fp(T('history/DRIVER_WITH_POSITIVE_AXIOM_LIST_ONLY.py'))==hist['original_driver'])
 ck('original_actual_three_passes_retained',before['stages']==run['stages'] and before['source']==run['source'] and before['audit']==run['audit'] and before['object']==run['object'])
 ck('format_only_no_stage_repeat',hist['new_native_processes']==hist['old_stage_reruns']==0 and hist['source_audit_object_changed'] is False and before['status']=='RUNNING')
'''
check=check[:start]+block+check[end:]
assert not (B/'CHECK_COMPONENT_DATA.py').exists();(B/'CHECK_COMPONENT_DATA.py').write_text(check)
finalize=(P/'FINALIZE_DATA_METADATA.py').read_text().replace('f86-general-normal-sixteen-zero-future-return','f86-general-normal-sixteen-zero-return-recurrence').replace('f7fb53e51dbbdf053447af59908545da00c84771','67043d96c7f8b0a78c1ea9cd2f8028f28138e91f')
assert not (B/'FINALIZE_DATA_METADATA.py').exists();(B/'FINALIZE_DATA_METADATA.py').write_text(finalize)
print(json.dumps({'metadata_scripts_prepared':3,'Lean_calls':0,'old_DATA_reruns':0}))
