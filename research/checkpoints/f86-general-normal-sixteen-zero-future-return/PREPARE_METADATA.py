from pathlib import Path
import json
B=Path(__file__).resolve().parent;P=Path('/workspace/scratch/cap-normal-sixteen-twelve-matched-return-0001')
old='NormalSixteenTwelveMatchedReturn';new='NormalSixteenZeroFutureReturn'
oe='same_u26_nine_one_nine_twelve_returns_matched';ne='same_u26_nine_one_nine_zero_future_return'
G='future_zero_with_nine_double_high'
seal=(P/'SEAL_COMPONENT.py').read_text().replace(old,new).replace(oe,ne)
seal=seal.replace("parent=Path('/workspace/scratch/cap-normal-sixteen-eighteen-five-exclusion-0001')","parent=Path('/workspace/scratch/cap-normal-sixteen-twelve-matched-return-0001')").replace("parent/'NormalSixteenEighteenFiveExclusion","parent/'NormalSixteenTwelveMatchedReturn")
seal=seal.replace("'LOWER_WRAP_SOURCE.lean':Path('/workspace/scratch/cap-normal-sixteen-lower-wrap-successor-0002/NormalSixteenLowerWrapSuccessor.lean'),'LOWER_WRAP_LEAN_VERIFICATION.json':Path('/workspace/scratch/cap-normal-sixteen-lower-wrap-successor-0002/packet/LEAN_VERIFICATION.json'),'LOWER_WRAP_FINAL_HANDOFF.json':Path('/workspace/scratch/cap-normal-sixteen-lower-wrap-successor-0002/readback/FINAL_HANDOFF.json')", "'OLDER_FUTURE_SOURCE.lean':Path('/workspace/scratch/cap-normal-sixteen-eighteen-future-support-0002/NormalSixteenEighteenFutureSupport.lean'),'OLDER_FUTURE_LEAN_VERIFICATION.json':Path('/workspace/scratch/cap-normal-sixteen-eighteen-future-support-0002/packet/LEAN_VERIFICATION.json'),'OLDER_FUTURE_FINAL_HANDOFF.json':Path('/workspace/scratch/cap-normal-sixteen-eighteen-future-support-0002/readback/FINAL_HANDOFF.json')")
seal=seal.replace('6e4b2fdc9a7cf042c0351600e133b8e9ef570cfd','f8711866139f29a7476edb3999931b182150a981').replace('51d9e9d63c338a7fdaa55e46240e90c44883f0fe','f7fb53e51dbbdf053447af59908545da00c84771').replace('f86-general-normal-sixteen-eighteen-five-exclusion','f86-general-normal-sixteen-twelve-matched-return')
start=seal.index('api=dict(');end=seal.index("put('PUBLIC_INTERFACES.json',api)",start)
seal=seal[:start]+"gg,cg,hg=interface(s,'"+G+"');gga,cga,hga=interface(a,'literal_"+G+"')\nassert gg==gga and cg==cga and len(names(gg))==14\napi=dict(schema=1,generic=dict(endpoint='P196.Research.'+M+'."+G+"',source_header=hg,literal_audit_header=hga,argument_names=names(gg),argument_count=14),actual=dict(endpoint='P196.Research.'+M+'.'+E,source_header=hs,literal_audit_header=ha,argument_names=names(gs),argument_count=51),whole_parent_source_and_expanded_literal_conclusions_retained=True,new_actual_public_assumptions=[])\n"+seal[end:]
start=seal.index('mathematical_consequence=dict(');end=seal.index(',selected_stages=',start)
seal=seal[:start]+"mathematical_consequence=dict(guard='Q30=9,U31=9,Q32=18,U33=12 in the SAME original49+hOne+hNine history',generic='A zero q column with B=9, zero low B/C carries and high B/C cuts forces next q=9 or18, with exact distinct q-cut ports.',Q34_support=[9,18],lowQ34=0,future_B34=9,future_C34=9,lowBC34=[0,0],backBC35=[1,1],rows34=[[4,9,9,9,0,1,0],[5,12,4,9,1,0,0],[6,14,8,18,1,0,1],[6,14,9,9,1,1,0],[9,9,9,9,0,1,0]],nine_port='Q34=9 implies backQ34=backQ35=0',eighteen_port='Q34=18 implies backQ34=1',qualification='The eighteen port remains. No unconditional future-nine frame or realizability claim.')"+seal[end:]
seal=seal.replace('new_private_proofs=1,new_public_theorems=1,new_public_definitions=0','new_private_proofs=3,new_public_theorems=2,new_public_definitions=1').replace('new_private_proofs=1,new_public_theorems=1,total_declarations=9','new_private_proofs=3,new_public_theorems=2,new_public_definitions=1,total_declarations=13')
assert not (B/'SEAL_COMPONENT.py').exists();(B/'SEAL_COMPONENT.py').write_text(seal)
check=(P/'CHECK_COMPONENT_DATA.py').read_text().replace(old,new).replace(oe,ne)
check=check.replace("ck('forty_dependencies',len(deps)==run['dependency_count']==40", "ck('forty_one_dependencies',len(deps)==run['dependency_count']==41")
check=check.replace('/workspace/scratch/cap-normal-sixteen-eighteen-five-exclusion-0001/NormalSixteenEighteenFiveExclusion.olean','/workspace/scratch/cap-normal-sixteen-twelve-matched-return-0001/NormalSixteenTwelveMatchedReturn.olean').replace('e357741ff7779d0a61a92c99f2d026367f1b30b61bae0932fe4cef36161eedf6','a6a11eb23661c42d7b6d216b24be12c2af8ef60b16a355d3d2d964d7e079d7af')
check=check.replace('same_u26_nine_one_nine_eighteen_excludes_five','same_u26_nine_one_nine_twelve_returns_matched')
start=check.index(' for file,namespace,name in');end=check.index(" ck('forty_one_dependencies'",start)
check=check[:start]+""" for file,namespace,prefix in [('compile.log',M,''),('imported_audit.log',M+'Audit','literal_')]:
  names=['future_zero_with_nine_double_high',E];log=T(file)
  pattern=''.join("'P196.Research."+re.escape(namespace+'.'+prefix+n)+"'\\\\s+depends on axioms:\\\\s*\\\\[([^\\\\]]*)\\\\]\\\\s*" for n in names)
  match=re.fullmatch(pattern,log);ck(file+'.two_whole_axiom_reports',match is not None and 'sorryAx' not in log)
  sets=[{x.strip() for x in group.split(',') if x.strip()} for group in match.groups()] if match else []
  ck(file+'.standard_axioms',len(sets)==2 and all(x<={'propext','Classical.choice','Quot.sound'} for x in sets) and set().union(*sets)==set(run['axioms']))
"""+check[end:]
old_literal="ck('literal_appendix_expanded',bound['literal_appendix']==bound['appendix'].replace('Matched A V 34 (A 34)','(A 34 = A 34 + 9 * carry A (V - 34) ∧ carry A 35 = carry A (V - 34))'))"
new_literal="ck('literal_appendix_expanded',bound['literal_appendix']==bound['appendix'].replace(bound['new_row_application'],bound['new_row_expansion']))"
assert old_literal in check;check=check.replace(old_literal,new_literal)
start=check.index(" copies=J('EXACT_PRIVATE_COPIES.json')");end=check.index(" ck('truthful_process_counts'",start)
block=""" gg,cg,hg=interface(s,'future_zero_with_nine_double_high');gga,cga,hga=interface(a,'literal_future_zero_with_nine_double_high');gn=[n for g in gg for n in g[1:g.index(':')].split()]
 ck('generic_fourteen_names',len(gn)==14 and gn==api['generic']['argument_names']);ck('generic_exact_binders',gg==gga);ck('generic_exact_literal_conclusion',cg==cga);ck('generic_exact_headers',hg==api['generic']['source_header'] and hga==api['generic']['literal_audit_header']);ck('no_generic_nine_assumption','(hzero : q i = 0)' in gg and '(hBi : nextColumns q L i = 9)' in gg)
 ck('current_row_definition',span(s,'ZeroFutureReturnRows').split(':=',1)[1].strip()==bound['new_row_definition']);ck('current_row_alias_expanded','ZeroFutureReturnRows' not in ca)
 copies=J('EXACT_PRIVATE_COPIES.json');ck('seven_complete_private_copies',len(copies)==7)
 for c in copies:
  supplier='references/OLDER_FUTURE_SOURCE.lean' if c['supplier']=='NormalSixteenEighteenFutureSupport' else 'references/PARENT_SOURCE.lean'
  t=span(T(supplier),c['name']);ck('copy.'+c['name'],fp(t)==c['span'] and s.count(t)==1)
 old=J('references/OLDER_FUTURE_LEAN_VERIFICATION.json');ck('older_future_supplier_checked',old['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and fp(T('references/OLDER_FUTURE_SOURCE.lean'))==old['source'])
 declarations=re.findall(r'(?m)^(?:private )?(?:theorem|def) (\\w+)',s);ck('thirteen_current_declarations',len(declarations)==13);ck('new_declaration_set',declarations[-6:]==['small_double_high','zero_growing_support','future_zero_with_nine_double_high','ZeroFutureReturnRows','zero_return_rows',E]);ck('no_forbidden_placeholders',not re.search(r'\\b(sorry|admit|axiom|unsafe)\\b',s+'\\n'+a));ck('exact_new_helper_fragment',s.count(T('NEW_HELPERS.lean.txt'))==1);ck('exact_new_public_proof_fragment',s.count(T('PUBLIC_PROOF.lean.txt'))==1)
 proof=span(s,E).split(':= by',1)[1];ck('same_parent_application','same_u26_nine_one_nine_twelve_returns_matched' in proof and 'refine ⟨current, ?_⟩' in proof);ck('same_actual_zero_source','current.1.2 q30nine u31nine q32eighteen' in proof);ck('same_checked_future_source','current.1.1.2 q30nine u31nine q32eighteen' in proof);ck('same_matched_parent_source','current.2 q30nine u31nine q32eighteen u33twelve' in proof)
 for name,text in [('generic_application','future_zero_with_nine_double_high (Q U L) L 33 hQ hB'),('actual_B33','row_grow (Q U L) L 32 hQ'),('actual_zero_Qhigh33','row_high (Q U L) L 33 hQ'),('actual_Qlow33','row_low (Q U L) 32'),('exact_numeric_index_change','change ((Q U L 34 = 9'),('row_join','zero_return_rows _ _ _ _ _ _ _ uChoices'),('distinct_nine_and_eighteen','rcases qports with nine | eighteen')]:ck(name,text in proof)
 for name in ['Q U L 34 = 9 ∨ Q U L 34 = 18','carry (Q U L) 34 = 0','nextColumns (Q U L) L 34 = 9','ZeroFutureReturnRows','carry (Q U L) (L - 35) = 0','Q U L 34 = 18 → carry (Q U L) (L - 34) = 1']:ck('appendix.'+name,name in bound['appendix'])
"""
check=check[:start]+block+check[end:]
assert not (B/'CHECK_COMPONENT_DATA.py').exists();(B/'CHECK_COMPONENT_DATA.py').write_text(check)
finalize=(P/'FINALIZE_DATA_METADATA.py').read_text().replace('f86-general-normal-sixteen-twelve-matched-return','f86-general-normal-sixteen-zero-future-return').replace('51d9e9d63c338a7fdaa55e46240e90c44883f0fe','f7fb53e51dbbdf053447af59908545da00c84771')
assert not (B/'FINALIZE_DATA_METADATA.py').exists();(B/'FINALIZE_DATA_METADATA.py').write_text(finalize)
print(json.dumps({'metadata_scripts_prepared':3,'Lean_calls':0,'old_DATA_reruns':0}))
