from pathlib import Path
import copy, hashlib, json, shutil
R=Path(__file__).resolve().parent
P=R/'review_packet'; P.mkdir(exist_ok=True)
G=R/'retry_gate'; C=R/'retry_context'
def j(p): return json.loads(p.read_text())
def fp(p):
 b=p.read_bytes(); return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,v):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def cp(n,src):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,p)
old=j(Path('/home/agent/cap_six_controls_review_0001/INDEPENDENT_CONTROL_REVIEW.json'))
pins=j(G/'gate_pins.json'); req=j(G/'CONTROL_REVIEW_REQUIREMENTS.json'); ctx=j(C/'CURRENT_ORIGINAL_CONTEXT.json')
gate=j(R/'ACTUAL_RETRY_GIT_BINDINGS.json'); context=j(R/'ACTUAL_CONTEXT_GIT_BINDINGS.json')
candidate={'commit':gate['commit'],'tree':gate['raw_commit']['tree']['sha'],'root':gate['root'],'packet_tree':gate['packet_tree']}
context_desc={'commit':context['commit'],'tree':context['raw']['tree']['sha'],'root':context['root'],'packet_tree':context['packet_tree'],'file':'CURRENT_ORIGINAL_CONTEXT.json',**fp(C/'CURRENT_ORIGINAL_CONTEXT.json')}
parts=[('argument','INDEPENDENT_ARGUMENT_REPAIR_DATA.json',41),('gate','CURRENT_RETRY_INDEPENDENT_DATA.json',37),('context','CURRENT_CONTEXT_INDEPENDENT_DATA.json',33)]
all_checks=[]
for scope,n,count in parts:
 x=j(R/n);assert x['check_count']==count and x['failed']==0 and len(x['checks'])==count and all(c['passed'] for c in x['checks'])
 all_checks += [{'scope':scope,**c} for c in x['checks']]
 put(n,x); cp('checkers/'+{'argument':'CHECK_SAVED_ARGUMENT_REPAIR.py','gate':'CHECK_CURRENT_RETRY_CONTROLS.py','context':'CHECK_CURRENT_RETRY_CONTEXT.py'}[scope],R/{'argument':'CHECK_SAVED_ARGUMENT_REPAIR.py','gate':'CHECK_CURRENT_RETRY_CONTROLS.py','context':'CHECK_CURRENT_RETRY_CONTEXT.py'}[scope])
combined={'schema':1,'status':'PASS_BOUNDED_CURRENT_R92_RETRY_DATA','checks':all_checks,'check_count':len(all_checks),'failed':0,'historical428_and218_repeated':False,'current_context_reviewer_selector_correction':'REVIEWER_CONTEXT_SERIALIZATION_CORRECTION.json','execution':old['execution']}
put('INDEPENDENT_DATA_REPORT.json',combined)
authors=[]
for n in [313,410,112]:
 fn=f'AUTHOR{n}_REPRODUCED.json';bn=f'AUTHOR{n}_REPRODUCTION_BINDING.json';x=j(R/bn)
 assert x.get('check_count',x.get('checks'))==n and x['failed']==0 and x['byte_exact'] is True and x['executed_once'] is True
 assert fp(R/fn)['sha256']==x['sha256']
 cp('author_reproduction/'+fn,R/fn);cp('author_reproduction/'+bn,R/bn)
 cp('author_reproduction/'+f'AUTHOR{n}_EXECUTION_REQUEST.json',R/f'AUTHOR{n}_EXECUTION_REQUEST.json')
 authors.append({'checks':n,'failed':0,'executed_once':True,'byte_exact':True,'report':'author_reproduction/'+fn,**fp(R/fn)})
for n in ['CURRENT_PUBLICATION_BINDING_CHECKS.json','REVIEWER_CONTEXT_SERIALIZATION_CORRECTION.json','CONTEXT_CORRECTED_PREDICATE_RESULT.json','ACTUAL_RETRY_GIT_BINDINGS.json','ACTUAL_CONTEXT_GIT_BINDINGS.json','ACTUAL_COMPONENT_GIT_BINDINGS.json','ACTUAL_RETRY_PATH_SPINE.json','ACTUAL_CONTEXT_PATH_SPINE.json','AUTHOR_READBACK_RAW_COMMIT.json','REMOTE_COMPONENT_READBACK.json','RETRY_LOCAL_WHOLE_ROWS.json','RETRY_CONTEXT_LOCAL_WHOLE_ROWS.json','WHOLE_COMPONENT_INPUTS.json']:
 cp(n,R/n)
for p in (R/'history/context_serialization_initial').iterdir():cp('history/context_serialization_initial/'+p.name,p)
failure={
 'schema':1,'status':'PRIOR_CONTROL_REVIEW_MISSED_ACTUAL_CALL_SCHEMA',
 'historical_review':{'commit':'eca509278f796596d39fa3be1600ddcf4dd220ba','readback':'b815d5efde6bbbb1ef5a80144392a662a35858a8','independent_checks':428,'author_checks':218,'unchanged':True,'suite_repeated':False},
 'actual_failed_head':'cfe1e60104db4dcd69c32eb3494164053282c8db','run_id':52195214805,'job_id':161403988032,'attempt':1,
 'observed':'KeyError: original35 in bind_restored before any Lean stage. validate_admission returned the promotion summary accepted62/ACCEPTED62_HANDOFF.json, which does not contain original35.',
 'missed_by_prior_review':'The unchanged binder was reviewed without binding its required original35 shape to the actual new admission return and forwarding chain.',
 'actual_failed_stage_count':0,'actual_failed_new_objects':0,'closed_original_counts':{'log_requests':0,'artifact_requests':1,'compact_decoder_executions':0,'original_verifier_executions':0},'closed_server_event':11690,
 'correction':'Load the exact previously accepted INPUTS38_HANDOFF.json, verify its whole prior-authority digest, all 35 ordered records, exact R92 archive and context-review fields, and return only its validated original35 custody projection. All preserved archive/member/mode/trace/key checks remain exact.',
 'new_independent_coverage':'41 actual-saved-data and AST predicates plus current gate/context joins; no controller or native execution.',
 'actual_failure_records':{'controller_log':fp(G/'repair/history/failed_run/controller.log'),'run_json':fp(G/'repair/history/failed_run/run.json')},
 'fresh_retry_ledger':'gate/ORIGINAL_ACQUISITION_LEDGER.json','prior_failure_is_not_success':True
}
put('PRIOR_REVIEW_MISSED_CALL_SCHEMA.json',failure)
main=copy.deepcopy(old)
main.update(candidate=candidate,approved_scope=pins['new_scope'],approved_limits=pins['limits'],approved_code_sha256={n:pins['files'][n] for n in pins['code_paths']},approved_immutable_input_sha256={n:h for n,h in pins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'},approved_workflow_sha256=pins['files']['WORKFLOW.yml'],approved_input_handoff_sha256=pins['files']['ACCEPTED63_HANDOFF.json'],approved_original_context=context_desc,original_context_base=fp(C/'CURRENT_ORIGINAL_CONTEXT.json'),native_claim=j(G/'ACTUAL_NATIVE_CLAIM.json'))
main['static_verification']={'independent_current_checks':111,'actual_argument_checks':41,'current_gate_checks':37,'current_context_checks':33,'failed':0,'author_current_exact_reproduction':authors,'total_author_records':835,'historical428_and218_reexecuted':False,'historical_source_suites_reexecuted':False,'prior313_not_reexecuted_by410':True}
main['binding_verification']={'current_publication_checks':j(R/'CURRENT_PUBLICATION_BINDING_CHECKS.json'),'whole_input_coverage':{'component':24,'gate':137,'context':31,'current_references':13,'actual_gate_packet':gate['packet_tree'],'actual_context_packet':context['packet_tree']},'complete_local_bodies_match_actual_git_tree':True,'fresh_remote_gate_reads':8,'fresh_remote_component_reads':6,'fresh_remote_context_main':True,'author_readback':{'commit':'98b19c79b5153e0b99f47a5878a293f56cf1cbcb','root':'research/checkpoints/f86-middle-eleven-twelve-through-seventeen-r92-custody-native-readback-20261225','files':{p.name:fp(p) for p in sorted((R/'author_readback').iterdir())}},'no_outside_gate_or_context_root_changes':True,'historical_suites_repeated':False}
main['current_changes']={'controller':'Exactly two custody-shape operations plus four actual retry task/route/claim substitutions; all functions match the checked correction component and the native loop remains exact 3921 bytes.','workflow':'Only one route-string replacement at seven exact occurrences; exporter, receipt schema, output prefix and 39 projected members remain exact.','provider':'All accepted63 object/manifest/provider bodies unchanged; exact historical INPUTS38_HANDOFF.json is added as a pinned custody input.','runtime':'Complete inventory and three execution helpers unchanged.','original_verifier':'Exact reviewed 19311-byte verifier unchanged and unexecuted; its complete reference loop now binds all13 current reference bodies.','scope':'63 accepted +6 modules +6 full endpoints +18 stages; graph69/106project/5Std; unchanged resources.','context':'Nine JSON field groups with exact full forward/inverse serialization, 13 complete references, closed first attempt separated from fresh zero-counter retry.'}
main['qualifications']=old['qualifications']+[
 'The prior 428-independent/218-author review missed the actual caller/callee original35 shape mismatch. Its receipt remains immutable historical evidence and is explicitly qualified by PRIOR_REVIEW_MISSED_CALL_SCHEMA.json.',
 'Current context uses UTF8 JSON while the prior context used ASCII-escaped JSON. Exact key order and serializer parameters are bound; both whole forward and inverse bytes are checked, with no source/type string changes.',
 'A reviewer-only forward serialization key-order predicate initially failed. Its code/report are retained; 32 successful records were reused and only the corrected predicate was evaluated. No candidate mutation resulted.',
 'The author corrected a DATA-only current63-versus-prior62 authority selector, with an exact retained inverse; the context, gate and verifier were unchanged.',
 'Frozen issuance timestamps establish the current retry identity only. Root must still verify its live fence and unused distinct route before activation.',
 'No runtime archive, original provider, controller, restorer, native stage, compact decoder or original verifier was invoked by this review.'
]
main['reviewer_history']={'historical_full_review':failure['historical_review'],'missed_actual_argument_schema':'PRIOR_REVIEW_MISSED_CALL_SCHEMA.json','component_path_selector_correction':j(R/'INDEPENDENT_ARGUMENT_REPAIR_DATA.json')['reviewer_path_correction'],'context_serialization_correction':j(R/'REVIEWER_CONTEXT_SERIALIZATION_CORRECTION.json'),'context_correction_result':j(R/'CONTEXT_CORRECTED_PREDICATE_RESULT.json'),'initial_failed_report':'history/context_serialization_initial/CURRENT_CONTEXT_INDEPENDENT_DATA.json','candidate_changes_requested':0,'all_earlier_history_retained_in':'history/PRIOR_INDEPENDENT_CONTROL_REVIEW.json'}
main['evidence']={'current_DATA':'INDEPENDENT_DATA_REPORT.json','author_reproductions':'author_reproduction/','binding_checks':'CURRENT_PUBLICATION_BINDING_CHECKS.json','gate':'gate/','context':'context/','component':'component/','historical_control_receipt':'history/PRIOR_INDEPENDENT_CONTROL_REVIEW.json','actual_Git_rows':['RETRY_LOCAL_WHOLE_ROWS.json','RETRY_CONTEXT_LOCAL_WHOLE_ROWS.json','WHOLE_COMPONENT_INPUTS.json'],'author_readback':'author_readback/'}
main['original_context_followup_contract']=copy.deepcopy(old['original_context_followup_contract'])
main['original_context_followup_contract']['original_context_is_current_6bc933']=True
main['original_context_followup_contract']['no_additional_review_layer_required_for_exact_own_receipt_binding']=True
put('INDEPENDENT_CONTROL_REVIEW.json',main)
put('INDEPENDENT_BINDINGS.json',{'schema':1,'candidate':candidate,'approved_context':context_desc,'current_claim':main['native_claim'],'component':{'commit':'296fd2bf4d47b8166549d4162f79a3c33d129138','packet_tree':'c0d061d5836b575358c80b96feea55816aaffed8'},'whole_gate_rows':j(R/'RETRY_LOCAL_WHOLE_ROWS.json'),'whole_context_rows':j(R/'RETRY_CONTEXT_LOCAL_WHOLE_ROWS.json'),'complete_component_rows':j(R/'WHOLE_COMPONENT_INPUTS.json'),'preserved_scope':'Full source/type/runtime evidence is byte-identical to the earlier genuine review; only the explicit custody, retry and context delta is newly assessed.','current_checks':{'independent':111,'author':835,'publication_bindings':14,'failed':0}})
put('INPUT_RECIPE.json',{'schema':1,'status':'SAVED_DATA_AND_AST_ONLY','checkers':[{'file':'checkers/CHECK_SAVED_ARGUMENT_REPAIR.py','count':41,'inputs':'Exact component/, historical gate input root, and already-saved prior/current original ZIPs at the execution paths embedded in the unchanged checker. Never fetch originals for this recipe.'},{'file':'checkers/CHECK_CURRENT_RETRY_CONTROLS.py','count':37,'inputs':'retry_gate/ = gate/, component/, issuance/ and the already-held historical gate root. The absolute historical root is recorded in the unchanged executed checker.'},{'file':'checkers/CHECK_CURRENT_RETRY_CONTEXT.py','count':33,'inputs':'retry_context/ = context/, retry_gate/ = gate/. The checker includes the recorded key-order correction.'}],'execution_root':str(R),'checker_source_policy':'Exact executed checker text is retained, including original local path bindings. Materialize the immutable tree aliases at those recorded DATA paths before optional reproduction. No project module may be imported or executed.','author_recipes':['component/DATA_INPUT_RECIPE.json','gate/CURRENT_RETRY_DATA_INPUT_RECIPE.json','context/CURRENT_CONTEXT_DATA_INPUT_RECIPE.json'],'actual_author_runs':[313,410,112],'old_suites_rerun':0,'current_corrected_predicate_only':'CONTEXT_CORRECTED_PREDICATE_RESULT.json','publication_checks':'CURRENT_PUBLICATION_BINDING_CHECKS.json'})
(P/'README.md').write_text('# Genuine current six-target R92 custody review\n\nThe immutable disabled gate 5d30f4d7 and context 6bc933da pass the bounded current control, original-code and context review. The actual failed caller supplied a promotion summary to a binder requiring original35. The repair now verifies and returns the exact historical custody projection; all 35 original records and preserved R92 archive, member, mode, trace and replay-key guards remain intact.\n\nThe earlier review missed that call-site schema relationship. Its 428 independent and 218 author records remain historical, with an explicit additive qualification. This review records 111 current independent predicates, exact single reproductions of 313 + 410 + 112 author records, and 14 current Git/publication bindings. No historical suite, controller, helper, native, decoder, original verifier or provider acquisition was executed.\n\nThe new route remains disabled. Six source/audit/type interfaces, 63 accepted objects, runtime inventory, 3,921-byte native loop, 19,311-byte original verifier and resource limits are unchanged. Root alone verifies the live lease and unused route, applies the exact four-field activation inverse, executes the stages and admits saved output. No native acceptance is asserted.\n')
print(json.dumps({'packet_directory':str(P),'own_files':len(list(P.rglob('*'))),'main':fp(P/'INDEPENDENT_CONTROL_REVIEW.json'),'independent':111,'author_records':835,'publication_bindings':14}))
