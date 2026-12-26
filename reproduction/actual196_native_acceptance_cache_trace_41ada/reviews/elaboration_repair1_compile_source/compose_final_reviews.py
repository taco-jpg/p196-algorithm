"""Compose completed source-only evidence; never rerun any comparison program."""
import copy
import hashlib
import json
from pathlib import Path

B=Path(__file__).resolve().parent
D=B.parent/'cache_trace_elaboration_repair1_independent_decoder'
I=json.loads((B/'inputs/input_index.json').read_text())
R={r['alias']:r for r in I['rows']}
P='author/construction_0001/packet/'
def data(alias):return json.loads((B/R[alias]['retained_path']).read_text())
def pinfile(path):
 b=path.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def pin(path,prefix=P):return {k:R[prefix+path][k] for k in ('bytes','sha256','git_blob')}
def write(name,value):
 p=B/name
 if p.exists():raise RuntimeError('Frozen output exists: '+name)
 p.write_text(json.dumps(value,ensure_ascii=False,indent=2)+'\n');return {'path':name,**pinfile(p)}

a=json.loads((B/'results/custody_and_six_derivatives_0001.json').read_text())
b=json.loads((B/'results/current_bindings_0001.json').read_text())
c=json.loads((D/'comparison_result.json').read_text())
dc=json.loads((D/'decoder_review_candidate.json').read_text())
if a['summary']!={'total':942,'passed':942,'failed':0} or b['passed']!=698 or b['failed']!=0 or dc['new_comparisons']!={'total':133,'passed':133,'failed':0}:
 raise RuntimeError('Completed result summaries disagree; no accepted review may be composed')
peer=data('author/PEER_REQUEST.json');plan=data(P+'plan.json')
source_commit=peer['reviewed_source_commit']
prefix='reproduction/actual196_native_acceptance_cache_trace_41ada/reviews/elaboration_repair1_compile_source'
evidence={
 'custody_and_six_derivatives':{'path':'results/custody_and_six_derivatives_0001.json',**pinfile(B/'results/custody_and_six_derivatives_0001.json'),'total':942,'passed':942,'failed':0},
 'current_bindings':{'path':'results/current_bindings_0001.json',**pinfile(B/'results/current_bindings_0001.json'),'total':698,'passed':698,'failed':0},
 'decoder_producer':{'path':'decoder/comparison_result.json',**pinfile(D/'comparison_result.json'),'total':133,'passed':133,'failed':0},
 'input_index':{'path':'inputs/input_index.json',**pinfile(B/'inputs/input_index.json'),'exact_aliases':303,'distinct_raw_bodies':253},
 'author_publication_readback':{'path':'author_postpublication/publication_0001/publication_readback.json',**pin('publication_0001/publication_readback.json','author/'),'adopted_comparisons':227,'replayed':False},
 'author_delta_checks':{'alias':'author/author_delta_checks_0001/comparisons.json',**pin('author_delta_checks_0001/comparisons.json','author/'),'adopted_comparisons':340,'replayed':False}}
programs=a['observations']['main_programs']+['print_retained_diagnostics.py','owned_decoder/decode_owned_original.js']
program_pins=[{'path':f,**pin(f),'derivation':{'path':'derivations/'+f+'.json',**pin('derivations/'+f+'.json')}} for f in programs]
adoption={'accepted_donor_commit':'541787689f498659ccad891c61a189a95e0f5f2e','accepted_peer_commit':'e4e75062621ebfaaf3dae6db9c78d7530e7bb7b1',
 'operations':pin('reference/accepted_recipe_operations_review.json'),'decoder':dc['accepted_parent_review'],
 'retained_without_replay':peer['retained_without_replay'],'all_previous_passes_retained':True,
 'Root_source_API_initial_selector_failures':4,'Root_source_API_retained_passes':174,'Root_source_API_corrected_selectors':4,
 'Root_source_API_current_passes':178,'author_publication_origin_corrections':2,
 'origin_correction':{'path':'author_postpublication/publication_preparation_0002/origin_correction.json',**pin('publication_preparation_0002/origin_correction.json','author/')},
 'accepted_historical_findings':dc['adopted_historical_findings']}
closed=data(P+'reference/repair1_source/original_failure_binding.json')
closed_summary={k:closed[k] for k in ['source_commit','run_id','job_id','attempt','custody_commit','root_failure_commit','independent_failure_review','original_source','compiler_status','returncode','source_errors','object','compiled_only_report','original_intake_closed','original_log_requests','decoder_invocations','original_artifact_reads','no_original_retry_authorized']}
closed_summary.update(scope='ADOPTED_CLOSED_PRIOR_ORIGINAL_METADATA_ONLY',new_original_reads=0,new_decoder_calls=0,reopened=False)
common={'reviewed_commit':source_commit,'reviewed_tree':peer['root_tree'],'reviewed_owned_tree':peer['source_tree'],
 'reviewed_prefix':peer['source_prefix'],'reviewed_sole_parent':'fcbbb5e3ff3d5d94fd8e0a880ebb896e05914b0a',
 'review_publication_prefix':prefix,'source_only':True,'execution_authorized':False,'activation_owner':'Root','original_intake_owner':'Root',
 'current_mathematical_source':{'commit':peer['current_Lean_source_commit'],**pin('compile_source/NativeAcceptanceCacheTrace.lean.txt')},
 'accepted_current_source_API':{'commit':peer['current_Root_API_commit'],**pin('reference/repair1_source_API.json')},
 'source_manifest':{'path':'source_manifest.json',**pin('source_manifest.json')},'operations_request':{'path':'review_request.json',**pin('review_request.json')},
 'plan':{'path':'plan.json',**pin('plan.json')},'program_sources':program_pins,
 'comparison_evidence':evidence,'adopted_evidence':adoption,'prior_original_failure':closed_summary,
 'actual_source_commit':None,'actual_run_id':None,'actual_job_id':None,'actual_attempt':None,
 'actual_log_sha256':None,'actual_log_bytes':None,'actual_artifact_id':None,'actual_artifact_sha256':None,
 'actual_binding_review':None,'actual_compile_receipt':None,'actual_object':None,'actual_compiled_only_report':None,
 'target_compiled':False,'full_kernel_acceptance':False,'mathematical_acceptance':False,
 'subject_calls':0,'compiler_calls':0,'proof_calls':0,'decoder_evaluations':0,'decoder_invocations':0,'producer_calls':0,'fixture_calls':0,'runtime_calls':0,
 'original_calls':0,'accepted_validator_replays':0,'author_validator_replays':0,'completed_comparisons_replayed':0,
 'ref_mutations':0,'activation_calls':0,'source_blockers':[],'P196':'UNRESOLVED'}
ops={'schema':'p196-independent-native-acceptance-cache-trace-elaboration-repair1-operations-review-v1','reviewer':'/root/factored_ops_audit',**b['consumer_candidate'],**common,
 'required_consumer_fields':58,'all_required_consumer_fields_present':True,
 'independent_operations_checks':1640,'independent_decoder_checks':133,'combined_new_checks':1773,'all_new_checks_pass':True,
 'new_data_comparison_groups':{'custody_six_derivatives':942,'current_bindings':698,'decoder_producer':133},
 'direct_program_derivatives':8,'literal_operations':43,'literal_substitutions':62,
 'unchanged_python_function_spans':len(a['observations']['unchanged_python_spans']),
 'five_decoder_helpers_and_separate_whole_input_guard_unchanged':True,
 'source_path_identities':203,'evidence_path_identities':13,'manifest_rows':201,'manifest_exclusions':['source_manifest.json','review_request.json'],
 'checkout_tree':plan['checkout_payload_tree'],'checkout_payload_bytes':plan['checkout_payload_bytes'],'maximum_checkout_payload_bytes':plan['checkout_maximum_payload_bytes'],
 'current_provider_runtime_availability_asserted':False,'current_provider_data_reads_before_review_freeze':10,
 'operations_acceptance_scope':'CURRENT IMMUTABLE SOURCE PACKET ONLY. This record is not a compile receipt, proof acceptance, activation, or permission to retrieve a future original.',
 'findings':[
  'Eight exact forward/inverse source derivatives retain the accepted donor controls and all 42 replaced/removed donor bodies.',
  'The new dependency guard consumes the accepted 19540-byte repair API, seven canonical API-input hashes, and closed prior failure metadata. Historical target fields in accepted import evidence are explicitly scoped.',
  'All 68 original import destinations and complete locators are retained. The 90-entry restoration/protection map retargets only auxiliary namespace fields and two metadata payloads; target-inclusive protection remains 91.',
  'The current coordinator consumes all 20 dispatch digests. Its two postcompile source-size guards use 19540. The final review binds the exact published manifest, while the prepublication self-reference slot remains explicitly null.',
  'The first prospective new target command stays fixed at 60 seconds, 8 GiB, one Lean thread, 262144 KiB stack, and fatal warnings. The inherited 1200-second helper ceiling is explicitly historical and is not the attempt budget.',
  'Current source and decoder custody bind operations commit 9856103a72eda92b0d71a9c72c93ad390d2cc312, not the mathematical source commit or this later archival companion.']}
ops_pin=write('independent_hosted_review.json',ops)
decoder={k:copy.deepcopy(dc[k]) for k in peer['required_decoder_review_fields']}
decoder.update(common)
decoder.update(schema='p196-independent-native-acceptance-cache-trace-elaboration-repair1-decoder-review-v1',reviewer='/root/factored_ops_audit',
 required_consumer_fields=20,all_required_consumer_fields_present=True,
 delegated_source_review={'path':'decoder/decoder_review_candidate.json',**pinfile(D/'decoder_review_candidate.json'),'reviewer':dc['reviewer'],'exact_original_retained':True},
 independent_operations_review=ops_pin,source_custody_verified=True,source_custody_check_group=evidence['custody_and_six_derivatives'],
 independent_decoder_checks=133,combined_new_checks=1773,all_new_checks_pass=True,
 hosted_source_commit=source_commit,decoder=dc['decoder'],producer=dc['producer'],decoder_contract=dc['decoder_contract'],decoder_request=dc['decoder_request'],
 stdout_export_contract=dc['stdout_export_contract'],direct_derivations=dc['direct_derivations'],whole_input_guard=dc['whole_input_guard'],
 original_log_acquisition_limit=1,decoder_invocation_limit=1,actual_binding_required_before_any_intake=True,source_review_grants_intake_permission=False,
 findings=['The 23 ordered roles, namespace and protocol derivatives match the exact current producer. Five helpers and the separate 566-byte UTF-8 guard remain unchanged.',
 'The 64 MiB whole-original UTF-8 bound precedes splitting and JSON, rejects unpaired UTF-16 surrogates, and retains 2 MiB per file, 8 MiB total, and 3072-byte chunks.',
 'The prepublication contract source-commit slot is explicitly null. This exact postpublication review binds the current immutable operations commit; all actual future execution and intake fields remain null.'])
decoder_pin=write('independent_owned_decoder_review.json',decoder)
readme='''# CacheTrace elaboration-repair1 independent source review

Operations and matching decoder source are accepted at immutable commit 9856103a72eda92b0d71a9c72c93ad390d2cc312.

The completed independent evidence comprises 942 custody/six-program checks, 698 current binding checks, and 133 decoder/producer checks: 1,773 PASS, zero FAIL. No completed check was rerun. The author 340 delta checks and 227 publication checks remain adopted exact records. All accepted prior reviews and failure histories remain retained.

The two consumer files bind the original source commit, exact current manifest/plan/program bytes, 34 accepted imports, 35-module closure, four endpoints, 90 prior protections plus the target, and the unchanged resource limits. They are source-only records; mathematical acceptance, actual compile/run/object/receipt bindings, activation and original intake are not granted. P196 remains UNRESOLVED.

inputs/input_index.json maps 303 exact input aliases to 253 raw bodies. author_postpublication contains readable aliases for the exact previously local author receipts and preparation history. decoder preserves all 16 delegate artifacts, including its unchanged original candidate, methods, results and intermediate source-text bodies. Provider responses are ordinary source-publication metadata only. No original log, decoder output, archive, runtime or binary proof artifact was retrieved.

The methods are new data comparisons. Do not execute any retained subject, author checker, accepted validator, producer or decoder; do not rerun completed comparisons. The exact previous closed original remains one log acquisition, one decoder invocation, zero archives.

The inherited descriptive observations remain preserved: old incomplete-stage snapshots are historical; the unchanged restorer's THREE_ORIGINAL_ARTIFACTS_MATCH caption describes two actual artifact descriptors and is not used as a count guard. Neither observation is a new execution result.
'''
(B/'README.md').write_text(readme)
print(json.dumps({'operations':ops_pin,'decoder':decoder_pin,'combined_new_checks':1773,'source_only':True},indent=2))
