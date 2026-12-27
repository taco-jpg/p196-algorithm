"""Independent source/API text review; no Lean, subject, decoder or validator execution."""
from pathlib import Path
import hashlib
import json
import re

ROOT=Path('/workspace/scratch/41adaf5a294f')
OUT=ROOT/'finite_trace_label_source_independent'
IN=OUT/'input'
rows=[]

def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def save(name,obj):
 (OUT/name).write_text(json.dumps(obj,indent=2)+'\n')

def check(name,condition,evidence=None):
 row={'index':len(rows)+1,'name':name,'status':'PASS' if condition else 'FAIL'}
 if evidence is not None:row['evidence']=evidence
 rows.append(row)
 save('source_checks.json',rows)
 if not condition:raise AssertionError(name)

def code_only(s):
 # Literal nested Lean comment removal for lexical review, not elaboration.
 out=[];i=0;depth=0
 while i<len(s):
  if depth:
   if s.startswith('/-',i):depth+=1;i+=2
   elif s.startswith('-/',i):depth-=1;i+=2
   else:
    if s[i]=='\n':out.append('\n')
    i+=1
  elif s.startswith('/-',i):depth=1;i+=2
  elif s.startswith('--',i):
   j=s.find('\n',i);i=len(s) if j<0 else j
  else:out.append(s[i]);i+=1
 if depth:raise ValueError('unclosed comment')
 return ''.join(out)

source=(IN/'NativeFiniteTraceLabelAgreement.lean').read_bytes()
source_pin=pin(source)
check('current_source_external_pin',source_pin=={'bytes':6464,'sha256':'3f00a13643f15de9d3d6496f5e0a00dfb44e00889091c408caaed7a09a4a77a1','git_blob':'e443bc047e240ea85968af52e98e242f538fa534'},source_pin)
commit=json.loads((IN/'commit.json').read_text())
check('immutable_source_commit_tree_parent',commit['sha']=='889c3003bc3da224aec6933136e1485c6e22f0f5' and commit['tree']['sha']=='8c6abbc15400508b354f9d6e237ea981f63fce63' and [x['sha'] for x in commit['parents']]==['415a9354991082c32ab4b915a375505d7d25bbcb'])
directory=json.loads((IN/'source_directory.json').read_text());refs=json.loads((IN/'reference_tree.json').read_text())
check('reference_tree_complete',refs['sha']=='c3fe0d01429c32a1c6ea8913b51d6bd7d3e74308' and refs['truncated'] is False and len(refs['tree'])==3)
published={r['name']:{'git_blob':r['sha'],'bytes':r['size']} for r in directory if r['type']=='file'}
published.update({'reference/'+r['path']:{'git_blob':r['sha'],'bytes':r['size']} for r in refs['tree']})
check('exact_seven_source_and_reference_paths',len(published)==7 and len(directory)==5 and next(r for r in directory if r['name']=='reference')['sha']==refs['sha'])
input_pins={}
for path,expected in published.items():
 actual=pin((IN/path).read_bytes());input_pins[path]=actual
 check('published_input_identity/'+path,actual['git_blob']==expected['git_blob'] and actual['bytes']==expected['bytes'],actual)
text=source.decode();code=code_only(text)
request=json.loads((IN/'review_request.json').read_text());prep=json.loads((IN/'source_preparation.json').read_text())
namespace='Agent104.DFASafety.NativeCNF.NativeFiniteTraceLabelAgreement'
endpoints=[namespace+'.checked_trace_label_agreement',namespace+'.checked_labeled_cache_trace']
imports=['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace','P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteLabelAgreement']
check('exact_two_direct_imports',re.findall(r'^import (\S+)$',code,re.M)==imports)
check('exact_namespace_and_options',('namespace '+namespace) in code and code.rstrip().endswith('end '+namespace) and re.findall(r'^set_option .+$',code,re.M)==['set_option Elab.async false','set_option maxRecDepth 10000','set_option maxHeartbeats 4000000'])
check('exact_five_new_declarations',re.findall(r'^(?:structure|def|theorem) (\w+)',code,re.M)==['LabelCertificate','checkTraceLabels','checked_trace_label_agreement','checkLabeledCacheTrace','checked_labeled_cache_trace'])
check('no_placeholders_custom_axioms_or_bypass',re.search(r'\b(?:sorry|admit|axiom|unsafe|partial|implemented_by|extern|native_decide|run_tac)\b',code) is None and re.search(r'^\s*#(?:eval|reduce|print|check)\b',code,re.M) is None)
check('request_source_endpoints_exact',request['source']==source_pin and prep['source']==source_pin and request['endpoints']==prep['endpoints']==endpoints and prep['direct_imports']==imports)
finite=code_only((IN/'reference/NativeFiniteLabelAgreement.lean.txt').read_text())
cache=code_only((IN/'reference/NativeAcceptanceCacheTrace.lean.txt').read_text())
edge=code_only((IN/'reference/EdgeAcceptanceContinuation.lean.txt').read_text())
check('certificate_rows_cannot_supply_atoms','structure LabelCertificate where\n  source : List ObservedBinding\n  target : List ObservedBinding' in code and 'structure ObservedBinding where\n  key : PhysicalKey\n  value : Nat' in finite)
request_agreement='def RequestAgreement {N : Nat} (pool : PhysicalKey → Nat)\n    (label : Nat → Atom N) (w : Request) : Prop :=\n  AcceptanceAgreement pool label w.reversedLetters w.slot'
check('RequestAgreement_definitional_API',request_agreement in edge)
finite_signature='theorem checked_acceptance_label_agreement {N : Nat} (pool : PhysicalKey → Nat)\n    (label : Nat → Atom N) (rev : List (Fin 19)) (slot : Fin 11)\n    (certificate : List ObservedBinding)\n    (hcheck : checkAcceptanceLabels pool label rev slot certificate = true) :\n    AcceptanceAgreement pool label rev slot := by'
check('single_request_endpoint_signature_exact',finite_signature in finite)
check('event_fields_match_trace_uses','structure Event where\n  edge : Edge\n  sourceLookup : Option Nat\n  targetLookup : Option Nat' in cache and 'structure Request where\n  reversedLetters : List (Fin 19)\n  slot : Fin 11' in edge)
trace_def=code[code.index('def checkTraceLabels'):code.index('theorem checked_trace_label_agreement')].strip()
check('exact_length_and_order_recursion','| [], [] => true' in trace_def and '| event :: rest, certificate :: certificates =>' in trace_def and trace_def.count('| _, _ => false')==1 and 'checkTraceLabels pool label rest certificates' in trace_def)
check('ordered_source_then_target_same_pool_label','checkAcceptanceLabels pool label event.edge.source.reversedLetters\n        event.edge.source.slot certificate.source &&\n      (checkAcceptanceLabels pool label event.edge.target.reversedLetters\n        event.edge.target.slot certificate.target &&\n        checkTraceLabels pool label rest certificates)' in trace_def)
check('no_cache_or_duplicate_suppression_in_label_check',all(x not in trace_def for x in ['cache','erase','dedup','filter','sort','toFinset']))
induction=code[code.index('theorem checked_trace_label_agreement'):code.index('def checkLabeledCacheTrace')]
check('induction_covers_empty_and_cons_certificate_cases','induction events with' in induction and '| nil =>\n      intro _certificates _hcheck event hmember\n      cases hmember' in induction and '| nil => cases hcheck' in induction and '| cons certificate certificates =>' in induction)
check('head_agreements_and_tail_recursion_use_exact_arguments','certificate.source hparts.1' in induction and 'certificate.target hparts.2.1' in induction and 'exact ih certificates hparts.2.2 actual htail' in induction and 'rcases List.mem_cons.mp hmember with hhead | htail' in induction)
check('combined_finite_check_exact_conjuncts','cacheCheck pool cache &&\n    (checkReceiptedTrace pool cache events &&\n      checkTraceLabels pool label events certificates)' in code)
check('cache_exact_endpoint_API_matches','theorem checked_cache_trace_exact (N : Nat) (pool : PhysicalKey → Nat)\n    (cache : NumericCache) (events : List Event)\n    (hcache : cacheCheck pool cache = true)\n    (hcheck : checkReceiptedTrace pool cache events = true)' in cache and 'checked_cache_trace_exact N pool cache events hparts.1 hparts.2.1' in code)
check('cache_assignment_endpoint_key_premise_exact','(hkeys : ∀ event ∈ events,\n      RequestAgreement pool label event.edge.source ∧\n        RequestAgreement pool label event.edge.target)' in cache and '(checked_trace_label_agreement pool label events certificates hparts.2.2)' in code)
check('same_assignment_endpoint_arguments_exact','exact checked_cache_trace_preserves_same_assignment M hc rc x pool label\n    cache events hparts.1 hparts.2.1\n    (checked_trace_label_agreement pool label events certificates hparts.2.2)\n    old hold' in code)
check('closedness_and_old_satisfaction_still_explicit','(hc : Closed M)' in code and '(hold : Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label) old)' in code and 'Std.Sat.CNF.Sat (truthAssignment (Meaning M rc x) ∘ label)\n      (old ++ numericTraceDelta N pool cache events)' in code)
check('same_ordered_delta_native_final_cache_conclusion','numericTraceDelta N pool cache events =\n      traceDelta N pool (forgetValues cache) (events.map Event.edge) ∧\n    checkNativeTrace (forgetValues cache) (events.map Event.edge) = true ∧\n    cacheCheck pool (finalNumericCache cache events) = true ∧' in code)
check('no_existential_reselection_or_new_allocator',not re.search(r'\b(?:choose|Classical\.choose|Exists|IDPool|allocate)\b|∃',code))
check('source_only_actual_slots_remain_null',prep['source_compiler_calls']==prep['source_proof_calls']==0 and prep['execution_authorized'] is False and all(prep[k] is None for k in ['actual_object','actual_compile_receipt','actual_kernel_receipt','actual_imported_axiom_receipt']) and request['compiled'] is False)
locator_bytes=(ROOT/'finite_trace_label_agreement_preparation/completed_inherited_locator_inventory.json').read_bytes()
locator_pin=pin(locator_bytes)
check('Root_dependency_locator_receipt_external_pin',locator_pin['bytes']==68361 and locator_pin['sha256']=='cb1611cdf7d92f07644b62c632759ea361d800de640ff38ff93ac2640bee5e8c')
locators=json.loads(locator_bytes)
check('Root_dependency_union_adopted_no_replay',locators['counts']['inherited_modules']==36 and locators['counts']['git_blob_objects']==8 and locators['counts']['artifact_member_objects']==28 and locators['counts']['prospective_imports']==38 and locators['counts']['prospective_target_closure']==39,{'shared31_source_object_comparisons_replayed':0,'locator36_comparisons_replayed':0})
findings=[
 {'topic':'Definitional API conversion','finding':'RequestAgreement pool label w is exactly AcceptanceAgreement pool label w.reversedLetters w.slot. Each application of the accepted finite endpoint has the required definitional result; no new semantic atom or assignment is chosen.'},
 {'topic':'Trace induction','finding':'The empty-event membership branch is impossible. A nonempty event list with an empty certificate list reduces to false=true. In the cons/cons branch Bool.and_eq_true gives source, target and tail checks; membership splits into the head or tail. The two head agreements and the induction hypothesis cover all events.'},
 {'topic':'Length, order and duplicates','finding':'The checker consumes exactly one source/target certificate pair for each event and succeeds at the terminal branch only when both lists are empty. No filtering, sorting, deduplication or cache-dependent certificate omission occurs. Equal events remain separate positions.'},
 {'topic':'Conservative cache-hit coverage','finding':'checkTraceLabels has no cache parameter and invokes the accepted full per-request label check for both endpoints at every position. It can require keys that were not looked up in a cached execution; this is a sufficient certificate, not a claim of minimality or runtime lookup order.'},
 {'topic':'Combined endpoint','finding':'The same hcheck supplies initial numeric-cache coherence, native admission/receipt consistency and finite labels. checked_cache_trace_exact supplies the ordered delta equality, native-trace check and final numeric-cache coherence; checked_cache_trace_preserves_same_assignment uses the newly derived RequestAgreement premise.'},
 {'topic':'Retained premises and limits','finding':'The supplied M, Closed M, rc, x, pool, label, cache, events, old CNF and its original satisfying assignment are retained. Actual Python trace capture, final-pool authenticity and old satisfiability remain external premises. No allocator correctness, full native encoder equivalence, enablement or P196 resolution follows from this module alone.'},
 {'topic':'Elaboration status','finding':'The source-level arguments and imported declaration interfaces agree. This review does not run Lean or establish compiled elaboration. Strict compilation, same-object kernel replay and fresh exact endpoint axiom audits remain required after both imports have genuine FULL records.'},
]
save('source_API_findings.json',findings)
save('source_input_manifest.json',{'source_commit':commit['sha'],'source_tree':commit['tree']['sha'],'files':[{'path':k,**v} for k,v in sorted(input_pins.items())],'dependency_locator_receipt':locator_pin,'all_prior_source_proofs_and_validators_replayed':0})
review={
 'schema':'p196-native-finite-trace-label-independent-source-API-review-v1',
 'status':'PASS_NATIVE_FINITE_TRACE_LABEL_SOURCE_API_REVIEW',
 'reviewer':'cache_publication_preparation41ada','source_author':'Root41ada',
 'source_commit':commit['sha'],'source_tree':commit['tree']['sha'],
 'source_prefix':'reproduction/actual196_native_finite_trace_label_agreement_41ada/source_0001',
 'module':'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteTraceLabelAgreement',
 'source':source_pin,'direct_imports':imports,'endpoints':endpoints,'endpoint_count':2,
 'source_only':True,'compiled':False,'full_kernel_acceptance':False,'execution_authorized':False,
 'actual_object':None,'actual_compile_receipt':None,'actual_kernel_receipt':None,'actual_imported_axiom_receipt':None,'actual_axioms':None,
 'new_source_comparisons':len(rows),'current_passes':len(rows),'current_failures':0,
 'exact_source_paths':7,'import_API_aliases':{k:v for k,v in input_pins.items() if k.startswith('reference/')},
 'findings':findings,
 'same_pool':True,'same_label':True,'same_old_assignment':True,'exact_certificate_list_matching':True,'duplicate_event_positions_preserved':True,'cache_hit_label_coverage_retained':True,
 'remaining_external_premises':['Closed M','Actual successful Python trace capture','Authenticity of the supplied final pool, cache and caller label','Satisfaction of the old CNF under the same supplied assignment'],
 'compile_gate':{'imports':38,'target_closure':39,'inherited_modules':36,'direct_imports_requiring_genuine_FULL':imports,'dependency_locator_receipt':locator_pin,'old_import_recompile_authorized':False},
 'prior_work_adopted_without_replay':['Accepted finite single-request label checker','Accepted numeric cache-trace exact-delta and same-assignment API','Root shared31 exact source/object agreement','Root36 inherited locator receipt'],
 'all_calls':{k:0 for k in ['original_log_acquisition','decoder_invocation','archive_fetch','Lean','compiler','proof_runtime','subject_execution','old_validator_replay','prior_proof_replay','activation','ref_mutation']},
 'whole_native_encoder_equivalence':False,'native_enablement':False,'P196':'UNRESOLVED',
 'artifacts':{}
}
for n in ['review_source_text.py','source_checks.json','source_API_findings.json','source_input_manifest.json']:
 review['artifacts'][n]=pin((OUT/n).read_bytes())
save('independent_source_API_review.json',review)
print(json.dumps({'status':review['status'],'checks':len(rows),'review':pin((OUT/'independent_source_API_review.json').read_bytes())}))
