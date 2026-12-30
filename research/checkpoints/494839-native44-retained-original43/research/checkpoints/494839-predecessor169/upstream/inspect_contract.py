"""Saved-record/API projection only. No recurrence, search, or source execution."""
from pathlib import Path
import json, hashlib, collections, re
R=Path('/workspace/scratch/494839441414');W=Path(__file__).parent
def pin(v):
 b=v.encode() if isinstance(v,str) else v
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(n,d):
 t=json.dumps(d,ensure_ascii=False,indent=2)+'\n';(W/n).write_text(t);return pin(t)
checks=[]
def check(n,v):
 checks.append({'id':n,'pass':bool(v)})
 if not v:raise AssertionError(n)
front_path=R/'semantic_third79_certificate_preparation/root11_saved_frontier/RESULT.json'
front_bytes=front_path.read_bytes();front=json.loads(front_bytes)
check('exact_saved_frontier',pin(front_bytes)['git_blob']=='a51c849f195208c4bfc7ed6879fa102cc6cfa912')
third_path=R/'root_third_column_execution/RESULT_DATA.json';third_bytes=third_path.read_bytes();third=json.loads(third_bytes)
check('exact_third_input',pin(third_bytes)==front['input_third'])
flat_path=R/'frontier_third_column_preparation/inputs/flat.json';flat_bytes=flat_path.read_bytes();flat=json.loads(flat_bytes)
check('exact_flat_input',pin(flat_bytes)==front['input_flat'])
stage22=next(s for s in flat['source_stages'] if s['phase']==22)['states']
details_path=R/'semantic_stronger79_data_review/DECISION_AND_ROOT_COMPARISON.json';details_bytes=details_path.read_bytes();details=json.loads(details_bytes)
check('exact_closed_decision_comparison',pin(details_bytes)==front['input_decisions'])
candidate_path=R/'semantic_stronger79_data_review'/details['candidate_comparison']['path']
check('exact_closed_candidate_comparison',pin(candidate_path.read_bytes())=={k:details['candidate_comparison'][k] for k in ['git_blob','bytes','sha256']})
wanted={tuple(k) for root in front['roots'] for k in root['decision_keys']};saved={};offset=0
with candidate_path.open('rb') as f:
 for line in f:
  d=json.loads(line);key=tuple(d['key'])
  if key in wanted:
   check('candidate_unique.'+str(key),key not in saved)
   saved[key]=(d,{'start_byte':offset,'end_byte':offset+len(line),'bytes':len(line),'sha256':hashlib.sha256(line).hexdigest()})
  offset+=len(line)
check('all47_context_rows',len(saved)==len(wanted)==47)
preimages={d['preimage']:d for d in third['incoming_preimages']};contexts={d['id']:d for d in third['incoming_contexts']};decisions={(d['preimage'],d['future']):d for d in third['future_decisions']};joins=[]
for root in front['roots']:
 for key0 in root['decision_keys']:
  key=tuple(key0);c,loc=saved[key];p=preimages[key[0]];context=contexts[c['same_context']]
  check(str(key)+'.parameter',p['parameter']==root['parameter'])
  check(str(key)+'.same_context',c['same_context']==p['context'])
  check(str(key)+'.same_c21_low21',(context['c21'],context['low21'])==(p['c21'],p['low21']))
  original=decisions[key];bits=original['carries']
  check(str(key)+'.same_forced_code',len(bits)==3 and all(bit in [0,1] for bit in bits) and c['forced_code']==bits[0]+2*bits[1]+4*bits[2])
  check(str(key)+'.complete_closed_candidates',c['audited_prefix_length']==c['source_candidate_count']==len(c['records']))
  check(str(key)+'.closed_negative_labels',all(record[1]==0 for record in c['records']))
  prefix=stage22[p['old_index']]
  check(str(key)+'.phase22_length12',len(prefix)==12)
  check(str(key)+'.same_output_coordinates',prefix[10:12]==root['parameter'][2:])
  check(str(key)+'.same_phase21_V',p['row21'][9]==root['parameter'][0])
  check(str(key)+'.bounded_carries',p['c21'] in [0,1] and p['low21'] in [0,1])
  reason_counts=dict(collections.Counter(record[2] for record in c['records']))
  joins.append({'parameter':root['parameter'],'decision_key':key0,'future_identifier':key[1],'preimage_id':p['preimage'],'old_index':p['old_index'],'row21_take12':p['row21'],'row22_take12':prefix,'c21':p['c21'],'low21':p['low21'],'same_context_id':p['context'],'forced_code':c['forced_code'],'forced_bits_c22_c23_c24':bits,'source_candidate_count':c['source_candidate_count'],'all_saved_labels_negative':True,'saved_label_counts':reason_counts,'exact_saved_candidate_line':loc,'complete_preimage_record_pin':pin(json.dumps(p,separators=(',',':'),ensure_ascii=False)),'incoming_context_triplets':len(context['triples']),'same_actual_context_membership_proved':False})
root_summary=[{'parameter':r['parameter'],'decision_keys':r['decision_keys'],'phase53_count':len(r['phase53_obligations']),'fresh_early_nodes':r['fresh_saved_nodes_before_or_at53'],'inherited_initial_negative_labels':r['inherited_initial_negative_reasons'],'inherited_or_rejected_stopping_labels':r['inherited_negative_or_rejected_links']} for r in front['roots']]
check('3_direct_phase53_roots',sum(r['phase53_count']>0 for r in root_summary)==3)
check('8_other_early_roots',sum(r['phase53_count']==0 for r in root_summary)==8)
joinpin=save('SAME_CONTEXT_RECORDS.json',{'schema':'p196-selected220-same-actual-context-contract-records-v1','status':'EXACT_SAVED_METADATA_PROJECTION_NOT_A_FORMAL_MEMBERSHIP_PROOF','frontier':pin(front_bytes),'closed_candidate_comparison':details['candidate_comparison'],'third_input':pin(third_bytes),'records':joins,'count':47,'roots':root_summary,'distinct_preimages':len({r['preimage_id'] for r in joins}),'same_context_membership_obligation':'For an actual cap in the original15 regime with width15, prove that its single Q21 prefix, its actual H21(12), its actual L21(12), the same Q22/Q23/Q24 carries, and its actual Q22 extras belong to one corresponding retained record. A numerical JSON index is not an existential witness until this coverage theorem is proved.','no_transition_evaluation':True,'no_incoming_enumeration':True})
api=json.loads((W/'reference/BRIDGE_API.json').read_text());peer=json.loads((W/'reference/BRIDGE_PEER.json').read_text());source=(W/'reference/ThreeColumnFiveRowCarrySupport.lean.txt').read_text()
check('existing_bridge_source',pin(source)==peer['subject'])
check('existing_bridge_API',pin((W/'reference/BRIDGE_API.json').read_bytes())==peer['full_api'])
own={x['name']:x for x in api['own_declarations']}
for n in ['RowFacts','CorrelatedFiveRows','caps_phase20_low_twelve_three_column_correlated_carries']:
 d=own[n];check('reused_API.'+n,d['full'] in source and all(pin(d[k])==d[k+'_pin'] for k in ['full','type','body']))
check('explicit_width15_retained','15≤width →' in own['caps_phase20_low_twelve_three_column_correlated_carries']['type'])
check('code_order_exact','c22+2*c23+4*c24=' in own['CorrelatedFiveRows']['full'])
maps=[
 {'module':'P196.W20ScalarT240.ThreeColumnFiveRowCarrySupport','source':peer['subject'],'peer':pin((W/'reference/BRIDGE_PEER.json').read_bytes()),'theorems':['caps_three_column_row_facts','caps_phase21_three_column_correlated_carries','caps_phase20_low_twelve_three_column_correlated_carries'],'supplies':'Actual row bounds, linked high carries, original15 prefix, identical row/base, eight exact partial edges, same-context code c22+2*c23+4*c24.','does_not_supply':'Membership in the146 preimages, four saved incoming context tables,47 selected decision rows, or an early53 finite forest.'},
 {'module':'P196.W20ScalarT240.PersistentThirdColumnSupport','source':pin((W/'reference/PersistentThirdColumnSupport.lean.txt').read_bytes()),'theorems':['three_projection','caps_three_extra_prefix'],'supplies':'Three adjacent actual extras and their own depth15 carry, shorter projections, and the exact raw actual successor prefix. No new generic carry supplier is needed.'},
 {'module':'P196.W20ScalarT240.Terminal20TwelvePhase27Guard','source':pin((W/'reference/Terminal20TwelvePhase27Guard.lean.txt').read_bytes()),'theorems':['caps_phase20_low_twelve_phase27_prefix'],'supplies':'The required actual full phase27 seven-prefix from the original hypotheses.'},
 {'physical_source':'PersistentColumnGuards.lean.txt','source':pin((W/'reference/PersistentColumnGuards.lean.txt').read_bytes()),'theorems':['caps_persistent_one_column_guards'],'supplies':'All31 actual phase23..53 guards on the one-column prefix under width13, derived phase27 prefix and the retained phase36 premise. The three-depth transport uses this same one-column projection.'},
 {'module':'P196.W20ScalarT240.PrefixTreeThreeDepth','source':pin((W/'reference/PrefixTreeThreeDepth.lean.txt').read_bytes()),'theorems':['caps_triple_forward_mem','caps_three_depth_forward_mem'],'supplies':'Actual phase22..52 transport with separate actual carries at depths k-2,k-1,k; the concrete finite source/destination memberships and checker claims remain required.'},
 {'module':'P196.W20ScalarT240.Terminal53Stronger79LateDeltaActual','source':{'git_blob':'f90c7fa69bdf164fa8302122c7272b4893fdc7fa','bytes':943,'sha256':'39b2a061255641ea859b55b7ba04c6552de91b56434988274dac5a29575ef23e'},'peer':'8475d3c5219aaa817cc66e2434aa53bc4fc33362','theorems':['caps_selected53_excluded'],'supplies':'Actual phase53 prefix exclusion for the exact220 list under caps, base0/80/160 and explicit width15.'}
]
map_pin=save('REUSED_SUPPLIERS.json',{'schema':'p196-selected220-upstream-exact-supplier-map-v1','records':maps,'original15_full_statement':own['caps_phase20_low_twelve_three_column_correlated_carries']['type'],'original15_full_statement_pin':own['caps_phase20_low_twelve_three_column_correlated_carries']['type_pin'],'no_new_generic_supplier_authored':True,'source_review_reuse_not_reaudit':True,'dependency_qualification':'The41f numerical bridge remains unchanged and source-reviewed. Its five-row soundness dependency has separate proof-only de6d repair with peer a73b; no new native acceptance is inferred. All current native scopes remain unchanged.'})
report=save('REPORT.json',{'schema':'p196-selected220-upstream-membership-gap-report-v1','status':'CONCRETE_SAME_CONTEXT_CONTRACT_IDENTIFIED_FINITE_OBLIGATIONS_PENDING','source_record_projection':joinpin,'supplier_map':map_pin,'already_available':'The exact41f bridge already provides the original15 numerical/carry facts with explicit width15. Reuse it and the6f23 actual-prefix projection directly; a duplicate generic supplier would not establish saved-list membership.','required_finite_obligations':[
 {'id':'incoming_actual_cover','required_statement':'Under the original15 hypotheses and15<=width, if the actual(V,K,x,y) is one of the11 targets, its single actual Q21.take12,H21(12),L21(12),Q22.take12,H22(12),H23(12),H24(12) must match one of the47 retained same-context records. Any omitted predecessor must be separately contradicted by a retained formal certificate.','existing_support':'41f returns the actual prefix and correlated carries; d432 supplies the exact phase21 partialRaw identity. Neither asserts membership in a saved enumerated table.'},
 {'id':'actual_extra_cover','required_statement':'The actual Q22 entries12,13,14, derived from the same Q21 extras and H21(15), must be covered by the selected candidate_indices for that identical context. Preserve c21 and low21 and the exact forced code order.','existing_support':'6f23 gives actual bounds/projections/raw successor; the saved context enumeration is data evidence, not an already supplied Lean membership theorem.'},
 {'id':'early_saved_certificate','required_statement':'Supply complete finite full-partialEdgeB and guard implications for the phase22..52 state families, retaining the forced carry checks at22..24. Every inherited negative exit needs a concrete theorem or a source-bound membership in an already certified negative forest. SAVED_PREFIX_EDGE_ABSENT must remain a complete implication rather than an asserted mathematical rejection.','existing_support':'Existing f74 three-depth actual transport and f1b guard bundle can consume such certificates. A memo Boolean or exact JSON key alone does not instantiate either theorem.'},
 {'id':'late_handoff','required_statement':'Every remaining actual phase53 seven-prefix must belong to selected53. Then apply caps_selected53_excluded directly. The eight roots with zero selected53 frontier still require their earlier negative certificates; they are not discharged by the late theorem.','existing_support':'Selected22053-source packet is independently source-reviewed at8475d3; old63 proof-only dependency overlay is independently reviewed at557aca. Native acceptance remains unclaimed.'}
 ],'root_counts':{'targets':11,'same_context_decisions':47,'selected_fresh_nodes_before_or_at53':217419,'direct_phase53_roots':3,'roots_stopping_earlier':8,'selected53_union':220},'width_qualification':'Original15 denotes the15 original binders. Width15 is still an additional explicit condition supplied in the existing bridge conclusion; no theorem deriving15<=width from those original binders is claimed.','no_global_exclusion_claim':True,'query_calls':0,'incoming_enumeration_calls':0,'transition_calls':0,'native_calls':0})
comparison=save('COMPARISON.json',{'schema':'p196-selected220-upstream-metadata-comparison-v1','checks':checks,'count':len(checks),'all_pass':True,'new_mathematical_classifications':0,'scope':'Exact saved references, per-context joins and complete existing API intervals only.'})
files=[{'path':str(p.relative_to(W)),**pin(p.read_bytes())} for p in sorted(W.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json','PUBLICATION.json']]
index=save('INDEX.json',{'schema':'p196-selected220-upstream-contract-index-v1','files':files})
handoff=save('HANDOFF.json',{'status':'EXISTING_SUPPLIER_IDENTIFIED_WITH_EXPLICIT_REMAINING_FINITE_GAP','report':report,'records':joinpin,'supplier_map':map_pin,'comparison':comparison,'index':index,'new_Lean_sources':0,'query_calls':0,'native_calls':0})
print(json.dumps({'report':report,'records':joinpin,'supplier_map':map_pin,'comparison':comparison,'index':index,'handoff':handoff,'checks':len(checks),'distinct_preimages':len({r['preimage_id'] for r in joins})},indent=2))
