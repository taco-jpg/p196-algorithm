#!/usr/bin/env python3
"""Assemble review evidence only; no subject or mathematical execution."""
import pathlib,json,hashlib
R=pathlib.Path('/workspace/scratch/494839441414/semantic_sparse_four_finite_review')
A=pathlib.Path('/workspace/scratch/494839441414/frontier_third_negative_certificate')
def pin(b):
    if isinstance(b,str):b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(pathlib.Path(p).read_text())
def filepin(p):return pin(pathlib.Path(p).read_bytes())
components=[
 ('actual_sources','ACTUAL_SOURCE_COMPARISON.json','check_count'),
 ('finite_source_identity','SOURCE_IDENTITY_COMPARISON.json','checks'),
 ('finite_complete_bodies','BODY_TEMPLATE_COMPARISON.json','checks'),
 ('saved_negative_lineage','SAVED_LINEAGE_COMPARISON.json','checks'),
 ('helper_and_provenance','HELPER_PROVENANCE_COMPARISON.json','check_count'),
 ('final_author_packet','FINAL_AUTHOR_PACKET_COMPARISON.json','check_count'),
 ('descriptor_parts','DESCRIPTOR_TRANSPORT_COMPARISON.json','check_count')]
reviews=[]
for name,path,key in components:
    d=read(R/path)
    if name=='actual_sources':
        assert d['status']=='SOURCE_PRIOR_API_CHECKS_PASS_FINITE_API_PENDING'
        assert d['check_count']==415 and all(c['pass'] for c in d['checks'])
    else:
        assert d['status'].startswith('PASS')
    reviews.append({'name':name,'path':path,'pin':filepin(R/path),'checks':d[key],'status':d['status']})
assert sum(x['checks'] for x in reviews)==964261
idx=read(A/'generated/SOURCE_INDEX.json')
api=read(R/'COMPLETE_API.json')
author=read(A/'MANIFEST.json')
lineage=read(R/'SAVED_LINEAGE_COMPARISON.json')
subjects=[
 {'module':'P196.W20ScalarT240.Terminal22PersistentThreeColumnFourTransport','path':'source/Terminal22PersistentThreeColumnFourTransport.lean.txt','pin':filepin(R/'source/Terminal22PersistentThreeColumnFourTransport.lean.txt'),'status':'NOT_INVOKED','planned_prints':1},
 {'module':'P196.W20ScalarT240.Terminal22PersistentThreeColumnFourCut','path':'source/Terminal22PersistentThreeColumnFourCut.lean.txt','pin':filepin(R/'source/Terminal22PersistentThreeColumnFourCut.lean.txt'),'status':'NOT_INVOKED','planned_prints':2}]
report={
 'schema':'p196-sparse-four-finite185-actual2-independent-peer-v1',
 'status':'CLOSED_SOURCE_MATH_API_DATA_PEER_NATIVE_NOT_INVOKED',
 'reviewer':'semantic_review','authors':{'finite':'frontier_audit','actual':'root'},
 'verdict':'No concrete mathematical, source, API, saved-data lineage or packet-binding blocker found. This is source review; it does not assert kernel acceptance or native execution.',
 'scope':{'finite_modules':185,'actual_modules':2,'total_new_modules':187,'finite_declarations':1925,'actual_declarations':4,'total_declarations':1929,'finite_public_api_records':291,'complete_called_finite_records':207,'independent_complete_prior_records':25,'finite_planned_axiom_prints':965,'actual_planned_axiom_prints':3,'total_planned_axiom_prints':968,'finite_parts':530,'groups':108,'seed_parts':75,'initial_allowed_triples':27075,'omitted_C_first_zero_triples':361,'phases':[22,53],'actual_transports':31,'fresh_saved_rows':15658,'external_finite_imports':65},
 'subjects':subjects,
 'finite_sources':{'source_index':filepin(A/'generated/SOURCE_INDEX.json'),'full_api':filepin(A/'generated/PUBLIC_API.json'),'author_manifest':filepin(A/'MANIFEST.json'),'complete_author_index':filepin(A/'FILE_INDEX.json'),'author_handoff':filepin(A/'HANDOFF.json'),'publication':filepin(A/'SOURCE_PUBLICATION.json'),'all_finite_prior_status':'NOT_INVOKED'},
 'actual_full_api':{'independent':filepin(R/'COMPLETE_API.json'),'author':api['author_actual_api'],'prior_415_check_packet':filepin(R/'ACTUAL_PREPARATION_INDEX.json')},
 'complete_public_statement_types':[{'name':d['name'],'module':d['module'],'type':d['type'],'type_pin':d['type_pin']} for d in api['own_complete_declarations']],
 'target_tuples':[[6,0,0,1],[6,0,0,10],[6,0,5,4],[14,1,0,0]],
 'mathematical_findings':[
  'The final public wrapper preserves the exact original15 binder block. Its conclusion retains an explicit 15 <= width condition; no width15 supplier or unrestricted original15 exclusion is asserted.',
  'The actual phase22 seed is extended three times using the same physical row. The finite seed cover receives its actual next three coefficients, each bounded by18. The full seed set is 4*19^3 minus the361 C cases with first extra0.',
  'Only root C=(6,0,5,4) needs the first-extra nonzero premise. The final wrapper derives it from the exact existing incoming lemma4634 under the actual phase21/22 hypotheses. A, B, D impose no first-extra restriction.',
  'The31 transports use actual caps rows at phases22 through53. The one/two/three source alternatives use depths k-2, k-1, k with their own actual carry witnesses through the reviewed ThreeDepth helper. Initial depths are13/14/15; terminal depths are5/6/7.',
  'The prior actual guard bundle supplies all31 projected guards from caps, width13, h27, h36. Width13 follows from the explicit width15 condition. The final wrapper derives h27 internally from the genuine original Phase27 supplier; it adds no public h27 premise.',
  'The finite oneGuard aliases the exact prior mixed guard, which aliases the existing extendedGuard. No conditional terminal branch or survivor membership is silently assumed.',
  'Every new finite step quantifies both Fin2 carries, the exact physical partialEdgeB, and the original projected guard. All1590 absent saved edges remain finite implication obligations; saved absence is never used as an actual premise.',
  'Old one/two proofs are reused by exact Forest destination extension and source append APIs. All65 external imports match the frozen prior source bindings. No accepted proof is recompiled or replayed by this reviewer.',
  'At phase53 the complete one forest, two forest, and three tree are empty. The actual final disjunction therefore contradicts List membership in the empty lists.',
  'The only actual-wrapper source repair is the retained four-region rw-to-rewrite replacement. Public statement types, assumptions, tuples, and following rfl terms are unchanged.'
 ],
 'finite_complete_body_checks':{
  'coverage':'Every1925 full declaration type/body, every source header/command interval, all965 planned print commands, all530 closed row partitions, all108 groups, all93 stage claims, all75 fixed seed proofs, the complete seed cover, and all3 terminal emptiness lemmas were compared.',
  'decide_kernel_status':'The source contains closed decide +kernel obligations. None were invoked. Elaboration, reduction cost and kernel acceptance remain native verification obligations.',
  'tree_rows':'All complete new tree members match the exact saved row lists. No data model, recurrence or reachability classifier was rerun.',
  'prior_source_status':'Imported proof status remains exactly as retained; this peer does not infer acceptance from an active native job.'
 },
 'data_provenance':{
  'whole':author['data'],'original_extraction_packet':author['extraction_packet'],
  'eleven_inputs':lineage['input_reads'],'counts':lineage['counts'],
  'original_sparse_result':'0ffa0ca3a6da0b6993468ee18545dfb6416b3b1f',
  'prior_sparse_data_peer':'dbb9b6729630ab89a8c1543579a662b5eeb5d4da',
  'completed_prior_one_states':38584,'completed_prior_two_states':842,
  'complete_recorded_carry_links':31316,'present_saved_edges':29726,'absent_finite_obligations':1590,
  'operations':'Only exact saved records, masks, indices, row lists, carry-link references, prior-pool membership and recorded dependency reachability were compared. No transition arithmetic or future feasibility recurrence was evaluated.',
  'original_scope':'A/B/D have all6859 unforced triples negative in the completed sparse result. C has133 positive triples, all with first extra0. The certificate keeps only C first-extra nonzero and therefore covers6498 C triples.',
  'readback_qualification':'The whole11MB extraction object retains its original failed whole-fetch history. Exact eleven UTF8 parts preserve all bytes. Large declaration/partition descriptors similarly retain part-based readback. The peer verifies each part against complete local original bytes; no original log or artifact is reacquired.'
 },
 'comparison_components':reviews,'total_independent_static_checks':964261,
 'counting_note':'The106 current author-actual API bindings are already included in the1353 helper/provenance checks; they are not counted twice. Author461565 checks are retained as author history, not added to this independent count.',
 'reviewer_preparation_history':[
  {'path':'MATERIALIZATION_CORRECTION.json','pin':filepin(R/'MATERIALIZATION_CORRECTION.json'),'scope':'One reviewer-copy terminal LF corrected to the exact remote bytes.'},
  {'path':'SNIPPET_PIN_CORRECTION.json','pin':filepin(R/'SNIPPET_PIN_CORRECTION.json'),'scope':'Reviewer snippet fingerprints corrected to the frozen explicit final-LF convention.'},
  {'path':'HELPER_PREPARATION_CORRECTION.json','pin':filepin(R/'HELPER_PREPARATION_CORRECTION.json'),'scope':'Reviewer empty-tree literal formatting plus a prospective JSON bytes-serialization issue corrected; no subject changed.'},
  {'path':'history/FINAL_PACKET_PREPARATION_CORRECTION.json','pin':filepin(R/'history/FINAL_PACKET_PREPARATION_CORRECTION.json'),'scope':'Four stopped reviewer metadata checks corrected for logical-whole part readback, explicit inductive separators, retained primitive whitespace, and final-LF extension fingerprints. Every full source/API value remains unchanged.'},
  {'scope':'A first report-assembly tool call contained an unescaped Markdown code delimiter; JavaScript parsing stopped before dispatch. No file or external operation occurred.'}
 ],
 'limits':{'Lean_invocations':0,'native_invocations':0,'model_invocations':0,'query_invocations':0,'generator_invocations':0,'extractor_invocations':0,'original_log_or_artifact_acquisitions':0,'object_decodes_or_installs':0,'ref_or_activation_changes':0,'sealed_cohort_changes':0},
 'remaining':'Native elaboration, all finite reductions, printed-axiom verification and original-object custody remain Runtime responsibilities. This packet supplies no cap-existence claim or project-wide resolution.'
}
(R/'REVIEW.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
md="""# Sparse third-column four-root source review

**Closed source, mathematical, API, saved-data review. All187 new modules remain NOT_INVOKED.**

The exact185 finite modules 和 two actual modules retain the original15 public assumptions. The final theorem explicitly assumes15 <= width; it excludes(6,0,0,1),(6,0,0,10),(6,0,5,4),(14,1,0,0) under that condition.

All1,925 finite declarations,291 public finite records,207 called API records,530 partitions,108 groups,75 seed proofs,31 actual transports 和 all968 planned prints are bound. The independent comparisons total964,261 checks. Author checks are retained separately.

The finite seed cover includes27,075 triples. Only the361 cases with root C 和 first extra0 are omitted. The actual wrapper supplies this C restriction through the existing incoming theorem; the other three roots retain every19^3 triple.

The saved closure contains3,684 new one-column states,3,443 two-column states 和8,531 three-column states. Every recorded carry link is joined to the exact saved prefix edge or retained as an explicit finite rejection obligation. All1,590 absent edges remain implications quantified over both actual inlet bits. No absence is assumed by the actual proof.

The actual transport uses the same caps rows throughout phases22–53, with the correct one/two/three prefix depths 和 corresponding actual carries. The complete projected guard bundle is reused unchanged. All three terminal membership sets are empty at53.

No Lean, query, model, recurrence, generator or extractor was invoked for this review. Existing imported proofs were reused through exact source/API bindings. Native elaboration, finite reduction cost, axiom output 和 object custody remain pending.

The complete JSON report preserves the original part-based readback qualifications, the four-region wrapper rewrite correction, 和 all reviewer-only preparation corrections. Full comparisons retain complete declaration bodies, literal row lists, recorded edge joins 和 seed references.
"""
(R/'REVIEW.md').write_text(md)
print(json.dumps({'review':filepin(R/'REVIEW.json'),'readable':filepin(R/'REVIEW.md'),'checks':report['total_independent_static_checks']}))
