function inspectNineAliasCurrentSource(i) {
 const S=i.source.raw,Q=JSON.parse(i.request.raw),D=JSON.parse(i.diagnosis.raw),R=JSON.parse(i.retired_result.raw),A=JSON.parse(i.donor_API.raw);
 const checks=[],stable=x=>x&&typeof x==='object'?(Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]))):x;
 const eq=(id,observed,expected)=>checks.push({id,pass:JSON.stringify(stable(observed))===JSON.stringify(stable(expected)),observed,expected});
 const yes=(id,value)=>eq(id,value,true);
 eq('source/identity',i.source.pin,Q.source);eq('donor/identity',i.donor.pin,Q.donor.source);
 eq('diagnosis/identity',i.diagnosis.pin,Q.diagnosis);
 eq('retired/identity',i.retired_result.pin,{bytes:Q.retired_candidate.result.bytes,sha256:Q.retired_candidate.result.sha256,git_blob:Q.retired_candidate.result.git_blob});
 eq('source/status',Q.status,'SOURCE_ONLY_UNCOMPILED');eq('source/required_status',Q.required_status,'PASS_NINE_ALIAS_PREFIX_REFINEMENT0001_SOURCE_API');
 eq('source/imports',[...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),['P196.FoldedDFAMonitor.NativeRefinements.AdaptiveThirdPrefixRegister0001']);
 eq('source/module',Q.module,'P196.FoldedDFAMonitor.NativeRefinements.NineAliasPrefixRefinement0001');
 yes('source/namespace',S.includes('namespace Agent104.DFASafety.NativeRefinements.NineAliasPrefixRefinement0001'));
 eq('source/printed_endpoints',[...S.matchAll(/^#print axioms (\w+)$/gm)].map(m=>m[1]),Q.endpoints);
 eq('source/expected_endpoint_order',Q.endpoints,['next_projection','memory_projection','current_alias_family_separated','saved_aliases_separated','joint_state_capacity_bounds']);
 eq('source/no_custom_axioms_or_admissions',/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(S),false);
 eq('source/no_physical_checker_reference',/\b(?:checkBadChain|checkForwardChain|ready_step_accepted|badChain_rejected)\b/.test(S),false);
 eq('donor/API_status',A.status,'PASS_ADAPTIVE_THIRD_PREFIX_REGISTER_SOURCE_API');
 eq('donor/API_reviewed_commit',A.reviewed_commit,Q.donor.publication);
 eq('donor/API_source',A.source,Q.donor.source);
 eq('donor/API_compile_status',A.mathematical_status,'UNCOMPILED');
 eq('donor/generic_pin',A.generic_donor.source,Q.generic_prefix.source);
 eq('donor/generic_body_pin',i.generic_prefix.pin,Q.generic_prefix.source);
 eq('donor/accepted_base_count',A.compile_route.accepted_existing_modules,13);
 yes('consumed_API/PrefixRegister',i.generic_prefix.raw.includes('structure PrefixRegister (width R : Nat)'));
 yes('consumed_API/label_remainder',i.generic_prefix.raw.includes('def label (q : Nat) : Fin 19 := ⟨q % 19, Nat.mod_lt _ (by decide)⟩'));
 yes('consumed_API/memory_label',i.generic_prefix.raw.includes('memoryRun reg (reg.next r (label q)) xs'));
 yes('consumed_API/focused_view',i.donor.raw.includes('def focusedRegister : PrefixRegister 2 385'));
 eq('retired/status',R.status,'REJECTED_BY_FINITE_SEEDED_HORN_WITNESS');
 eq('retired/batch',R.batch,17);
 eq('retired/saved_counts',[R.cumulative.productNodes,R.cumulative.implications,R.cumulative.forcedSlots,R.witness.chain.length,R.witness.aliasLinks.length],[240530,70232,720,156,9]);
 eq('diagnosis/commit',D.rejectedCommit,Q.retired_candidate.commit);
 eq('diagnosis/alias_count',D.aliases.length,9);
 const start=S.indexOf('def savedAliases :'),end=S.indexOf('\ntheorem saved_aliases_separated',start),body=S.slice(start,end);
 const parseList=t=>t.trim()===''?[]:t.split(',').map(v=>Number(v.trim()));
 const pairs=[...body.matchAll(/\(\[([\d,\s]*)\],\s*\[([\d,\s]*)\]\)/g)].map(m=>[parseList(m[1]),parseList(m[2])]);
 eq('saved_literals/count',pairs.length,9);
 const familyStart=S.indexOf('theorem current_alias_family_separated'),familyEnd=S.indexOf('\ndef savedAliases',familyStart),familyBody=S.slice(familyStart,familyEnd);
 const families=[...familyBody.matchAll(/separate_prefixes \[([\d,\s]*)\] \[([\d,\s]*)\] xs ys ⟨(\d+), by decide⟩ ⟨(\d+), by decide⟩/g)].map(m=>({left:parseList(m[1]),right:parseList(m[2]),colors:[Number(m[3]),Number(m[4])]}));
 eq('family_proofs/count',families.length,9);
 eq('family_proofs/distinct_prefix_pairs',new Set(families.map(x=>JSON.stringify([x.left,x.right]))).size,8);
 for(let n=0;n<9;n++){
   const d=D.aliases[n],w=R.witness.aliasLinks[n],pair=pairs[n],f=families[n];
   eq('alias/'+n+'/source_vs_diagnosis',pair,[d.acceptedWord.pairs,d.physicalInput.pairs]);
   eq('alias/'+n+'/source_vs_saved_witness',pair,[w.acceptedWord.pairs,w.physicalInput.pairs]);
   eq('alias/'+n+'/index',d.index,n);
   eq('alias/'+n+'/witness_position',d.beforeImplication,w.beforeImplication);
   eq('alias/'+n+'/same_optional_center',[d.acceptedWord.center,d.physicalInput.center],[w.commonCenter,w.commonCenter]);
   eq('alias/'+n+'/retained_state',d.retainedTags.state,w.commonState);
   eq('alias/'+n+'/left_prefix',pair[0].slice(0,f.left.length),f.left);
   eq('alias/'+n+'/right_prefix',pair[1].slice(0,f.right.length),f.right);
   eq('alias/'+n+'/proof_colors',f.colors,d.proposedColors);
   yes('alias/'+n+'/distinct_completed_colors',f.colors[0]!==f.colors[1]&&f.colors.every(t=>t>=381&&t<398&&t!==391));
   yes('alias/'+n+'/literal_labels_in_alphabet',pair.flat().every(x=>Number.isInteger(x)&&x>=0&&x<19));
 }
 eq('register/counts',[Q.register.old_states,Q.register.new_states,Q.register.additional],[385,398,13]);
 eq('register/pending',Q.register.new_pending_tag,391);
 eq('register/no_minimality',Q.register.global_minimality_claim,false);
 eq('register/diagnosis_codes',D.proposedRegister.colors.flatMap(x=>x.codes),Array.from({length:13},(_,k)=>385+k));
 eq('register/completed_colors_flag',Q.register.completed_new_colors_absorbing,true);
 const anchors=[
 ['tag_embedding','def embedTag (tag : Fin 385) : Fin 398'],
 ['tag_projection','def projectTag (tag : Fin 398) : Fin 385'],
 ['all_label_transition','theorem next_projection (tag : Fin 398) (a : Fin 19)'],
 ['arbitrary_Nat_run','theorem memory_projection (tag : Fin 398) (xs : List Nat)'],
 ['pending_fourth_label','else if tag.val = 391 then\n    if a.val = 9 then ⟨393, by decide⟩ else ⟨392, by decide⟩'],
 ['absorbing_exception','(hp : tag.val ≠ 391) (a : Fin 19) : advanceTag tag a = tag'],
 ['old_view_reuse','exact AdaptiveThirdPrefixRegister0001.focusedRegister.stable_view (projectTag tag)'],
 ['old_next_view_reuse','exact AdaptiveThirdPrefixRegister0001.focusedRegister.next_view (projectTag tag) a'],
 ['independent_suffixes','theorem current_alias_family_separated (xs ys : List Nat)'],
 ['separation_transitivity','exact hl.symm.trans (he.trans hr)'],
 ['finite_saved_certificate','savedAliases.all (fun p => decide'],
 ['no_candidate_acceptance_claim','claims no accepting invariant for original 196']
 ];
 for(const[id,text]of anchors)yes('source/current_obligation/'+id,S.includes(text));
 const capacity=31356317480n*398n*3n*32n,limit=9007199254740992n,slots=capacity*11n;
 eq('capacity/exact_product',capacity.toString(),String(Q.proposed_full_state_capacity));
 eq('capacity/exact_terminal_slots',slots.toString(),Q.proposed_terminal_slot_count_decimal);
 yes('capacity/state_below_2pow53',capacity<limit);yes('capacity/packed_slot_above_2pow53',slots>limit);
 eq('source/finite_kernel_obligation_sites',(S.match(/decide \+kernel/g)||[]).length,2);
 eq('source/actual_full',Q.full_kernel_acceptance,false);
 eq('source/P196',Q.P196,'UNRESOLVED');
 eq('request/required_fields',Q.required_fields,['exact_source','exact_donor','nine_saved_aliases','old_tag_projection','all_label_next_projection','arbitrary_Nat_memory_projection','pending_vs_completed_distinction','nine_suffix_stable_separations','exact_component_capacity','no_physical_evaluation']);
 eq('source/future_calls',[Q.actual_calls.new_constructor,Q.actual_calls.new_search,Q.actual_calls.old_physical,Q.actual_calls.old_checker,Q.actual_calls.compiler,Q.actual_calls.original,Q.actual_calls.activation],[0,0,0,0,0,0,0]);
 return {schema:'p196.nine_alias.independent_current_literal_API_checks.v1',checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,parsed_saved_alias_pairs:pairs,parsed_prefix_proof_families:families,source_program_evaluations:0,old_register_run_evaluations:0,physical_evaluations:0,old_trajectory_replays:0,old_proof_replays:0,compiler_calls:0,constructor_calls:0,search_calls:0};
}