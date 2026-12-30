function checkScaffold(inputs, pin, extract) {
 const checks=[];const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 function ck(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 const {source,identities,api,files,rootData,oldOne,seedRecord,graph,restoration}=inputs;
 ck("source_full_pin",eq(pin(source.text),source.pin));
 const ds=extract(source.text);
 ck("twelve_complete_declarations",ds.length===12&&eq(ds,identities.declarations));
 ck("six_theorems_six_definitions",ds.filter(d=>d.kind==="theorem").length===6&&ds.filter(d=>d.kind==="def").length===6);
 ck("six_prints",eq([...source.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),identities.prints)&&identities.prints.length===6);
 ck("not_invoked",source.status==="NOT_INVOKED"&&identities.status==="NOT_INVOKED"&&identities.observed_axioms===null);
 ck("no_proof_placeholders",!/\b(sorry|admit|native_decide|axiom)\b/.test(source.text)&&!source.text.includes("#eval"));
 ck("two_original_direct_imports",eq([...source.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),graph.direct_imports));
 const old=extract(files.Terminal20TwelveForwardPrefix.text).find(d=>d.name==="caps_phase20_low_twelve_forward_tenth");
 const fresh=ds.find(d=>d.name==="caps_original22_eleven");
 const oldHead=old.type.slice(0,old.type.indexOf(" :\n    let Q")).replace("caps_phase20_low_twelve_forward_tenth","caps_original22_eleven");
 const freshHead=fresh.type.slice(0,fresh.type.indexOf(" :\n    let Q"));
 ck("exact_original14_parameter_block",oldHead===freshHead);
 ck("exact_sixth_conjunction_projection",fresh.body.includes("prior.2.2.2.2.2.1"));
 ck("actual22_coefficient_and_carry",fresh.type.includes("let x := (Q 22).getD 10 0")&&fresh.type.includes("highCarry (b+22) (Q 22) 11≤1"));
 const generic=ds.find(d=>d.name==="caps_extend_actual_prefix");
 ck("same_actual_cap_edge",generic.body.includes("caps_window_partial_edge width rows hc b hb\n    s hs (n+1)")&&generic.body.includes("(highCarry (b+s) Q (n+1))=true at edge"));
 ck("explicit_actual_coefficient_membership",generic.body.includes("bound.1 (Q.getD n 0) (by simp)"));
 ck("actual_length_bound",generic.body.includes("(caps_head_data width rows hc (b+s) ht).source_length")&&generic.type.includes("hwidth : n+1≤width"));
 ck("existing_list_extension_api",generic.body.includes("Terminal20ThreeFiveFourteenLowCoreSupport.take_succ_getD Q n hn"));
 const seed=ds.find(d=>d.name==="caps_phase22_nine_pair_seed");
 ck("explicit_actual_B31_pair_premise",seed.type.includes("(hpairs : ((rows.getD (b+21) []).getD 9 0,\n      highCarry (b+21) (rows.getD (b+21) []) 10) ∈ ninePairs)"));
 const pairDef=ds.find(d=>d.name==="ninePairs");
 ck("exact_nine_pairs",pairDef.body==="[(5,1),(6,0),(9,1),(10,0),(10,1),(11,0),(14,1),(15,0),(15,1)]");
 ck("range19_extension_definition",ds.find(d=>d.name==="oneCellSeeds").body==="parents.flatMap (fun p => (List.range 19).map (fun x => p ++ [x]))");
 const rootStage=rootData.early[rootData.early.length-1];
 ck("source_parent_stage36_all598",rootStage.phase===36&&rootStage.states.length===598);
 const parents=rootStage.states.filter(q=>q[4]===13);
 ck("all66_fifth13_parents",parents.length===66&&parents.every(q=>q.length===7));
 ck("literal66_equals_unrestricted_filter",eq(JSON.parse(ds.find(d=>d.name==="phase36ThirteenParents").body),parents));
 ck("seed_record_parents_exact",eq(seedRecord.parents,parents));
 const joined=parents.flatMap(p=>Array.from({length:19},(_,x)=>p.concat([x])));
 ck("existing_ordered1254_seeds_exact",joined.length===1254&&oldOne.stages[0].phase===36&&eq(joined,oldOne.stages[0].states));
 const indices=rootStage.states.map((q,i)=>q[4]===13?i:null).filter(i=>i!==null);
 ck("seed_parent_indices_exact",eq(seedRecord.filtered_parent_indices,indices));
 ck("all_original1254_origin_records_exact",eq(oldOne.seed_origins,indices.flatMap(i=>Array.from({length:19},(_,x)=>({parent_phase36_index:i,extra:x})))));
 const join=ds.find(d=>d.name==="caps_phase36_one_cell_seed");
 ck("same_row36_width8_and_actual_parent_membership",join.type.includes("(hw8 : 8≤width)")&&join.type.includes("(hparents : (rows.getD (b+36) []).take 7 ∈ phase36ThirteenParents)"));
 ck("phase36_actual_eighth",join.body.includes("36 (by decide) 7 hw8")&&join.body.includes("((rows.getD (b+36) []).getD 7 0)"));
 const late=ds.find(d=>d.name==="caps_conditional_twelve_fourteen_history");
 ck("conditional_phase45_history",late.type.includes("(rows.getD (b+45) []).take 4=[4,5,12,14] →"));
 ck("same_rows_base_later49_53",late.type.includes("(rows.getD (b+49) []).take 3 ∈ [[10,8,8],[10,8,9]]")&&late.type.includes("(rows.getD (b+53) []).getD 2 0≠6"));
 ck("both_official_history_APIs_reused",late.body.includes("caps_phase45_twelve_fourteen_at49")&&late.body.includes("caps_phase45_twelve_fourteen_third53_ne_six"));
 ck("nine_complete_called_APIs",api.entries.length===9);
 for(const entry of api.entries){
   const s=files[entry.module.split(".").at(-1)],d=extract(s.text).find(d=>d.name===entry.name);
   ck("API_source:"+entry.name,eq(pin(s.text),entry.source));
   ck("API_full:"+entry.name,!!d&&eq(d.full_pin,entry.full_pin)&&eq(d.type_pin,entry.type_pin)&&eq(d.body_pin,entry.body_pin));
 }
 const todo=[...graph.direct_imports],seen=new Set(),std=new Set();
 while(todo.length){const m=todo.pop();if(["Std","Lean","Init"].some(p=>m===p||m.startsWith(p+"."))){std.add(m);continue;}if(seen.has(m))continue;seen.add(m);ck("original_graph_entry:"+m,Array.isArray(restoration.imports[m]));todo.push(...restoration.imports[m]);}
 ck("136_existing_project_imports",seen.size===136&&eq([...seen].sort(),graph.modules.map(x=>x.module)));
 ck("toolchain_imports_explicit",eq([...std].sort(),graph.standard_toolchain_imports));
 const originals=new Map([...restoration.foundation_bundle.selected,...restoration.original_objects].map(x=>[x.module,x]));
 ck("all_graph_rows_original",graph.modules.every(x=>originals.has(x.module)&&pin(JSON.stringify(originals.get(x.module))).git_blob===x.complete_original_row_pin.git_blob));
 ck("no_model_or_proof_execution",seedRecord.new_transition_evaluations===0&&seedRecord.subject_invocations===0&&graph.dependency_invocations===0&&graph.payload_reads===0);
 return {schema:"p196-phase22-thirteen-prefix-static-author-checks-v1",status:"PASS_SOURCE_METADATA_ONLY",checks,check_count:checks.length,failed:[],subject_source:source.pin,subject_invocations:0,model_transition_evaluations:0,old_proof_replays:0,payload_reads:0,qualification:"Static source/API, exact saved-state copying and ordered seed-identity checks only."};
}
