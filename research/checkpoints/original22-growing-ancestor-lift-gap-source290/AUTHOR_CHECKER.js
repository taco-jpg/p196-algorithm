function checkSource290(I,R){
const rows=[],N=R.normalizer(I.definitions),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const check=(id,pass,details)=>{rows.push({id,pass:!!pass,details});};
const names=I.names,s=I.source,a=I.audit,strip=R.strip(s);
check("sole_import",eq(Array.from(s.matchAll(/^import (.+)$/gm),m=>m[1]),["OneEightLow111FourLowerFiniteExit"]));
check("public_inventory",eq(Array.from(strip.matchAll(/^theorem (\w+)/gm),m=>m[1]),names));
for(const [label,body,suffix]of [["source",s,""],["audit",a,"_literal"]]){
check(label+"_check_inventory",eq(Array.from(body.matchAll(/^#check (\w+)/gm),m=>m[1]),names.map(n=>n+suffix)));
check(label+"_axiom_inventory",eq(Array.from(body.matchAll(/^#print axioms (\w+)/gm),m=>m[1]),names.map(n=>n+suffix)));
}
for(const [i,n]of names.entries()){
 const x=R.declaration(s,n),y=R.declaration(a,n+"_literal");
 check(n+"_arity",x.groups.length===[7,0,0,1,1][i]&&x.groups.length===y.groups.length);
 x.groups.forEach((g,k)=>check(n+"_input_"+k,g.name===y.groups[k].name&&eq(N(g.ast),N(y.groups[k].ast))));
 check(n+"_whole_result",eq(N(x.resultAst),N(y.resultAst)));
 check(n+"_literal_call",y.body==="by\n  exact "+n+(x.groups.length?" "+x.groups.map(g=>g.name).join(" "):""));
}
const parent=R.declaration(I.parent285,"same_selected_five_four_nine_finite_return_without_six");
const original=R.declaration(s,"Original22Data"),fields=[];
function split(x){if(x[0]==="op"&&x[1]==="∧"){fields.push(x[2]);split(x[3]);}else fields.push(x);}
split(R.parse(original.body));
check("original22_parameter_count",original.groups.length===5&&parent.groups.length===22);
check("original22_hypothesis_count",fields.length===17);
original.groups.forEach((g,i)=>check("original22_parameter_"+i,g.name===parent.groups[i].name&&eq(N(g.ast),N(parent.groups[i].ast))));
fields.forEach((x,i)=>check("original22_complete_input_"+i,eq(N(x),N(parent.groups[i+5].ast))));
const global=R.declaration(I.headten,"same_complete_phase_b_transient_reflected_carries");
check("actual_global_parent_arity",global.groups.length===31);
const head=R.declaration(s,names[0]);
for(const g of head.groups){const old=global.groups.find(x=>x.name===g.name);check("growing_prefix_"+g.name,old&&eq(N(g.ast),N(old.ast)));}
for(const n of ["Admissible","Canonical"]){const from=R.defFrom(I.foundation,n);check("actual_definition_"+n,eq(from.params,I.definitions[n].params)&&eq(N(from.ast),N(I.definitions[n].ast)));}
const from242=R.defFrom(I.source242,"LowerFourMatchedExit");
check("actual242_exit_definition",eq(from242.params,I.definitions.LowerFourMatchedExit.params)&&eq(N(from242.ast),N(I.definitions.LowerFourMatchedExit.ast)));
for(const n of ["row_high","row_grow"]){const x=R.declaration(s,n),y=R.declaration(I.phase,n);check(n+"_copied_header",x.header===y.header);check(n+"_copied_body",x.body===y.body);}
check("one_existing_phase_call",(head.body.match(/same_matched_ancestor_phase_step/g)||[]).length===1);
check("no_phase_reproof",!/^theorem same_matched_ancestor_phase_step/m.test(strip));
check("no_global_certificate_reproof",!/^theorem (conjecture196_of_entry|representedBy_step_lychrel)/m.test(strip));
for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 2048","maxHeartbeats 8000000"])check("option_"+option,s.includes("set_option "+option)&&a.includes("set_option "+option));
check("no_admission_or_native_decision",!(/\b(sorry|admit|axiom|native_decide|by_contra|unsafe)\b/.test(strip.replace(/^#print axioms.*$/gm,""))));
const data=I.witness;
for(const [i,n]of ["P","U","T","R","Q","B","C","D"].entries()){
const d=R.declaration(s,"Witness"+n);const match=d.body.match(/\(\[([^\]]*)\] : List Nat\)\.getD i 0/);const actual=match?match[1].split(",").map(Number):null;
check("exact_table_"+n,eq(actual,data.rows[i]));
}
const digit=R.declaration(s,"WitnessDigits").body.match(/\(\[([^\]]*)\] : List Nat\)\.getD i 0/);
check("exact_seed_digits",digit&&eq(digit[1].split(",").map(Number),String(data.seed).split("").reverse().map(Number)));
check("complete_actual_pair_joins",data.actual_pair_joins.length===8&&data.actual_pair_joins.every(x=>x.same_as_row)&&data.all_rows_match);
check("actual_carry_pattern",eq(data.carry_flags,[1,0,0,0,1,0,0]));
check("first_hit_index",data.first_palindrome_index===8&&data.orbit.length===9);
check("seed_and_final",data.seed==="100089169"&&data.orbit[8]==="86989298968");
check("raw_exit_same_finish",eq(data.raw_exits,[{finish:5,exit:6,base:1}]));
check("nontriggering_ports",data.rows[4][5]===14&&data.rows[4][6]===13&&data.P[1]===6&&data.P[2]===1);
check("all_D_columns_small",data.rows[7].length===11&&data.rows[7].every(x=>x<=9));
const stats=I.screen.stats;
check("bounded_visited_scope",eq(stats.map(x=>x.W),[2,3,4,5,6,7,8,9])&&stats.reduce((t,x)=>t+x.total,0)===79640);
check("screen_outcomes_retained",stats.reduce((t,x)=>t+x.small_D_matches,0)===1455&&stats.reduce((t,x)=>t+x.original22_exit_matches,0)===8&&stats.every(x=>x.full_selected_family_guard_matches===0));
check("finite_transport_not_unbounded_decide",s.includes("have all : ∀ i : Fin 11")&&s.includes("have all : ∀ k : Fin 8")&&s.includes("transport_table_step"));
const image=R.declaration(s,"concrete_seed_not_reverse_add_image").body;
for(const name of ["canonical_exists","canonical_next_no_overflow","canonical_next_overflow","nongrowing_output_head_order","witness_no_growing_ancestor"])check("image_existing_or_current_"+name,image.includes(name));
check("two_digit_uniqueness_uses",(image.match(/value_injective/g)||[]).length===2);
check("width_via_existing_canonical_API",(image.match(/DecimalQuantitativeMass.decimalLength_of_canonical/g)||[]).length===3);
check("no_actual196_membership_assumption",!head.header.includes("196")&&!original.header.includes("196"));
check("closed_model_no_inputs",R.declaration(s,"concrete_original22_first_palindrome").groups.length===0);
check("failed_certificate_has_representation",R.declaration(s,names[2]).header.includes("Canonical n d W")&&R.declaration(s,names[2]).header.includes("columnSum d W i=P i"));
check("actual_orbit_nonmembership_consumes_no_image",R.declaration(s,names[4]).body.includes("concrete_seed_not_reverse_add_image (orbit 196 t) valueEq"));
const referenced=new Set();
function walk(x){if(Array.isArray(x)){if(x[0]==="free")referenced.add(x[1]);x.forEach(walk);}}
for(const c of I.contracts){c.groups.forEach(g=>walk(g.normalized));walk(c.normalized_result);}
check("literal_project_predicates_fully_expanded",Object.keys(I.definitions).every(k=>!referenced.has(k)));
return{schema:"SOURCE290_CURRENT_AUTHOR_COMPARISONS_V1",count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),records:rows,execution:"STATIC_TYPE_AND_DATA_BINDINGS_ONLY",native:false};
}