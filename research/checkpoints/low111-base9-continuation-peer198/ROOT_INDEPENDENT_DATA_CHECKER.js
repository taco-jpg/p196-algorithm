(function(source,audit,parentSource,parentAudit){
const checks=[];function check(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);}
const normalize=s=>s.replace(/\s+/g,"").replace(/\(\s*/g,"(");
function declaration(text,name){const marker="theorem "+name;let at=text.indexOf(marker);if(at<0)throw Error("Missing "+name);let start=at+marker.length,proof=text.indexOf(":= by",start);if(proof<0)throw Error("Missing proof "+name);const body=text.slice(start,proof);const groups=[];let i=0;while(i<body.length){while(/\s/.test(body[i]||"")&&i<body.length)i++;if(body[i]!== "(")break;let b=i,depth=0;do{if(body[i]==="(")depth++;if(body[i]===")")depth--;i++;}while(i<body.length&&depth);if(depth)throw Error("unbalanced");groups.push(body.slice(b,i));}while(/\s/.test(body[i]||"")&&i<body.length)i++;if(body[i]!==":")throw Error("Missing result colon "+name);return{groups,telescope:body.slice(0,i).trim(),result:body.slice(i+1).trim(),proof: text.slice(proof+5,text.indexOf("\n#check",proof)>proof?text.indexOf("\n#check",proof):text.length)};}
function peel(s){s=s.trim();if(s[0]!=="(")return s;let dep=0;for(let i=0;i<s.length;i++){if(s[i]==="(")dep++;if(s[i]===")")dep--;if(dep===0)return i===s.length-1?peel(s.slice(1,-1)):s;}return s;}
function firstConj(s){s=s.trim();let depth=0;for(let i=0;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")")depth--;if(depth===0&&s[i]==="∧")return peel(s.slice(0,i));}throw Error("No top-level conjunction");}
const names=["high_endpoint_future_restrictions","same_q4_nine_existing_next_ports","same_low111_one_q_four_nine_continuation"];
const src=names.map(n=>declaration(source,n)),lit=names.map(n=>declaration(audit,"literal_"+n));
const arity=d=>d.groups.reduce((n,g)=>n+g.slice(1,g.indexOf(":")).trim().split(/\s+/).length,0);
check("three_source_public_arities",JSON.stringify(src.map(arity))==="[11,26,26]");
check("three_literal_public_arities",JSON.stringify(lit.map(arity))==="[11,26,26]");
const old=declaration(parentSource,"same_low111_one_q_four_same_witness_reduction");
const oldLit=declaration(parentAudit,"literal_same_low111_one_q_four_same_witness_reduction");
check("main_source_entire_caller_telescope_unchanged",normalize(src[2].telescope)===normalize(old.telescope));
check("main_literal_entire_expanded_caller_telescope_unchanged",normalize(lit[2].telescope)===normalize(oldLit.telescope));
check("main_source_complete_old_conclusion_first_conjunct",normalize(peel(firstConj(src[2].result)))===normalize(peel(old.result)));
check("main_literal_complete_old_conclusion_first_conjunct",normalize(peel(firstConj(lit[2].result)))===normalize(peel(oldLit.result)));
check("generic_current_endpoint_telescope_literal_exact",normalize(src[0].telescope)===normalize(lit[0].telescope));
check("pointwise_global_telescope_before_profiles_literal_exact",normalize(src[1].groups.slice(0,-2).join(""))===normalize(lit[1].groups.slice(0,-2).join("")));
check("pointwise_base9_guard_literal_exact",normalize(src[1].groups.at(-1))===normalize(lit[1].groups.at(-1)));
check("no_new_assumed_axioms_or_proof_holes",!/\b(sorry|admit|axiom|native_decide)\b/.test(source+"\n"+audit));
for(let i=0;i<3;i++){
 const args=src[i].groups.flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/)).join(" ");
 check("literal_"+names[i]+"_all_actual_arguments",audit.includes("exact "+names[i]+" "+args));
}
const expected=names.flatMap(n=>["#check "+n,"#print axioms "+n]);
const actual=source.split(/\r?\n/).filter(x=>/^#(check|print axioms) /.test(x));
check("source_all_six_queries_in_order",JSON.stringify(actual)===JSON.stringify(expected));
const expectedLit=names.flatMap(n=>["#check literal_"+n,"#print axioms literal_"+n]);
const actualLit=audit.split(/\r?\n/).filter(x=>/^#(check|print axioms) /.test(x));
check("literal_all_six_queries_in_order",JSON.stringify(actualLit)===JSON.stringify(expectedLit));
const mainBody=src[2].proof;
check("main_selects_single_existing_refined_witness",mainBody.includes("previous.2 qFour")&&mainBody.includes("⟨finish,base,after,room,positive,bounded,bases,matched,emission,run,profiles,?_⟩"));
check("next_phase_is_actual_supplier_call",source.includes("same_matched_ancestor_phase_step P U W n 9\n      hP room hGrowP hPU (by decide) matched"));
check("caller_has_no_fresh_A_ancestor",!src[2].telescope.includes("(A ")&&!src[2].telescope.includes("hA"));
check("reflected_B_bit_is_actual_retained_expression",source.includes("carry C m=carry B ((L+1)-m)")&&source.includes("carry B ((L+1)-m)=0"));
check("strict_next_room_uses_actual_head_symmetry",source.includes("room_after_nonhead P W (n+1) hP room hP0 notHead"));
return{status:"PASS_INDEPENDENT_SOURCE_DELTA_CHECKS",checks,passed:checks.length,failed:0,native_executions:0,author_suite_reexecuted:false,qualification:"Static declaration/custody checks and separately documented mathematical review only. Lean compilation, same-object default replay and full literal execution remain pending."};
})
