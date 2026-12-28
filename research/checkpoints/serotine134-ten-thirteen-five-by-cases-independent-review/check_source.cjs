"use strict";
function checkTask21CurrentWrappers(I,H){
"use strict";
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ok=(name,pass)=>checks.push({name,pass:pass===true}),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),refs=Object.fromEntries(I.references.map(r=>[r.id,r])),text=id=>refs[id].text,json=id=>JSON.parse(text(id));
for(const r of I.references)ok("complete_reference_pin:"+r.id,eq(H(r.text),pin(r))&&r.whole_read===true);
const api=json("API_BINDINGS.json"),d=json("PATCHES.json"),oldReview=json("original_baseline_genuine"),author=json("AUTHOR_REVIEW.json"),receipt=json("PUBLICATION_READBACK.json"),before=text("original_baseline_source"),after=text("current_source"),audit=text("original_audit");
ok("actual_source_commit",I.actual_source_commit.sha===I.source_core&&I.source_core==="85cd16b81aca36c12d6231c5621b4f79986e5d93"&&I.actual_source_commit.tree.sha==="75f58edb61a435a8108f86fc10f2ce14fc218560");
ok("actual_author_parent",eq(I.actual_author_commit.parents.map(x=>x.sha),[I.source_core]));
ok("actual_receipt_final_parent",I.actual_author_final_commit.sha===I.author_final&&eq(I.actual_author_final_commit.parents.map(x=>x.sha),[I.actual_author_commit.sha]));
ok("source_actual_origin",api.source_origin===I.source_core&&api.source.commit===I.source_core&&api.source.path===I.prefix+"/sources/TenThirteenFiveFourthBound.lean.txt"&&eq(pin(api.source),H(after)));
ok("original_audit_actual_origin",api.audit_origin==="a71ec0faa4d563a8025881a135d0abe25ed6022e"&&api.audit.commit===api.audit_origin&&api.audit.path==="research/checkpoints/actual196-ten-thirteen-five-fourth-bound/sources/ImportedAudit.lean.txt"&&eq(pin(api.audit),H(audit)));
ok("audit_copy_literal",text("audit_copy")===audit&&api.audit_local_copy.commit===I.source_core&&eq(pin(api.audit_local_copy),H(audit)));
for(const [name,body]of [["TenThirteenFiveFourthBound.lean.txt",after],["ImportedAudit.lean.txt",audit]]){const leaf=I.actual_final_source_tree.tree.find(x=>x.path===name);ok("actual_final_source_leaf:"+name,leaf?.sha===H(body).git_blob&&leaf?.size===H(body).bytes);}
for(const name of ["API_BINDINGS.json","AUTHOR_REVIEW.json","PATCHES.json","PUBLICATION_READBACK.json"]){const leaf=I.actual_final_directory.find(x=>x.name===name);ok("actual_final_document_leaf:"+name,leaf?.sha===H(text(name)).git_blob&&leaf?.size===H(text(name)).bytes);}
ok("baseline_source_copy_literal",text("BASELINE_SOURCE.lean.txt")===before&&eq(H(before),d.source_before));
ok("baseline_genuine_copy_literal",text("BASELINE_GENUINE.json")===text("original_baseline_genuine")&&eq(H(text("original_baseline_genuine")),pin(d.baseline.genuine)));
ok("historical_genuine_original_scope",oldReview.schema==="p196-independent-source-api-review-v1"&&oldReview.status==="SOURCE_API_PASS_NATIVE_PENDING"&&oldReview.reviewed_commit===d.baseline.source_origin&&oldReview.checks_failed===0&&oldReview.native_acceptance===false);
ok("exact_four_frames",d.patches.length===4&&d.changed_declarations.length===4);
ok("exact300_byte_delta",H(after).bytes-H(before).bytes===300&&d.source_byte_delta===300&&H(after).bytes===18922&&H(before).bytes===18622);
const count=(s,q)=>s.split(q).length-1;
let forward=before;
for(const [i,p]of d.patches.entries()){
ok("frame_before_pin:"+p.declaration,eq(H(p.before),p.before_pin));
ok("frame_after_pin:"+p.declaration,eq(H(p.after),p.after_pin));
ok("frame_before_unique:"+p.declaration,count(forward,p.before)===1);
forward=forward.replace(p.before,p.after);
const publicGoal=i===3,indent=publicGoal?"  ":"    ",goal=publicGoal?"columnSum d W 3 ≤ 8":"carry p L = 0",oldLine=indent+"by_contra hnot\n",at=p.before.indexOf(oldLine),end=publicGoal?p.before.length:p.before.indexOf("\n  have hh0",at+oldLine.length);
ok("one_original_contradiction_wrapper:"+p.declaration,at>=0&&end>at&&count(p.before,"by_contra hnot")===1);
const tail=p.before.slice(at+oldLine.length,end),indented=tail.split("\n").map(x=>x.length?"  "+x:x).join("\n"),prefix=indent+"by_cases hnot : "+goal+"\n"+indent+"· exact hnot\n"+indent+"· exfalso\n";
const expected=p.before.slice(0,at)+prefix+indented+p.before.slice(end);
ok("exact_same_goal_decidable_wrapper:"+p.declaration,p.after===expected);
const tailAt=p.after.indexOf(prefix)+prefix.length,retained=p.after.slice(tailAt,tailAt+indented.length).split("\n").map(x=>x.length?x.slice(2):x).join("\n");
ok("complete_negative_branch_literal:"+p.declaration,retained===tail);
ok("positive_branch_exact_assumption:"+p.declaration,p.after.includes(indent+"· exact hnot\n"));
ok("false_elimination_before_old_tail:"+p.declaration,p.after.includes(indent+"· exfalso\n"+indented));
}
ok("whole_forward_exact",forward===after);
let inverse=after;
for(const p of [...d.patches].reverse()){ok("frame_after_unique:"+p.declaration,count(inverse,p.after)===1);inverse=inverse.replace(p.after,p.before);}
ok("whole_inverse_exact",inverse===before);
const declarations=s=>{const starts=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)];return starts.map((m,i)=>{const end=i+1<starts.length?starts[i+1].index:s.length,assign=s.indexOf(":=",m.index);return{name:m[1],header:s.slice(m.index,assign),complete:s.slice(m.index,end)};});};
const oldDecl=declarations(before),newDecl=declarations(after);ok("twentyseven_declarations",oldDecl.length===27&&newDecl.length===27);
ok("same_declaration_order",eq(oldDecl.map(x=>x.name),newDecl.map(x=>x.name)));
let literal=0;for(let n=0;n<27;n++){ok("literal_header:"+oldDecl[n].name,oldDecl[n].header===newDecl[n].header);if(!d.changed_declarations.includes(oldDecl[n].name)){literal++;ok("literal_other_declaration:"+oldDecl[n].name,oldDecl[n].complete===newDecl[n].complete);}}
ok("twentythree_other_complete_declarations",literal===23);
ok("all_recorded_by_contra_removed",count(before,"by_contra")===4&&count(after,"by_contra")===0&&count(after,"by_cases hnot :")===4);
for(const pattern of [/^import .+$/gm,/^set_option .+$/gm,/^namespace .+$/gm,/^#print axioms .+$/gm])ok("unchanged_source_environment:"+pattern.source,eq(before.match(pattern),after.match(pattern)));
ok("no_new_axiom_sorry_or_native_compute",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(after.replace(/^#print axioms.*$/gm,"")));
const ep=api.endpoints[0],short=ep.split(".").pop(),at=after.indexOf("theorem "+short)+"theorem ".length+short.length,raw=after.slice(at,after.indexOf(":=",at)),exAt=audit.indexOf("example")+"example".length,rawAudit=audit.slice(exAt,audit.indexOf(":=",exAt));
ok("one_full_endpoint",api.endpoints.length===1&&api.explicit_imported_types===1&&ep==="P196.Actual196NongrowthAdjacency.TenThirteenFiveFourthBound.actual196_ten_thirteen_five_fourth_le_eight");
for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){ok("current_baseline_map_literal:"+k,eq(api[k],oldReview[k]));ok("single_complete_map:"+k,eq(Object.keys(api[k]),[ep]));}
ok("raw_public212",raw===api.raw_public_types[ep]&&H(raw).bytes===212);
ok("raw_expanded212",rawAudit===api.raw_expanded_types[ep]&&rawAudit===raw);
ok("trimmed_full206",raw.trim()===api.full_public_types[ep]&&rawAudit.trim()===api.full_expanded_types[ep]&&H(raw.trim()).bytes===206);
const body=audit.slice(audit.indexOf(":=",exAt)+2).split(/\n(?:end |#print )/)[0].trim().replace(/^by\s+exact\s+/,""),caller=body.split(/\s+/);
ok("complete_eight_caller_arguments",caller[0]===ep&&eq(caller.slice(1),["k","W","d","hcanon","hW","h0","h1","h2"])&&eq(api.argument_order[ep],caller.slice(1))&&api.explicit_argument_counts[ep]===8&&eq(api.calls[ep].args,caller.slice(1)));
ok("public_width_hypothesis_literal",raw.includes("(hW : 5 ≤ W)")&&raw.includes("columnSum d W 3 ≤ 8"));
const publicPatch=d.patches[3],fragments=["actual_predecessor k W d hk hcanon hW","actual_predecessor (k-1) W p hkp hp hW","actual_predecessor ((k-1)-1) W q hkq hq hW","simpa only [nextWidth,if_pos hng] using hnext","simpa only [nextWidth,if_pos hqng] using hqnext","simpa only [nextWidth,if_pos hrng] using hrnext","(((k-1)-1)-1) W r hr hW hr0 hr1 hr2"];
for(const [n,x]of fragments.entries())ok("preserved_same_history_binding:"+n,publicPatch.before.includes(x)&&publicPatch.after.includes(x));
const admission=json("current_supplier_admission"),supplier="P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions.actual196_one_six_twelve_fourth_le_seventeen";
ok("terminal_supplier_separate_actual_admission",admission.status==="ROOT_ADMITTED_RECEIVED_PROVIDER133"&&admission.admitted_module==="P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions"&&admission.full_endpoints.includes(supplier)&&admission.retained_provider_count===133);
ok("terminal_supplier_exact_call_interface",eq(admission.full_type.argument_order[supplier],["k","W","d","hcanon","hW","h0","h1","h2"])&&admission.full_type.full_public_types[supplier].endsWith("columnSum d W 3 ≤ 17")&&publicPatch.after.includes("ZeroArmIncomingObstructions.actual196_one_six_twelve_fourth_le_seventeen"));
ok("author66_separately_attributed",author.checks_passed===66&&author.checks_failed===0&&author.independent_review===false&&receipt.returned_checks_passed===66);
ok("source_only_scope",author.native_acceptance===false&&author.compiler_invoked===false&&author.original_native_failure_claimed===false&&d.original_failure_measured_for_this_module===false);
return{schema:"p196-task21-four-wrapper-independent-checks-v1",source_core:I.source_core,status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,old_mathematical_suite_executions:0,author_checker_executions:0,scalar_census_executions:0,lean_compiler_invocations:0,native_processes:0,original_requests:0,archive_requests:0,qualification:"Current wrapper semantics, complete literal preservation and full API/origin binding checks only."};
}
module.exports={checkTask21CurrentWrappers};
