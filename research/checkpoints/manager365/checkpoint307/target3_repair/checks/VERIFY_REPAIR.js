const out=[];const check=(name,ok,detail)=>{out.push({name,pass:Boolean(ok),detail});};const compact=s=>s.replace(/\s/g,"");
const ex=Function(input.extractor+";return declaration;")();const parts=Function(input.splitter)();
const H=Function(input.hash)();
check("original_source_identity",H.ident(input.original).git_blob===input.original_id.git_blob);
check("selected_source_identity",H.ident(input.selected).git_blob===input.selected_id.git_blob);
check("unchanged_full_audit_identity",H.ident(input.audit).git_blob===input.audit_id.git_blob);
check("original_log_identity",H.ident(input.log).git_blob===input.log_id.git_blob);
let forward=input.original;for(const s of input.spans){check("unique_forward_"+s.label,forward.split(s.before).length===2);forward=forward.replace(s.before,s.after);}check("whole_forward",forward===input.selected);
let reverse=input.selected;for(const s of [...input.spans].reverse()){check("unique_inverse_"+s.label,reverse.split(s.after).length===2);reverse=reverse.replace(s.after,s.before);}check("whole_inverse",reverse===input.original);
for(const p of ["import ","open ","set_option ","namespace ","end ","#print axioms "]){const ls=s=>s.split("\n").filter(x=>x.startsWith(p));check("literal_lines_"+p,JSON.stringify(ls(input.original))===JSON.stringify(ls(input.selected)));}
const names=[...input.original.matchAll(/^(def|theorem)\s+([A-Za-z0-9_'.]+)/gm)];
const chosen=[...input.selected.matchAll(/^(def|theorem)\s+([A-Za-z0-9_'.]+)/gm)];
check("exact_declaration_inventory",JSON.stringify(names.map(m=>m.slice(1)))===JSON.stringify(chosen.map(m=>m.slice(1))));
const blocks=[...input.audit.matchAll(/^example\b[\s\S]*?(?=^example\b|^#print axioms|$(?![\s\S]))/gm)].map(m=>m[0].trim()).filter(Boolean);
check("13_full_examples",blocks.length===13);
let argumentsCount=0;const changed=[];
names.forEach((m,i)=>{const a=parts(ex(input.original,m[1],m[2])),b=parts(ex(input.selected,m[1],m[2]));argumentsCount+=a.args.length;
check("literal_header_"+m[2],a.header===b.header);if(a.kind==="def")check("literal_full_definition_"+m[2],a.body===b.body);else if(a.body!==b.body)changed.push(m[2]);else check("unchanged_other_proof_"+m[2],a.body===b.body);
const q=parts(blocks[i].replace(/^example/,"def REVIEW_EXAMPLE_"+i));
check("full_audit_binders_"+m[2],compact(q.binders)===compact(a.binders));
const call=m[2]+(a.args.length?" "+a.args.join(" "):"");
if(a.kind==="theorem"){check("full_audit_conclusion_"+m[2],compact(q.type)===compact(a.type));check("ordered_full_application_"+m[2],compact(q.body)===compact(input.namespace+"."+call));}
else {const target=a.type==="Prop"?call+" ↔ ("+a.body+")":call+" = "+a.body;check("full_definition_body_assertion_"+m[2],compact(q.type)===compact(target));check("definition_proof_"+m[2],q.body===(a.type==="Prop"?"Iff.rfl":"rfl"));}
check("axiom_query_"+m[2],input.audit.split("#print axioms "+input.namespace+"."+m[2]+"\n").length===2||input.audit.endsWith("#print axioms "+input.namespace+"."+m[2]));
});
check("40_explicit_arguments",argumentsCount===40);
check("only_two_measured_proofs_changed",JSON.stringify(changed)===JSON.stringify(["head_six_image_modes","large_scalar_and_prefix_boundary"]));
check("local_width_uses_existing_canonical",input.selected.includes("have positiveH : 0 < H := hh.1"));
check("exact_three_Mem_unfolds",(input.selected.match(/unfold Agent124\.Forward\.Mem/g)||[]).length===3);
check("no_forbidden_proof_escape",!/(^|\n)\s*(axiom|opaque)\s|\b(sorry|admit|native_decide)\b|set_option maxHeartbeats\s+0/.test(input.selected));
check("log_contains_original_omega",input.log.includes(":60:31: error: omega"));
for(const col of [40,51,62])check("log_contains_Mem_error_"+col,input.log.includes(":272:"+col+": error: failed to synthesize"));
check("log_preserves_original_sorryAx_fallout",input.log.includes("sorryAx"));
return {schema:"p196-proof-only-repair-executed-text-checks-v1",checks:out,passed:out.filter(x=>x.pass).length,total:out.length,failures:out.filter(x=>!x.pass),native_runs:0,host_calls:0,provider_actions:0,status:out.every(x=>x.pass)?"ALL_EXECUTED_TEXT_CHECKS_PASS":"CHECKS_FAILED"};