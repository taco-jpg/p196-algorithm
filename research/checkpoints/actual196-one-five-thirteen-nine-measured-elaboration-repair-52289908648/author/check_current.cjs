"use strict";
function reviewCurrentRepair(I,H){
 const C=[];const ck=(name,p)=>C.push({name,pass:p===true});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const decl=s=>{const m=[...s.matchAll(/^(?:private )?(?:def|theorem) (\w+)\b/gm)];return m.map((x,i)=>{const body=s.slice(x.index,i+1<m.length?m[i+1].index:s.indexOf("\nend ",x.index));return{name:x[1],header:body.slice(0,body.indexOf(":=")),body};});};
 const R=I.repair,A=I.api,V=I.inventory;
 ck("actual_core",I.actualCore.sha==="e239adf758721315335a28fc16ca5633f7fb4cae"&&I.actualCore.tree.sha==="1cce17a1949caf331b81b4e0086520f73d9417bc");
 ck("after_pin",eq(H(I.after),R.after_pin));ck("before_pin",eq(H(I.before),{bytes:R.before_origin.bytes,sha256:R.before_origin.sha256,git_blob:R.before_origin.git_blob}));
 ck("audit_pin",eq(H(I.audit),A.audit_pin)&&A.audit_pin.git_blob==="253288e7a594be4dd34fd1dcdebd87744ef1b3ca");
 ck("api_source_pin",eq(H(I.after),A.source_pin));
 let forward=I.before,inverse=I.after;
 for(const f of R.frames){ck("forward_count_"+f.label,forward.split(f.before).length-1===f.occurrences);forward=forward.split(f.before).join(f.after);}
 for(const f of [...R.frames].reverse()){ck("inverse_count_"+f.label,inverse.split(f.after).length-1===f.occurrences);inverse=inverse.split(f.after).join(f.before);}
 ck("whole_forward",forward===I.after);ck("whole_inverse",inverse===I.before);ck("four_frames_five_sites",R.frames.length===4&&R.frames.reduce((n,f)=>n+f.occurrences,0)===5);
 const B=decl(I.before),D=decl(I.after);ck("fifty_declarations",B.length===50&&D.length===50);
 for(let i=0;i<B.length;i++){ck("header_"+B[i].name,B[i].name===D[i]?.name&&B[i].header===D[i]?.header);if(!R.changed_declarations.includes(B[i].name))ck("whole_body_"+B[i].name,B[i].body===D[i]?.body);}
 ck("exact_changed_declarations",eq(B.filter((b,i)=>b.body!==D[i].body).map(b=>b.name),R.changed_declarations));
 ck("eight_endpoints",V.endpoints.length===8&&eq(A.endpoints,V.endpoints));
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("literal_map_"+key,eq(A[key],V[key])&&Object.keys(A[key]).length===8);
 for(const ep of V.endpoints){const n=ep.split(".").at(-1),d=D.find(x=>x.name===n);
  ck("raw_source_"+n,d.header.slice(("theorem "+n).length)===V.raw_public_types[ep]);
  ck("raw_audit_"+n,I.audit.includes(V.raw_expanded_types[ep]));
  ck("caller_count_"+n,V.argument_order[ep].length===V.explicit_argument_counts[ep]);
  ck("source_print_"+n,I.after.split("#print axioms "+ep).length-1===1);
  ck("audit_print_"+n,I.audit.split("#print axioms "+ep).length-1===1);
 }
 ck("imports_literal",eq(I.after.match(/^import .+$/gm),I.before.match(/^import .+$/gm)));
 ck("options_literal",eq(I.after.match(/^set_option .+$/gm),I.before.match(/^set_option .+$/gm)));
 ck("no_placeholder_or_axiom",! /\b(?:sorry|admit)\b/.test(I.after)&&!/^\s*(?:axiom|opaque)\b/m.test(I.after));
 ck("final_carry_alias",I.after.includes("have hgq : carry q (W-1) = 1 := hg"));
 ck("let_alias_substitution_removed",!I.after.includes("with h | h <;> subst a <;> omega"));
 ck("two_changed_public_bodies",eq(A.public_proofs_changed,["admissible_one_five_ten_fourth_le_sixteen","actual196_one_five_thirteen_nine_incoming"]));
 ck("actual_result_identity",I.result.identity.run_id===52289908648&&I.result.identity.job_id===161710630535&&I.result.identity.head==="a21c69eb3ff94f73a0d2d0f5f33b56c194b34487");
 ck("accepted_result_input",I.result.transcript_valid===true&&I.result.checks_failed===0&&I.result.accepted_module_count===2&&I.result.accepted_endpoint_count===6);
 ck("Task42_failed_only",eq(I.result.partition.failed,["P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier"])&&eq(I.result.failed_stages,["03-compile"]));
 ck("six_measured_messages",R.measured_errors.length===6);ck("native_pending",R.status==="SOURCE_ONLY_NATIVE_PENDING"&&R.no_native_acceptance_claim===true);
 const failures=C.filter(x=>!x.pass);return{schema:"p196-task42-recovered-author-checks-v1",checks_passed:C.length-failures.length,checks_failed:failures.length,checks:C,blockers:failures.map(x=>x.name),native_invocations:0,actual_parser_invocations:0,original_requests:0,scalar_census_invocations:0};
}
module.exports={reviewCurrentRepair};
