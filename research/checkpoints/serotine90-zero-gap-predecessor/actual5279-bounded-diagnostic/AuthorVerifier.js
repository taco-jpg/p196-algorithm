function verifyBounded5279Diagnostic(input) {
 const U=Function(input.utility_factory)();
 const id=s=>U.rawIdentity(U.utf8Encode(s));
 const checks=[];
 function check(name,pass,details){if(!pass)throw Error(name);checks.push({name,pass:true,...(details?{details}:{})});}
 const inv=input.inverse,files={};
 check("whole-file inverse semantics",inv.schema==="p196-whole-file-creation-inverse-v2"&&inv.pairs.length===8);
 for(const p of inv.pairs){
  check("complete creation "+p.path,p.before===""&&p.forward_offset===0&&p.inverse_offset===0&&
    JSON.stringify(id(p.before))===JSON.stringify(p.before_identity)&&JSON.stringify(id(p.after))===JSON.stringify(p.after_identity));
  files[p.path]=p.after;
 }
 const r=JSON.parse(files["ExperimentResult.json"]),cfg=JSON.parse(files["ExperimentInput.json"]);
 check("bounded original request",cfg.seed==="196"&&cfg.minimum_target_time===92&&cfg.maximum_transitions===2500);
 check("exact trace count",r.exact_orbit_values.length===2501&&r.transitions_executed===2500);
 check("same experiment configuration",JSON.stringify(r.inputs)===JSON.stringify(cfg));
 check("declared scan interval",JSON.stringify(r.target_times_examined)==="[92,2499]");
 check("negative outcome only",r.match_found===false&&r.match===null&&r.target_prefix_candidates===0&&r.same_width_candidates===0&&r.column_two_candidates===0);
 const trace=r.exact_orbit_values;
 check("seed and decimal integer strings",trace[0]==="196"&&trace.every(n=>/^[1-9][0-9]*$/.test(n)));
 let edges=0,scanned=0,prefixes=0;
 for(let k=0;k<2500;k++){
  const n=trace[k],reverse=[...n].reverse().join("");
  if((BigInt(n)+BigInt(reverse)).toString()!==trace[k+1])throw Error("trace edge "+k);
  edges++;
  if(k>=92){
   const ds=[...n].reverse().map(Number),W=ds.length;
   const prefix=ds.slice(0,4).map((v,i)=>v+ds[W-1-i]);
   if(JSON.stringify(prefix)==="[5,2,7,9]")prefixes++;
   scanned++;
  }
 }
 check("all retained exact joins",edges===2500,{edges});
 check("bounded absence on retained rows",scanned===2408&&prefixes===0,{scanned,prefixes});
 check("recorded nonpalindromicity",r.all_visited_rows_nonpalindromic===true&&trace.every(n=>n!==[...n].reverse().join("")));
 const builder=Function(files["LeanBuilder.js"]+";return buildBounded5279Lean;")();
 const built=builder(r),src=files["BoundedDiagnostic.lean.txt"],api=JSON.parse(files["PublicAPI.json"]);
 check("exact Lean derivation",built.source===src);
 check("one Foundation import",src.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
 check("100 ordinary closed chunks",(src.match(/^private theorem checked_block_/gm)||[]).length===100&&(src.match(/^  decide$/gm)||[]).length===100);
 check("101 literal time bridges",(src.match(/^private theorem time_/gm)||[]).length===101);
 check("existing orbit transport",src.includes("LychrelCertificates.orbit_add")&&!src.includes("theorem orbit_add"));
 check("no unverified proof mechanism",!/(?:\bsorry\b|\baxiom\s|native_decide|unsafe\s)/.test(src));
 check("frozen result source identity",JSON.stringify(api.source)===JSON.stringify(id(src)));
 check("two complete headers",api.endpoints.length===2&&api.endpoints[0].arity===3&&api.endpoints[1].arity===0&&api.endpoints.every(e=>src.includes(e.header+" := by")));
 check("nonempty support definition",api.full_support_definition.length>100&&src.includes(api.full_support_definition));
 check("full imported examples",api.endpoints.every(e=>files["ImportedAudit.lean.txt"].includes(e.header.replace(/^theorem [^\s:]+/,"example")+" := by")));
 check("native remains unexecuted",api.native_execution===false&&api.native_scope_selected===false&&api.status==="SOURCE_ONLY_COMPUTATION_PENDING");
 check("no unbounded absence",src.includes("(hUpper : k < 2500)")&&!src.includes("theorem Decimal196Conjecture"));
 check("explicit firstness mismatch",files["Notes.md"].includes("t-18")&&files["Notes.md"].includes("t+1")&&files["Notes.md"].includes("No time is relabelled"));
 check("held-evidence novelty boundary",input.held_check.source_modules===19&&input.held_check.source_hit_count===0&&input.held_check.issue_snapshot_comments===141);
 return {schema:"p196-bounded-actual5279-source-checks-v1",status:"PASS_COMPUTATIONAL_AND_SOURCE_ONLY",count:checks.length,checks,
 qualification:"Exact stored-trace verification and source/interface checks; no Lean/native execution or claim beyond the stated finite interval."};
}
