function review236Repair(files,H,U){
 const checks=[],add=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 const before=files["history/ORIGINAL_SOURCE.lean"],after=files["draft/OneEightLow111ThirteenSevenContraction.lean"],oldAudit=files["history/ORIGINAL_AUDIT.lean"],audit=files["draft/OneEightLow111ThirteenSevenContractionAudit.lean"],delta=JSON.parse(files["PROOF_DELTA.json"]);
 add("actual_failed_source_identity",H.fingerprint(before).git_blob_sha1==="5de48c588e2330f21917ca02627d35c732dcf390",H.fingerprint(before));
 add("current_repair_identity",H.fingerprint(after).git_blob_sha1==="a9ac4fdf68b1ba98e1e8d82f3f6f8fbd52fd0300",H.fingerprint(after));
 add("complete_audit_byte_exact",audit===oldAudit&&H.fingerprint(audit).git_blob_sha1==="813c6a50a9159fb84e5631ce18433019fdfb3aa6",H.fingerprint(audit));
 const intended=["seven_low011_high_r_one_scalar","five_seven_low011_ranges"];
 add("two_selected_scalar_bodies",JSON.stringify(delta.operations.map(x=>x.id))===JSON.stringify(intended),intended);
 let forward=before,reverse=after;
 for(const op of delta.operations){
  add("unique_original_span_"+op.id,forward.split(op.before).length===2,op.occurrences);
  add("only_terminal_decidable_fallback_"+op.id,op.after===op.before.replace(/\n    omega$/,"\n    first | omega | decide"),"one terminal tactic replacement");
  forward=forward.replace(op.before,op.after);
 }
 for(const op of delta.operations.slice().reverse()){
  add("unique_current_span_"+op.id,reverse.split(op.after).length===2,op.occurrences);
  reverse=reverse.replace(op.after,op.before);
 }
 add("whole_forward_exact",forward===after,H.fingerprint(forward));
 add("whole_inverse_exact",reverse===before,H.fingerprint(reverse));
 add("byte_delta34",H.utf8(after).length-H.utf8(before).length===34,34);
 const bd=U.decls(before),ad=U.decls(after);
 add("declaration_inventory_exact",JSON.stringify(bd.map(x=>[x.kind,x.private,x.name]))===JSON.stringify(ad.map(x=>[x.kind,x.private,x.name])),ad.length);
 for(let i=0;i<bd.length;i++){
  add("exact_header_"+bd[i].name,bd[i].header===ad[i].header,bd[i].kind);
  if(!intended.includes(bd[i].name))add("exact_other_body_"+bd[i].name,bd[i].body===ad[i].body,"zero new proof credit");
 }
 const pubs=ad.filter(x=>x.kind==="theorem"&&!x.private),lits=U.decls(audit).filter(x=>x.kind==="theorem"&&!x.private);
 add("full_public17_17",pubs.length===2&&pubs.every(x=>U.telescope(x.header).args.length===17),pubs.map(x=>({name:x.name,arity:U.telescope(x.header).args.length})));
 add("full_literal17_17",lits.length===2&&lits.every(x=>U.telescope(x.header).args.length===17),lits.map(x=>({name:x.name,arity:U.telescope(x.header).args.length})));
 const query=s=>s.split("\n").filter(x=>/^#(?:check|print axioms)\s/.test(x));
 add("four_source_queries_exact",query(after).length===4&&JSON.stringify(query(after))===JSON.stringify(query(before)),query(after));
 add("four_audit_queries_exact",query(audit).length===4&&JSON.stringify(query(audit))===JSON.stringify(query(oldAudit)),query(audit));
 add("imports_exact",JSON.stringify(after.match(/^import .+$/gm))===JSON.stringify(before.match(/^import .+$/gm)),after.match(/^import .+$/gm));
 add("no_proof_hole_or_native_decide",!/\b(?:sorry|admit|sorryAx|native_decide)\b/.test(after),"current mathematical source only");
 add("no_new_axiom_unsafe_opaque",!/^(?:axiom|unsafe|opaque)\b/m.test(after),"no added axiom or unchecked declaration");
 add("strict_options_preserved",after.includes("set_option autoImplicit false")&&after.includes("set_option Elab.async false"),"same source options");
 const assessments=[
 "The exact failed236 source is the baseline. This review concerns only the two changed scalar proof bodies; the original161/20 mathematical review is retained without reexecution.",
 "Both affected propositions, all24 declaration headers, every other original body, both complete17-input endpoints and the entire full literal audit remain byte exact.",
 "Both bounded case partitions and all substitutions remain exact. The existing omega branch remains first; the only added branch is Lean's proof-producing decide tactic.",
 "The added decide tactic is kernel-checkable. No native_decide, axiom, proof hole, unchecked declaration or bypass of the official same-object checker is introduced.",
 "The correction can address residual decidable propositions after the enumerated arithmetic simplification. This is a source assessment; only a real strict compile can establish that every residual goal is handled.",
 "The Q13/U7 inlet still retains reflected-R carry1 and SAME ancestor data. It does not use the separate R0-only232 inlet.",
 "The two public contracts, original228 parent attachment and all4+4 ordered check/axiom commands remain exact; no width, carry, future-row or endpoint assumption is added.",
 "The actual failure excerpt identifies109:4 and135:4 but is truncated. This review does not assert that no other errors exist in the complete21518-byte original log.",
 "Native236 remains rejected. Fresh current control review, original full failure custody/cost closure, fresh task/activation, strict compile, default same-object replay and full imported audit remain required."
 ];
 return {schema:"p196-root797-independent-source236repair01-review-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_REQUIRED":"FAIL_SOURCE_REVIEW",reviewer:"/root",author:"/root/cap_continuation",original_author:"/root/uniform_gluing",independence:"Root did not author the current two-tactic repair; prior source review is retained as history.",checks,comparisons:checks.length,failed:checks.filter(x=>!x.pass).length,assessments,source:H.fingerprint(after),full_audit:H.fingerprint(audit),public_arities:[17,17],source_commands:4,audit_commands:4,prior_review:{main:"8e6c23a1b65420b63a455821995de4a097303fa4",comparisons:161,assessments:20,reexecuted:false},execution:{native:0,author84_suite:0,old_suites:0,scalar_enumeration:0,provider:0,environment_probe:0,ref_mutation:0},full_original_failure_recovery_pending:true,global_p196:"UNRESOLVED"};
}
