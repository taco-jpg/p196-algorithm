function reviewForced83(files,H) {
 const checks=[];function c(name,pass){checks.push({name,pass:Boolean(pass)});if(!pass)throw new Error(name);}
 const old=files["original/source.lean"],cur=files["current.lean"],delta=JSON.parse(files["source_delta.json"]);
 const before=delta.before,after=delta.after,receipt=JSON.parse(files["original/receipt.json"]),author=JSON.parse(files["author_repair.json"]);
 const o=H.inspectLeanSource(old),n=H.inspectLeanSource(cur);
 c("exact_original77",H.sha256(old)==="77f04cd63d2ba95ca5db0c4f6aea788db92dc0582ca8983b63034e7c1ed718d0");
 c("exact_current83",H.sha256(cur)==="83b691dc3691412edbcd424a7312c1f4cffa9c4202c1cf089da2fad7ea679fac");
 c("sole_old_site",old.split(before).length===2);c("sole_new_site",cur.split(after).length===2);
 c("forward_exact",old.replace(before,after)===cur);c("inverse_exact",cur.replace(after,before)===old);
 c("declarations_same",JSON.stringify(Object.keys(o.declarations))===JSON.stringify(Object.keys(n.declarations)));
 for(const [name,decl] of Object.entries(o.declarations))c("complete_header:"+name,n.declarations[name].header===decl.header);
 c("three_public",Object.values(n.declarations).filter(r=>!r.header.startsWith("private ")).length===3);
 c("all_nine_headers",Object.keys(n.declarations).length===9);
 c("imports_same",JSON.stringify(o.imports)===JSON.stringify(n.imports));
 c("three_audits_same",n.audits.length===3&&JSON.stringify(o.audits)===JSON.stringify(n.audits));
 c("options_same",JSON.stringify(old.split("\n").filter(x=>x.startsWith("set_option ")))===JSON.stringify(cur.split("\n").filter(x=>x.startsWith("set_option "))));
 c("actual_receipt_hash",H.sha256(files["original/receipt.json"])==="e1d90cc2b49a686e14fd885d98bd16b411924055b80c5131199fa8619ec2f75d");
 c("actual_failure_log",H.sha256(files["original/compile.log"])==="17ac32919e343ff1da80d0e83d5c7658e6574263a94fb34f77231cf41b7ed830");
 c("receipt_source_exact",receipt.source_sha256===H.sha256(old));
 c("actual_compile_failed",receipt.passed===false&&receipt.steps.length===1&&receipt.steps[0].name==="compile"&&receipt.steps[0].exit_code===1);
 c("no_accepted_object",receipt.olean_sha256===null||receipt.olean_sha256===undefined);
 c("actual_log_bound",receipt.steps[0].log_sha256===H.sha256(files["original/compile.log"]));
 c("single_diagnostic",files["original/compile.log"].split(": error:").length===2);
 c("exact_diagnostic_site",files["original/compile.log"].includes(":207:4: error: type mismatch"));
 c("actual_expanded_headD",files["original/compile.log"].includes("(Q 40).head?.getD 0 = 2"));
 c("physical_sorry_preserved",files["original/compile.log"].includes("sorryAx"));
 c("author_inverse_pins",author.old_source_sha256===H.sha256(old)&&author.new_source_sha256===H.sha256(cur)&&author.inverse_exact===true);
 c("prior_full_peer_exact",H.sha256(files["adopted_full_peer.json"])==="2298005b4c6d957d7bc6ca1a454fd750450c5ef77cf2964aa06fb0b6c0a55452");
 return{schema:"p196-forced83-tail-delta-validation/v1",status:"PASS_EXACT_ONE_SITE_DELTA_AND_ORIGINAL_DIAGNOSTIC",execution_context:"CLOUD_V8_TEXT_AND_HASH_ONLY",checks_count:checks.length,checks,compiler_calls:0,checker_calls:0,object_reads:0};
}
