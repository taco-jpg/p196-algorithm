function validateTerminalRepair(docs,H){
 const checks=[];function req(n,p){checks.push({name:n,pass:!!p});if(!p)throw Error(n);}
 const old=docs["original/source.lean"],cur=docs["RootEightPhaseThirtyThreeTwelveTerminalSources.lean"],r=JSON.parse(docs["repair.json"]),rec=JSON.parse(docs["original/receipt.json"]),a=H.inspectLeanSource(old),b=H.inspectLeanSource(cur);
 req("Exact original source",H.sha256(old)===r.original_source_sha256);
 req("Exact current source",H.sha256(cur)===r.current_source_sha256);
 req("Exact current byte count",H.utf8(cur).length===r.current_source_bytes);
 let fwd=old;for(const [i,x]of r.replacements.entries()){req("Unique forward delta"+i,fwd.split(x.old).length===2);fwd=fwd.replace(x.old,x.new);}
 req("Only four declared substitutions",fwd===cur);
 let inv=cur;for(const [i,x]of [...r.replacements].reverse().entries()){req("Unique inverse delta"+i,inv.split(x.new).length===2);inv=inv.replace(x.new,x.old);}
 req("Exact complete original inverse",inv===old);
 req("Fourteen declaration identities",Object.keys(a.declarations).length===14&&JSON.stringify(Object.keys(a.declarations))===JSON.stringify(Object.keys(b.declarations)));
 for(const [n,d]of Object.entries(a.declarations))req("Unchanged full header "+n,b.declarations[n]?.header===d.header);
 req("All four audits exact",a.audits.length===4&&JSON.stringify(a.audits)===JSON.stringify(b.audits));
 req("Imports unchanged",JSON.stringify(a.imports)===JSON.stringify(b.imports));
 req("Options unchanged",JSON.stringify(old.match(/^set_option.*$/gm))===JSON.stringify(cur.match(/^set_option.*$/gm)));
 req("Original receipt exact",H.sha256(docs["original/receipt.json"])===r.actual_failure.receipt_sha256);
 req("Original diagnostic exact",H.sha256(docs["original/compile.log"])===r.actual_failure.compile_log_sha256);
 req("Receipt original source matches",rec.source_sha256===r.original_source_sha256);
 req("Actual compile failure retained",rec.passed===false&&rec.steps.length===1&&rec.steps[0].exit_code===1);
 req("Receipt binds exact log",rec.steps[0].log_sha256===H.sha256(docs["original/compile.log"]));
 for(const n of [170,238,267])req("Actual redundant closing diagnostic"+n,docs["original/compile.log"].includes(":"+n+":4: error: no goals to be solved"));
 req("Actual ambiguous name diagnostic",docs["original/compile.log"].includes(":299:25: error: ambiguous"));
 req("Failed module audit history retained",docs["original/compile.log"].includes("sorryAx"));
 req("Full prior mathematical peer retained",H.sha256(docs["adopted_full_root_peer.json"])===r.prior_full_root_peer.sha256);
 req("Original full packet bound",r.original_complete_packet.commit==="ce0f6b84f6dfffe0e10e6ff30fe24b5e274c7ad4"&&r.original_complete_packet.all_supplier_and_context_bytes_unchanged);
 req("Fresh native status remains pending",r.status==="SOURCE_COMPLETE_NARROW_REVIEW_AND_NATIVE_PENDING"&&r.author_native_calls===0);
 return{schema:"p196-proof-repair-text-validation/v1",status:"PASS_EXACT_FOUR_SITE_TACTIC_REPAIR_ONLY",checks_passed:checks.length,checks,execution_context:"CLOUD_V8",compiler_calls:0,kernel_replay_calls:0};
}