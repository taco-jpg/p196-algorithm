function review(I,H){
 const c=[],ck=(n,x)=>c.push({name:n,pass:!!x}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const p=I.patch,s=I.old_source,n=I.new_source,op=JSON.parse(I.old_plan),np=JSON.parse(I.new_plan);
 for(const [k,pin] of [["old_source",p.old_source],["new_source",p.new_source],["old_plan",p.old_plan],["new_plan",p.new_plan],["full",p.full_literal_audit],["imported",p.imported_audit],["log",p.original_failure]])ck("whole pin "+k,same(H.pin(I[k]),pin));
 ck("one before",s.split(p.substitution.before).length===2);
 ck("one after",n.split(p.substitution.after).length===2);
 ck("whole source forward",s.replace(p.substitution.before,p.substitution.after)===n);
 ck("whole source inverse",n.replace(p.substitution.after,p.substitution.before)===s);
 ck("exact added rules",p.substitution.after===p.substitution.before.replace("List.mem_singleton]","List.mem_singleton,List.not_mem_nil,or_false]"));
 ck("exact measured residual",I.log.includes("wordPrefix (columnSum a A) 7 = [10, 15, 1, 16, 16, 16, 11] ∨ wordPrefix (columnSum a A) 7 ∈ []"));
 ck("measured failure at existing split",I.log.includes(":167:62: error: application type mismatch")&&I.log.includes("congrArg (fun w => w.getD 0 0) choice"));
 ck("unchanged five equality cases",n.includes("rcases alternatives with choice | choice | choice | choice | choice\n    all_goals exact congrArg (fun w : List Nat => w.getD 0 0) choice"));
 ck("whole public contract",same(op.targets[0].contracts,np.targets[0].contracts));
 const inverse=JSON.parse(I.new_plan);inverse.targets[0].source=op.targets[0].source;
 ck("whole plan inverse",JSON.stringify(inverse,null,2)+"\n"===I.old_plan);
 ck("new target identity",same(np.targets[0].source,p.new_source));
 ck("full contract application",I.full.includes("example "+np.targets[0].contracts[0].header+" :=")&&I.full.includes(np.targets[0].contracts[0].name+" "+np.targets[0].contracts[0].arguments));
 ck("all provider rows unchanged",same(op.providers,np.providers)&&same(op.pending_providers,np.pending_providers));
 ck("native event order",same(np.ordered_native_events,[1,0,2,1]));
 ck("no placeholders",!(/\b(sorry|admit|axiom|native_decide)\b/).test(n));
 ck("old consumed new distinct",p.old_source.git_blob!==p.new_source.git_blob&&p.original_run===53031160724);
 ck("author replay",I.author.passed===18&&I.author.findings.length===0);
 return{schema:"P196_ACTUAL5_LIST_REPAIR_DISTINCT_PEER_V1",status:c.every(x=>x.pass)?"CLOSED_SOURCE_API_ONLY":"FINDING",checks:c.length,failures:c.filter(x=>!x.pass),comparisons:c,author_replay:18,native_calls:0,provider_replays:0};
}