function recoverActualQ14SecondTail436(wrapper,U){
 const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const checks=[],check=(name,ok,detail=null)=>checks.push({name,pass:!!ok,detail});
 check("focused exact frozen input identity",same(identity(wrapper.body),wrapper.record)&&wrapper.record.computed_git_blob==="2b6df814ad70071a1235f3de2ddb5f36d4050594");
 const I=JSON.parse(wrapper.body),A=JSON.parse(I.author_input.body),roles=A.roles,pool=A.pool;
 const get=role=>{const w=pool[roles[role]];if(!w)throw Error("missing exact role "+role);return w;};
 function verifyInverse(role,countBodies){const V=JSON.parse(get(role).body);check(role+" two pairs/two stages/two positions",V.pairs.length===2&&V.counts.stages===2&&V.counts.positions===2&&Object.keys(V.pool).length===countBodies);
  for(const[pin,w]of Object.entries(V.pool))check(role+" complete inverse body "+pin,same(identity(w.body),w.record)&&w.record.computed_git_blob===pin);
  for(const pair of V.pairs){let cur=V.pool[pair.before.computed_git_blob].body;for(const st of pair.stages){check(role+" before "+pair.role,cur===V.pool[st.before].body);let next=cur;for(const p of [...st.positions].sort((a,b)=>b.before_start-a.before_start)){check(role+" exact removed "+pair.role,next.slice(p.before_start,p.before_start+p.removed.length)===p.removed);next=next.slice(0,p.before_start)+p.inserted+next.slice(p.before_start+p.removed.length);}check(role+" after "+pair.role,next===V.pool[st.after].body);let reverse=next;for(const p of [...st.positions].sort((a,b)=>b.after_start-a.after_start)){check(role+" exact inserted "+pair.role,reverse.slice(p.after_start,p.after_start+p.inserted.length)===p.inserted);reverse=reverse.slice(0,p.after_start)+p.removed+reverse.slice(p.after_start+p.inserted.length);}check(role+" whole reverse "+pair.role,reverse===cur);cur=next;}check(role+" selected output "+pair.role,cur===get(pair.role).body);}
 }
 verifyInverse("creation",3);verifyInverse("donor_inverse",4);
 const index=JSON.parse(I.evidence.author_index.body),review=JSON.parse(I.evidence.author_review.body),authorChecks=JSON.parse(I.evidence.author_checks.body),runtime=JSON.parse(I.evidence.author_runtime_history.body),failure=JSON.parse(I.evidence.reviewer_data_failure.body);
 check("author index pins selected source and audit",index.selected.source.computed_git_blob===roles.source&&index.selected.audit.computed_git_blob===roles.audit);
 check("closed actual parent598 exact identities",roles.actual_parent_peer_index==="475e0f9778a259171854c9c2b42e98a008977a45"&&roles.actual_parent_peer_review==="5bd3c2b1956e28e8d33686843f7c3adeac340020");
 check("closed raw peer299 exact identities",roles.raw_peer_index==="4d9c4bfc006f7e6f033c50800e68c6dc8069f9cc"&&roles.raw_peer_review==="9a67260b5ae00df7c2b95a1d5fd63280f50eb374");
 check("parent peer binds whole c216",get("actual_parent_peer_review").body.includes(roles.actual_parent_source));
 check("raw peer binds exact d5b90",get("raw_peer_review").body.includes(roles.raw_source));
 check("author first486 retained not replayed",authorChecks.count===486&&authorChecks.passed===486&&authorChecks.failures.length===0);
 check("first author DATA outcome remains UNKNOWN",index.history.first_data_assembly==="UNKNOWN_AFTER_RUNTIME_REPLACEMENT"&&I.evidence.author_runtime_history.body.includes("UNKNOWN"));
 check("author labeled DATA recovery retained",I.evidence.author_data_recovery_receipt.record.computed_git_blob==="1d783fc6d3c4a69e243d31f6501e3c50ba511a4d");
 check("reviewer failed data representation retained",failure.reconstructed_failed_input.computed_git_blob==="bf0b62e7bcabfdbb5b36edd015e912b414d8faa8"&&Object.keys(failure.reconstruction.complete_overrides).length===4&&failure.source_comparison_invocations===0);
 check("manual source topics and disclosure",I.manual_topics.length===16&&typeof I.disclosure==="string"&&I.disclosure.length>0);
 check("no author or ancestor checker invoked",I.prohibited_operations.author_gate===0&&I.prohibited_operations.ancestor_gate===0);
 check("no native/actual/finite operation",Object.values(I.prohibited_operations).every(x=>x===0)&&I.native_result===null&&I.observed_axioms===null);
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196-436-q14second-focused-stage-key-tail-v1",status:failures.length?"FAIL_PRESERVE_INDEPENDENT_HISTORY":"PASS_FOCUSED_STAGE_KEY_TAIL",input:wrapper.record,author_input:I.author_input.record,selected:I.selected,checks,count:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,manual_topics:I.manual_topics,operations:I.prohibited_operations,native_result:null,observed_axioms:null,qualification:"Focused correction of the stage-key representation plus the previously unexecuted inverse/tail observations only. The first ERROR and unreturned-prefix state remain recorded; no corrected full checker, author486, ancestor theorem/gate, Lean/native, finite-search or original-provider operation was invoked."};
}
