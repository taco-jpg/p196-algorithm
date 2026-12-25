function reviewFourEightPhysicalRepair(I,U,gitBlob){
 const C=[],ck=(id,p,detail)=>C.push({id,status:p?"PASS":"FAIL",...(detail===undefined?{}:{detail})}),b=U.utf8encode,eq=(a,c)=>JSON.stringify(a)===JSON.stringify(c),pin=t=>{const v=b(t);return{bytes:v.length,sha256:U.sha256(v),git_blob_sha1:gitBlob(v,U)}};
 const O=I.old.content,N=I.source.content,A=I.audit.content,OA=I.old_audit.content,D=JSON.parse(I.delta.content),API=JSON.parse(I.api.content),BR=JSON.parse(I.old_review.content),F=JSON.parse(I.failure.content),DG=JSON.parse(I.diagnosis.content);
 for(const[k,v,e]of [["original_source",O,D.original_source],["source",N,D.source],["audit",A,D.audit]])ck("pin."+k,eq(pin(v),{bytes:e.bytes,sha256:e.sha256,git_blob_sha1:e.git_blob_sha1}));
 ck("pin.fetched-identities",I.old.sha===D.original_source.git_blob_sha1&&I.source.sha===D.source.git_blob_sha1&&I.audit.sha===D.audit.git_blob_sha1);
 ck("pin.original-review",pin(I.old_review.content).sha256===API.original_full_source_review.sha256&&BR.reviewed_commit===D.original_source.commit&&BR.source.sha256===D.original_source.sha256&&BR.audit.sha256===D.audit.sha256&&BR.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ck("pin.actual-failure",pin(I.failure.content).bytes===DG.bytes&&pin(I.failure.content).sha256===DG.sha256&&I.failure.sha===DG.git_blob_sha1);
 ck("repair.seven-sites",D.patch_count===7&&D.patches.length===7);
 let x=O;const loc=[];for(const p of D.patches){const i=x.indexOf(p.before);ck("patch.unique-before."+p.id,i>=0&&x.indexOf(p.before,i+1)<0);ck("patch.unique-final."+p.id,N.split(p.after).length===2);loc.push({id:p.id,old_line:O.slice(0,O.indexOf(p.before)).split("\n").length,before_bytes:b(p.before).length,after_bytes:b(p.after).length});if(i>=0)x=x.slice(0,i)+p.after+x.slice(i+p.before.length)}
 ck("repair.whole-forward",x===N);for(const p of [...D.patches].reverse()){const i=x.indexOf(p.after);ck("patch.inverse-present."+p.id,i>=0&&x.indexOf(p.after,i+1)<0);if(i>=0)x=x.slice(0,i)+p.before+x.slice(i+p.after.length)}ck("repair.whole-inverse",x===O);
 ck("repair.audit-byte-exact",A===OA&&I.audit.sha===I.old_audit.sha);
 const endpoint="nine_step_four_eight_nine_fifth_exclusion",marker="theorem "+endpoint;
 const typ=(s,start)=>{const i=s.indexOf(start)+start.length;return s.slice(i,s.indexOf(" :=",i)).trimEnd()};
 const ot=typ(O,marker),nt=typ(N,marker),at=typ(A,"example");
 ck("type.old-new-audit-exact",ot===nt&&nt===at);
 ck("type.original-750-contract",b(nt).length===750&&U.sha256(b(nt))===BR.full_expanded_type.sha256&&BR.full_expanded_type.bytes===750);
 ck("type.author-749-contract",nt.startsWith("\n")&&nt.slice(1)===API.public_type&&eq(pin(API.public_type),API.public_type_pin));
 ck("type.namespace-endpoint",N.includes("namespace "+API.module)&&eq(API.endpoints,[endpoint])&&eq(BR.endpoints,[API.module+"."+endpoint]));
 ck("type.ten-argument-audit",A.replace(/\s+/g," ").includes(endpoint+" s L ha hL hclock hheads hthird hterminal hs3 hq3")&&eq(API.public_audit_argument_order,["s","L","ha","hL","hclock","hheads","hthird","hterminal","hs3","hq3"]));
 ck("type.original-eight-and-branch",nt.includes("(s : Nat → Nat) (L : Nat) (ha : Admissible L s) (hL : 3 ≤ L)")&&nt.includes("(hs3 : s 3 = 4 ∨ s 3 = 8) (hq3 : (iterPairs s L 6).2 3 = 9)")&&nt.includes("(hterminal : ∀ i, i < (iterPairs s L 9).1 →"));
 ck("type.same-row-conclusion",nt.endsWith("(iterPairs s L 6).2 4 ≠ 6 ∧\n    (iterPairs s L 6).2 4 ≠ 7 ∧\n    (iterPairs s L 6).2 4 ≠ 13"));
 ck("unchanged.all-private-prefix",O.slice(0,O.indexOf(marker))===N.slice(0,N.indexOf(marker)));
 const oldPrivate=[...O.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)],newPrivate=[...N.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)];ck("unchanged.private-count",oldPrivate.length===7&&eq(oldPrivate.map(v=>v[1]),newPrivate.map(v=>v[1])));
 for(let i=0;i<oldPrivate.length;i++){const end=oldPrivate[i+1]?.index??O.indexOf(marker),nend=newPrivate[i+1]?.index??N.indexOf(marker);ck("private."+oldPrivate[i][1],O.slice(oldPrivate[i].index,end)===N.slice(newPrivate[i].index,nend))}
 ck("unchanged.imports",eq(O.match(/^import .+$/gm),N.match(/^import .+$/gm)));
 ck("unchanged.options",eq(O.match(/^set_option .+$/gm),N.match(/^set_option .+$/gm))&&N.includes("set_option maxHeartbeats 4000000"));
 ck("unchanged.public-inventory",(N.match(/^theorem /gm)||[]).length===1&&(O.match(/^theorem /gm)||[]).length===1);
 ck("unchanged.query-suffix",O.slice(O.indexOf("#print axioms"))===N.slice(N.indexOf("#print axioms")));
 ck("unchanged.no-new-trust",!/\bsorry\b|\badmit\b|\baxiom\s|\bnative_decide\b/.test(N));
 const low=[[3,16,1,1,"hd3","hl33"],[4,14,1,1,"hd4","hl43"],[5,9,0,0,"hd5","hl53"],[6,9,1,1,"hd6","hl63"]];
 for(const[k,v,l,r,hd,hl]of low)ck("literal.row"+k,Math.floor((v+l)/10)===r&&N.includes("have "+hd+" : X "+k+" = "+v)&&N.includes("have "+hl+" : carry (R "+k+") 3 = "+l)&&N.includes("simp only ["+hd+", "+hl+", Nat.reduceAdd, Nat.reduceDiv]"),{row:k,literal_quotient:(v+l)+"/10",value:r});
 ck("api.Nat-sub-le",I.nat.content.includes("theorem sub_le (n m : Nat) : n - m ≤ n")&&N.includes("carry_bounded (R k) (W k) (hr k).2.2.1 (W k - 6) (Nat.sub_le (W k) 6)"));
 ck("api.Nat-transitivity",I.nat.content.includes("theorem lt_of_lt_of_le {n m k : Nat} : n < m → m ≤ k → n < k")&&N.split("Nat.lt_of_lt_of_le (by decide : 4 < 6)").length===3);
 ck("api.literal-simprocs",I.simprocs.content.includes("namespace Nat")&&I.simprocs.content.includes("builtin_dsimproc [simp, seval] reduceAdd")&&I.simprocs.content.includes("builtin_dsimproc [simp, seval] reduceDiv"));
 ck("api.Foundation-source",I.foundation.sha==="8a865176625283648a8a20dd2411ed77670eb0a2"&&I.foundation.content.includes("theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1"));
 ck("width.row-three",N.includes("(hr 3).2.2.1 4\n      (Nat.lt_of_lt_of_le (by decide : 4 < 6) (hf 3).1)"));
 ck("width.actual-row-nine",N.includes("let W : Nat → Nat := fun k => (iterPairs s L k).1")&&N.includes("have h49 : 4 < W 9 :=\n    Nat.lt_of_lt_of_le (by decide : 4 < 6) (hf 9).1\n  have hy9bound : Y 9 ≤ 9 := hterminal 4 h49"));
 ck("width.existing-physical-premise",N.includes("have hf (k : Nat) :\n      6 ≤ W k")&&O.includes("have hf (k : Nat) :\n      6 ≤ W k"));
 const growth="growth_1199 (R 6) (W 6) (B 6) (hr 6) (hw 6)\n        hp60 hp61 hp62 hd6 rfl (hb 6) hg6";ck("unchanged.later-growth-call",O.includes(growth)&&N.includes(growth));
 const st=F.original_receipts.find(x=>x.value?.kind==="compile")?.value;ck("failure.one-unaccepted-compile",F.status==="FIRST_SOURCE_COMPILE_FAILED_NO_ACCEPTANCE"&&st?.status==="FAILED"&&st.module===API.module&&st.elapsed_seconds===304.39292926&&st.returncode===1&&st.timed_out===false&&st.interrupted===false);
 ck("failure.original-source",Object.values(st.source_hashes_before).includes(D.original_source.sha256)&&eq(st.source_hashes_before,st.source_hashes_after));
 ck("failure.no-produced-object",Object.values(st.object_hashes_before).every(x=>x===null)&&Object.values(st.object_hashes_after).every(x=>x===null)&&F.interpretation.target_objects_produced===0&&F.interpretation.second_module_status==="UNATTEMPTED");
 ck("failure.strict-lint-cap",st.command.includes("-DwarningAsError=true")&&F.interpretation.original_heartbeat_limit===4000000);
 ck("failure.honest-excerpt",F.interpretation.original_raw_compiler_log_payload_downloaded===false&&F.interpretation.rendered_excerpt_matches_raw_compiler_digest===false);
 ck("scope.source-only",D.native_invocations===0&&D.small45_changes===0&&API.repair_independent_review===null&&API.native_acceptance===null);
 return{schema:"p196-independent-proof-repair-checks-v1",status:C.every(x=>x.status==="PASS")?"SOURCE_API_PASS_NATIVE_PENDING":"BLOCKED",checks_passed:C.filter(x=>x.status==="PASS").length,checks_failed:C.filter(x=>x.status==="FAIL").length,checks:C,repair_sites:loc,source:pin(N),audit:pin(A),full_type:nt,full_type_pin:pin(nt),native_executions:0,heartbeat_resolution:"UNVERIFIED"};
}
