function(i,H,B){
 const checks=[];const c=(name,pass)=>checks.push({name,pass:!!pass});
 c("source exact sha",H(i.source)===i.source_sha256);c("source exact bytes",B(i.source)===i.source_bytes);
 c("original source commit",i.commit.sha==="bf33221174eb6437f00573200daece95dfefb1d8");
 c("current metadata commit",i.currentCommit.sha==="b883c5e3929c80c4c1ce7f2c73f8b6d46f175e17");
 c("current metadata sole parent",i.currentCommit.parents.length===1&&i.currentCommit.parents[0].sha===i.commit.sha);
 c("source tree unchanged",i.currentDirectory.find(x=>x.name==="source_text").sha===i.sourceTree.sha);
 c("manifest unchanged",i.currentDirectory.find(x=>x.name==="manifest.json").sha===i.directory.find(x=>x.name==="manifest.json").sha);
 c("three complete current headers",JSON.stringify(i.currentHeaders)===JSON.stringify(i.headers));
 c("doc-comment extraction error preserved",i.oldHeaders[1].statement!==i.headers[1].statement);
 c("one module three audits",i.manifest.module_count===1&&i.manifest.endpoint_audit_count===3);
 c("source-only outside32",i.manifest.status==="SOURCE_ONLY_UNCOMPILED_OUTSIDE_COMPLETION32");
 c("exact three audits",i.source.match(/^#print axioms /gm).length===3);
 c("no admission or native_decide",!/\b(sorry|admit|native_decide)\b/.test(i.source));
 c("same original Q",i.source.includes("(h : ReturningLeftCap 0 Q)"));
 c("true reverse inlet zero",i.source.includes("let c := exitCarry A.reverse 0"));
 c("true residual forward inlet",i.source.includes("(digits A (a/10)++[2+exitCarry A (a/10)])"));
 c("complete residual terminal4",i.source.includes("phase6Residual A a=U++[4]"));
 c("actual full source collars",i.source.includes("(L++[2,2]) (Z++[4,4])"));
 c("actual whole-source selected pad",i.source.includes("[1+exitCarry L.reverse 0]"));
 c("nil source physical-head contradiction",i.source.includes("simp [phase6Prefix,digits,exitCarry] at he"));
 c("nil residual full-length contradiction",i.source.includes("have he := congrArg List.length hfull")&&i.source.includes("exact hUne (List.length_eq_zero_iff.mp (by omega))"));
 c("same source factor",i.source.includes("∃ a A, bounded A ∧ A≠[] ∧ L=a::A"));
 c("actual phase6 Accept conversion",i.source.includes("change Accept (leftFrame (tableFrame 6) 0 2 4)\n    (Q 6++[2,2]) (Q 7++[4,4]) at h6"));
 c("pending SevenEight exact source",H(i.pending.source)===i.pending.sha256);
 c("pending SevenEight actual interface",i.pending.source.includes("theorem returning_phase7_eight_complete_cut"));
 c("accepted private inverse reused",i.source.includes("`UniformCapLeftTailDynamics.RootEightBackwardArithmetic.digit_preimage_pair"));
 for(const a of i.api){c(a.key+" accepted source hash",H(a.text)===a.accepted_tuple.source_sha256);c(a.key+" accepted object tuple",/^[0-9a-f]{64}$/.test(a.accepted_tuple.object_sha256));}
 const zero=i.api.find(a=>a.key==="Zero").text;
 for(const f of ["lowIn=0","highLeft0=[1]","highLeft1=[2]","highRight0=[]","targetLeft=[]","targetRight.length=1"])c("accepted same frame6 field "+f,zero.includes("(tableFrame 6)."+f));
 c("inverse target API",i.api.find(a=>a.key==="Backward").text.includes("x=d ∨ x=d+9"));
 c("ReturningLeftCap namespace",i.api.find(a=>a.key==="LeftPhase").text.includes("namespace N76UniformCapAccounting"));
 return{status:checks.every(x=>x.pass)?"PASS_STATIC_TEXT_AND_HASH_CHECKS":"FAIL",passed:checks.filter(x=>x.pass).length,total:checks.length,checks,compiler_calls:0,query_calls:0,accepted_object_reads:0};
}
