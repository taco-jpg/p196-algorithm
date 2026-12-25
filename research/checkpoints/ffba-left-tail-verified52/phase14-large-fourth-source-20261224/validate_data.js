function validate(source,support,tuples,H){
 const checks=[],c=(id,ok)=>checks.push({id,pass:!!ok}),i=H.inspectLeanSource(source);
 c("source-pin",H.sha256(source)==="f023b2f68e24a92726673041343038fa1b4e1e2877acef366e6101b6e6dbeff7");
 c("source-size",H.utf8(source).length===5902);
 c("one-accepted-import",JSON.stringify(i.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix"]));
 c("two-endpoint-audits",i.audits.length===2);c("four-total-headers",Object.keys(i.declarations).length===4);
 c("resource-limit-four-million",source.includes("set_option maxHeartbeats 4000000"));
 c("no-proof-placeholder",!/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(source));
 c("no-simplifier-procedure-in-rw",!/\b(?:rw|rewrite)\s*\[[^\]\n]*Nat\.reduce(?:Mod|Div|Eq|Add)/.test(source));
 for(const p of ["hU : bounded U","hB : bounded B","hUword : U=4::8::16::j::Z","hjlo : 14≤j","hjhi : j≤18","hmap : phase14Prefix U=(11::B)++[16]","hV : V=2::4::8::f::H","hf : 7≤f","hr : exitCarry (f::H).reverse 0=0","hUform : U=N152CarrySeparation.NeutralRunInverse.aligned V 0 0"])c("retained-premise:"+p,source.includes(p));
 for(const p of ["have hjr : exitCarry (j::Z).reverse 0=1","have hBlen : 3≤B.length","have hcell : (j+1)%10+7=b2","have hb2 : 12≤b2","have hout : exitCarry (b2::B3).reverse 1=1","have hsmall : f+exitCarry H.reverse 0<10","let j := 2*f+exitCarry H.reverse 0","have hshape : U=4::8::16::j::"])c("proof-contract:"+p,source.includes(p));
 c("all-three-short-B-cases",source.split("simp only [List.length").length>=4);
 c("explicit-complete-length",source.includes("rw [phase14_length,hUword] at hlen"));
 c("actual-Z-reverse-carry-bound",source.includes("exit_bound Z.reverse 0"));
 c("actual-B-third-reverse-carry-bound",source.includes("exit_bound (b2::B3).reverse 1"));
 c("no-whole-cap-claim",!source.includes("ReturningLeftCap"));
 c("no-numerical-census",!/\b(?:Fin|of_decide_eq_true|native_decide)\b/.test(source));
 for(const[path,text]of Object.entries(support)){const t=tuples.find(t=>path.endsWith(t.module.split(".").pop()+".lean"));c("accepted-source:"+path,!!t&&H.sha256(text)===t.source_sha256);c("accepted-imports:"+path,!!t&&JSON.stringify(H.inspectLeanSource(text).imports)===JSON.stringify(t.imports));}
 return{status:checks.every(x=>x.pass)?"PASS_V8_SOURCE_BINDING":"FAIL",check_count:checks.length,checks,compiler_calls:0,proof_calls:0,numerical_queries:0};
}
