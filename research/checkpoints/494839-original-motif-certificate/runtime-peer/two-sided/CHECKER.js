function reviewMotifTwoSidedBody(input,H){
 const checks=[];const t=(n,p)=>checks.push({name:n,pass:!!p}),eq=(a,b)=>H.equal(a,b);
 const O=input.old.raw,N=input.current.raw,D=input.driver.raw,V=JSON.parse(input.inverse.raw),decls=JSON.parse(input.declarations.raw).declarations;
 for(const [k,r]of Object.entries(input))t("whole-input."+k,eq(H.textPin(r.raw),r.pin));
 t("inverse-before-pin",eq(V.before,input.old.pin)&&V.before_full_utf8===O);
 t("inverse-after-pin",eq(V.after,input.current.pin)&&V.after_full_utf8===N);
 t("driver-unchanged",eq(V.unchanged_driver,input.driver.pin));
 t("three-declared-regions",V.regions.length===3);
 let f=O;
 for(const [i,r]of V.regions.entries()){
  t("forward-before."+i,f.slice(r.offset_utf16,r.offset_utf16+r.before.length)===r.before);
  f=f.slice(0,r.offset_utf16)+r.after+f.slice(r.offset_utf16+r.before.length);
 }
 t("whole-forward",f===N);
 let b=N;
 for(let i=V.regions.length-1;i>=0;i--){
  const r=V.regions[i];t("reverse-after."+i,b.slice(r.offset_utf16,r.offset_utf16+r.after.length)===r.after);
  b=b.slice(0,r.offset_utf16)+r.before+b.slice(r.offset_utf16+r.after.length);
 }
 t("whole-reverse",b===O);
 const one=(s,x)=>s.split(x).length===2;
 for(const [i,r]of decls.entries()){
  t("retained-header."+i,one(N,r.full_header));
  if(!["MotifEdge","motif_edge_sound"].includes(r.name))t("retained-whole-declaration."+i,one(N,r.full_declaration));
 }
 const names=[...N.matchAll(/^(?:private )?(?:def|structure|theorem) ([A-Za-z_][A-Za-z_0-9.]*)/gm)].map(m=>m[1]);
 const expected=decls.map(r=>r.name);expected.splice(expected.indexOf("MotifEdge"),0,"pairPath_length","old_one_sided_cycle_no_gain");
 t("exact-declaration-order",eq(names,expected)&&names.length===16);
 t("new-helpers-private",N.includes("private theorem pairPath_length ")&&N.includes("private theorem old_one_sided_cycle_no_gain\n"));
 const fields=V.regions[1].after;
 t("preserved-full-state-fields",fields.includes("overflow : Nat\n  port : State\n  finish : State")&&fields.includes("start_valid : overflow ≤ 1"));
 t("same-original-paths",fields.includes("prefix : PairPath (initial overflow) a.left outLeft port")&&fields.includes("loop : PairPath port a.motif outMotif port")&&fields.includes("suffix : PairPath port a.right outRight finish"));
 t("same-terminal",fields.includes("terminal : Terminal finish a.center")&&fields.includes("center_layout : terminalCenter finish a.center = b.center"));
 t("explicit-total-gain",fields.includes("added : Nat\n  leftAdded : Nat\n  rightAdded : Nat\n  added_split : added = leftAdded + rightAdded"));
 t("left-gain-layout",fields.includes("left_layout : outLeft = (b.left ++ motifPower b.motif leftAdded) ++ bridge"));
 t("unchanged-cut-conjugacy",fields.includes("bridge_layout : b.motif ++ bridge = bridge ++ outMotif"));
 t("right-terminal-gain-layout",fields.includes("bridge ++ (outRight ++ (terminalExtra finish a.center).toList) = motifPower b.motif rightAdded ++ b.right"));
 const sound=V.regions[2].after;
 t("original-path-semantics-used",sound.includes("have hs := pairPath_semantics e.overflow e.start_valid"));
 t("all-exponent-transport",sound.includes("loop_power e.loop (k + 1)")&&sound.includes("← commute_power e.bridge_layout (k + 1)"));
 t("both-finite-powers-combined",sound.includes("((e.leftAdded + (k + 1)) + e.rightAdded)")&&sound.includes("have hsplit := e.added_split"));
 t("exact-terminal-and-center",sound.includes("(terminalExtra e.finish a.center).toList")&&sound.includes("rw [hout, e.center_layout]"));
 const audits=[...N.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),oldAudits=[...O.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 t("ordered-source-audits",eq(audits,oldAudits)&&audits.length===4);
 t("driver-audits",eq([...D.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),oldAudits.map(n=>"P196.OriginalMotifCertificate."+n)));
 t("nine-existing-driver-examples",([...D.matchAll(/^example\b/gm)]).length===9);
 t("unchanged-imports",eq([...N.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[...O.matchAll(/^import (.+)$/gm)].map(m=>m[1])));
 return{schema:"P196_MOTIF_TWO_SIDED_BODY_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,source_invocations:0,driver_invocations:0,native_invocations:0,original_endpoint_requests:0};
}
