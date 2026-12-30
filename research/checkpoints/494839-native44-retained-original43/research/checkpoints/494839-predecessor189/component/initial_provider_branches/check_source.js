function checkProviderComposition(I,H,E){
 const checks=[],ck=(name,pass)=>{checks.push({name,pass});if(!pass)throw Error(name);};
 const flat=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const own=I.sources.flatMap(s=>E(s.text,s.module,s.path,ck));
 const map=new Map([...I.sources,...I.references,...I.history].map(s=>[s.pin.git_blob,s]));
 for(const s of map.values())ck("whole.source."+s.module+"."+s.pin.git_blob,eq(H.pin(s.text),flat(s.pin)));
 for(const d of [...own,...I.called]){
  const s=map.get(d.source.git_blob),k=d.qualified_name;
  ck(k+".full.source",!!s);ck(k+".reconstruct",d.type+d.separator+d.body===d.full);
  for(const part of ["full","type","body"])ck(k+"."+part+".pin",eq(H.pin(d[part]),flat(d[part+"_pin"])));
  const a=H.utf8(s.text).slice(d.start_byte,d.end_byte),b=H.utf8(d.full);
  ck(k+".interval",a.length===b.length&&a.every((v,i)=>v===b[i]));
 }
 ck("own.count",own.length===16);
 ck("called.count",I.called.length===37);
 ck("two.subjects",I.sources.length===2);
 const branches=I.sources[0],fresh=I.sources[1],old=I.history[0],delta=I.delta;
 let forward=old.text;
 for(const [i,op]of delta.operations.entries()){
  ck("inverse.unique.anchor."+i,forward.split(op.anchor).length===2);
  forward=forward.replace(op.anchor,op.kind==="insert_after"?op.anchor+op.value:op.value+op.anchor);
 }
 ck("inverse.whole.forward",forward===branches.text);
 let back=branches.text;
 for(const [i,op]of [...delta.operations].reverse().entries()){
  const pair=op.kind==="insert_after"?op.anchor+op.value:op.value+op.anchor;
  ck("inverse.unique.current."+i,back.split(pair).length===2);
  back=back.replace(pair,op.anchor);
 }
 ck("inverse.whole.backward",back===old.text);
 const oldOwn=E(old.text,old.module,"history/initial/"+old.path,ck);
 for(const d of oldOwn){
  const current=own.find(r=>r.qualified_name===d.qualified_name);
  for(const part of ["full","type","body"])ck("history."+d.name+"."+part,current[part]===d[part]);
 }
 const prior=I.prior_two_third_final;
 const finalNames=[
 ["caps_original_selected16_initial_component_cover","ComponentCover"],
 ["caps_original_selected16_initial_remaining_provider_cover","RemainingProviderCover"]
 ];
 const statements=[];
 for(const [name,cover]of finalNames){
  const d=own.find(r=>r.name===name);
  const expected=prior.type.replace("caps_original_selected16_initial_two_third_cover",name).replace("InitialTwoThirdCover rows b code.val",cover+" rows b code.val");
  ck("original.type.exact."+name,d.type===expected);
  ck("original.binders."+name,d.full.includes(I.original_binders));
  ck("same.original.arguments."+name,d.body.includes("width rows hc b hb hw12 h20 hA hB hC hD h18 hN h21 h36\n      hw15 hV hK hxy"));
  ck("same.witnesses."+name,d.body.includes("exact ⟨i,code,facts,member,code_eq,correlated,"));
  ck("no.certificate.premise."+name,!d.type.includes("FreshForcedClaims")&&!d.type.includes("hclaims"));
  statements.push({name,before:prior.type,after:d.type,operations:[["caps_original_selected16_initial_two_third_cover",name],["InitialTwoThirdCover rows b code.val",cover+" rows b code.val"]]});
 }
 const remaining=own.find(d=>d.name==="caps_original_selected16_initial_remaining_provider_cover");
 ck("phase27.derived.internally",remaining.body.includes("Terminal20TwelvePhase27Guard.caps_phase20_low_twelve_phase27_prefix\n    width rows hc b hb (by omega) h20 hA hB hC hD h18 hN h21).1"));
 const removal=own.find(d=>d.name==="caps_component_cover_without_earlier_two");
 ck("whole.earlier.two.consumer",removal.body.includes("Terminal22Selected16EarlierTwoExclusion.caps_earlier_two22_excluded\n        width rows hc b hb hw15 h27 h36 hEarlier"));
 ck("same.pending.two",removal.body.includes("exact Or.inl hPendingTwo"));
 ck("same.fresh",removal.body.includes("exact Or.inr (Or.inl hFresh)"));
 ck("same.pending.third",removal.body.includes("exact Or.inr (Or.inr hPendingThird)"));
 for(const n of ["pendingTwo0","pendingThird0","pendingThird3"]){
  const d=I.called.find(r=>r.name===n);ck("literal.empty."+n,d.body.trim()===".empty");
 }
 const exactSteps=own.find(d=>d.name==="FreshForcedClaims");
 for(const s of [22,23,24])ck("fresh.claim."+s,exactSteps.full.includes("ForcedStepClaim "+s+" "));
 ck("fresh.three.claims",(exactSteps.full.match(/ForcedStepClaim /g)||[]).length===3);
 ck("fresh.one.two.explicit",exactSteps.type.includes("(one two : Nat → Nat → Forest)"));
 const thin=own.find(d=>d.name==="caps_fresh22_to25");
 ck("fresh.reuses.existing",thin.body.includes("exact caps_forced22_to25 width rows hc b hb hw15 h27 h36 code hcode\n    one two freshSequence hclaims.1 hclaims.2.1 hclaims.2.2 hstart"));
 ck("fresh.own.actual.entry",thin.body.includes("Or.inr (Or.inr hFresh)"));
 ck("fresh.explicit.claim.premise",thin.type.includes("(hclaims : FreshForcedClaims one two code)"));
 ck("fresh.actual.packed.equality",thin.type.includes("highCarry (b+22)")&&thin.type.includes("2*highCarry (b+23)")&&thin.type.includes("4*highCarry (b+24)"));
 ck("fresh.no.free65.assumption",!thin.full.includes("Free65"));
 const sourceIndex=I.sources.map(s=>{
  const imports=[...s.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  const direct=imports.map(m=>{const r=I.references.find(x=>x.module===m);ck("direct.import."+s.module+"."+m,!!r);return{module:m,pin:r.pin};});
  const prints=[...s.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
  ck("no.escape."+s.module,!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom |^unsafe /gm.test(s.text));
  ck("no.new.finite.evaluation."+s.module,!/decide \+kernel|\bFin\.cases\b/.test(s.text));
  return{module:s.module,path:s.path,pin:s.pin,imports,direct_import_sources:direct,printed_declarations:prints.map(n=>"W20ScalarT240."+s.module.split(".").at(-1)+"."+n),prior_status:s.status};
 });
 ck("nine.prints",sourceIndex.reduce((n,s)=>n+s.printed_declarations.length,0)===9);
 return{
  api:{schema:"p196-selected16-initial-provider-branches-full-api-v1",status:"AUTHOR_SOURCE_API_COMPLETE_NATIVE_PENDING",own,called:I.called,source_map:[...I.sources,...I.references].map(s=>({module:s.module,path:s.path,pin:s.pin})),counts:{own:own.length,called:I.called.length,full_current_texts:I.sources.length+I.references.length},standard_library:["List.mem_append","List.not_mem_nil","False.elim","Or.inl","Or.inr","Nat inequalities via omega"],qualification:"Full source/type/body intervals, without native elaboration or any claim that pending provider certificates exist."},
  comparison:{schema:"p196-selected16-initial-provider-branches-author-comparison-v1",status:"ALL_STATIC_CHECKS_PASS",checks,counts:{checks:checks.length,passed:checks.length,own:own.length,called:I.called.length,full_texts:map.size},finite_evaluations:0,Lean_invocations:0,recurrence_or_graph_calls:0},
  source_index:{schema:"p196-selected16-initial-provider-branches-source-index-v1",status:"SOURCE_ONLY_NO_NATIVE_SCOPE_CHANGE",sources:sourceIndex,counts:{subjects:2,prints:9},full_import_closure:"NOT_RECOMPUTED_OR_NATIVE_FROZEN"},
  statement_deltas:{schema:"p196-selected16-initial-provider-branches-original-statement-deltas-v1",records:statements},
  exact_append_inverse:delta
 };
}
