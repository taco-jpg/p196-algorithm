function verify234CurrentSource(source,audit,parent,parentAudit,roomSource,ancestor,matchedSource,actualAdmission,defs,comparisons,H,U,S,generate,render) {
 const checks=[],add=(id,pass,detail)=>checks.push({id,pass:!!pass,detail}),fp=x=>H.fingerprint(x),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ds=U.decls(source),ad=U.decls(audit),pd=U.decls(parent),rd=U.decls(roomSource),by=Object.fromEntries(ds.map(d=>[d.name,d])),pb=Object.fromEntries(pd.map(d=>[d.name,d])),rb=Object.fromEntries(rd.map(d=>[d.name,d]));
 const names=["same_seven_eight_nine_low011_successor","same_small_low110_five_thirteen_nine_successor"],arity=[18,17],query=s=>Array.from(s.matchAll(/^#(check|print axioms)\s+([^\n]+)$/gm),m=>[m[1],m[2].trim()]);
 add("source-whole-pin",fp(source).git_blob_sha1==="90e303ba76367e9b06dd3dc5a65dab1a5a927c68",fp(source));
 add("audit-whole-pin",fp(audit).git_blob_sha1==="b5f43db181900c69c02a05058c7baede445c9b95",fp(audit));
 add("actual-parent-source",fp(parent).git_blob_sha1==="1a17abdd414655d401c1c4517140ec49e3f2457f",fp(parent));
 add("actual-parent-audit",fp(parentAudit).git_blob_sha1==="a7a035a93585db5c063a657a3c6ad6c4631e70c1",fp(parentAudit));
 add("actual-parent-admission",fp(actualAdmission).git_blob_sha1==="90c0e2b005f8568e6dbef48e29d0daeea483b4d5",fp(actualAdmission));
 add("sole-import",same(Array.from(source.matchAll(/^import\s+(.+)$/gm),m=>m[1]),["OneEightLow111SmallSurvivorSuccessor"]),"no229 or other new-source dependency");
 add("audit-import",same(Array.from(audit.matchAll(/^import\s+(.+)$/gm),m=>m[1]),["OneEightLow111FiveThirteenNineSuccessor"]),"current source only");
 add("public-inventory",same(ds.filter(d=>d.kind==="theorem"&&!d.private).map(d=>d.name),names),names);
 add("literal-inventory",same(ad.map(d=>d.name),names.map(n=>"literal_"+n)),ad.map(d=>d.name));
 add("source-query-inventory",same(query(source),names.flatMap(n=>[["check",n],["print axioms",n]])),query(source));
 add("audit-query-inventory",same(query(audit),names.flatMap(n=>[["check","literal_"+n],["print axioms","literal_"+n]])),query(audit));
 for(const [label,raw] of [["source",source],["audit",audit]]){
  add(label+":autoImplicit",raw.includes("set_option autoImplicit false"),"exact option");
  add(label+":async",raw.includes("set_option Elab.async false"),"exact option");
  const clean=raw.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/^#print axioms.*$/gm,"");
  add(label+":no-placeholder",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean),"source-only static scan");
 }
 for(const n of ["row_bit","row_high","row_low","row_ng","current_small_low110_scalar"])add("exact-parent-helper:"+n,by[n].block.trim()===pb[n].block.trim(),fp(by[n].block.trim()));
 add("exact-room-helper",by.room_after_nonhead.block.trim()===rb.room_after_nonhead.block.trim(),fp(by.room_after_nonhead.block.trim()));
 const allDefs=pd.concat(U.decls(ancestor),U.decls(matchedSource),ds).filter(d=>d.kind==="def");
 add("definition-count",defs.length===12,defs.length);
 for(const d of defs){const matches=allDefs.filter(x=>x.name===d.name);add("definition-whole:"+d.name,matches.length===1&&matches[0].block===d.block,fp(d.block));}
 const flat=h=>h.groups.flatMap(g=>g.names.map(n=>({name:n,type:g.type})));
 for(let i=0;i<names.length;i++){
  const d=by[names[i]],a=ad.find(d=>d.name==="literal_"+names[i]),h=S.binders(d.header),ah=S.binders(a.header),c=comparisons[i],hb=flat(h),ab=flat(ah);
  add("arity:"+names[i],h.args.length===arity[i]&&ah.args.length===arity[i],{source:h.args,literal:ah.args});
  add("comparison-source-binding:"+names[i],h.result===c.source_result&&same(h.args,c.source_args),"exact current source type");
  add("comparison-literal-binding:"+names[i],ah.result===c.literal_result&&same(ah.args,c.literal_args),"exact current full literal type");
  for(let k=0;k<hb.length;k++){const b=c.binders[k];add("full-binder:"+names[i]+":"+k,b.name===hb[k].name&&b.literal_name===ab[k].name&&b.source_type===hb[k].type&&b.literal_type===ab[k].type&&b.pass&&same(b.source_ast,b.literal_ast),{name:b.name,source_type:b.source_type,literal_type:b.literal_type});}
  add("full-result:"+names[i],c.result.pass&&same(c.result.source_ast,c.result.literal_ast)&&c.result.literal_expansions.length===0,{source_expansions:c.result.source_expansions,literal_expansions:c.result.literal_expansions});
  add("full-application:"+names[i],a.body.trim()==="by\n  exact "+names[i]+" "+h.args.join(" "),a.body);
 }
 add("complete-audit-regeneration",generate(source,U,S,render)===audit,"exact whole literal body generation from full selected types");
 const parentHeader=S.binders(pb.same_small_low110_surviving_next_support.header),adapter=by.same_small_low110_five_thirteen_nine_successor,ah=S.binders(adapter.header),aAst=S.expanded(ah.result).ast;
 add("original17-telescope",same(ah.groups,parentHeader.groups),ah.groups);
 add("whole-original-parent-left",aAst.op==="∧"&&same(aAst.left,S.expanded(parentHeader.result).ast),parentHeader.result);
 add("one-parent-call",(adapter.body.match(/same_small_low110_surviving_next_support/g)||[]).length===1,"same state supplied once");
 add("parent-retained-copy",adapter.body.includes("have retained := previous")&&adapter.body.includes(":= retained")&&adapter.body.includes("refine ⟨previous,?_,?_⟩"),"whole parent untouched");
 add("exact-original-guards",ah.result.includes("L i=5 →")&&ah.result.includes("L i=13 →")&&(ah.result.match(/U \(i\+1\)=9/g)||[]).length===2,"Q5/Q13 and same followingU9 guards");
 add("same-original-j",adapter.body.includes("let j := i+1")&&adapter.body.includes("SevenEightNineLow011Entry P U W L j returnedBase"),"same i+1");
 add("exact-q5-base8",adapter.body.includes("advance 8 (Or.inl ⟨five,rfl⟩) nine"),"original Q5 branch");
 add("exact-q13-base7",adapter.body.includes("advance 7 (Or.inr ⟨thirteen,rfl⟩) nine"),"original Q13 branch");
 add("reflected011-derived",adapter.body.includes("have reflected : a=0 ∧ b=1 ∧ c=1 := by omega"),"derived from original current-row balance");
 const g=by.same_seven_eight_nine_low011_successor.body,state=by.SevenEightNineLow011Entry.body,support=by.SevenEightNineSuccessorSupport.body,phase=by.SevenEightNineNextPhase.body;
 add("exact-entry-base7or8",state.includes("(base=7 ∨ base=8)")&&state.includes("Matched P W i base ∧ U i=9"),"same selected match");
 add("exact-entry-low011",state.includes("carry U i=0 ∧ carry T i=1 ∧ carry R i=1"),"physical low carries");
 add("exact-entry-reflected011",state.includes("carry U (L-i)=0 ∧ carry T (L-i)=1 ∧ carry R (L-i)=1"),"physical incoming reflected carries");
 add("entry-retained",support.includes("SevenEightNineLow011Entry P U W L i base ∧ j<W"),"full inlet and derived room");
 add("current18-18",support.includes("T i=18 ∧ R i=18"),"current T/R conclusion");
 add("actual-q17or18",support.includes("Q i=17+c ∧ (Q i=17 ∨ Q i=18)"),"actual free reflected R bit");
 add("actual-following-rows",support.includes("SmallLow011SelectedRows U L j"),"all following low/reflected bits and equations");
 add("following-u-bounds",support.includes("6≤U j ∧ U j≤9"),"same next ancestor row");
 add("q17-sharpening",support.includes("(Q i=17 → U j≤7)"),"current Q17 conditional");
 add("q18-sharpening",support.includes("(Q i=18 → 7≤U j)"),"current Q18 conditional");
 add("base8-normal-range",phase.includes("nextBase≤1 ∧ Matched P W j nextBase ∧ U j=8+nextBase"),"matched0/1 retained");
 add("base8-lower",phase.includes("LowerMismatch P W j ∧ U j=7"),"actual lower7 retained");
 add("base7-normal-range",phase.includes("nextBase≤2 ∧ Matched P W j nextBase ∧ U j=7+nextBase"),"matched0..2 retained");
 add("base7-lower",phase.includes("LowerMismatch P W j ∧ U j=6"),"actual lower6 retained");
 add("room-before-next-bit",g.indexOf("have room : j<W")<g.indexOf("have bOne : b=1")&&g.includes("room_after_nonhead P W i hP inside hP0 notHead"),"no circular width argument");
 add("same-ancestor-call",g.includes("same_matched_ancestor_phase_step P U W i base")&&g.includes("hP room hGrowP hPU (by omega) matched"),"existing exact11 API");
 add("lower-bound-before-bit",g.indexOf("have uLower : 6≤U j")<g.indexOf("have bOne : b=1")&&g.includes("have nextTLower : 12≤T j"),"next-row lower bound forces actual b1");
 add("full-physical-tuple",g.includes("nextT,nextR,nextQ,highURow,highTRow,highRRow"),"all actual next row emissions/cuts");
 return {schema:"p196-author234-current-data-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY":"FAILED",comparisons:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,independent_review:false,native:0,old_suites:0,provider_native:0,scalar_enumeration:0};
}
