return function(I){
 const {H,U,bareDecl}=new Function(I.utilities+"return{H,U,bareDecl};")(),checks=[];
 const ck=(label,ok,details)=>checks.push({label,ok:!!ok,...(details===undefined?{}:{details})});
 const n="three_growing_following_four_D_profiles",old=U.signature(I.original,n),now=U.signature(I.source,n),decl=U.decl(I.source,n);
 ck("original source identity",H.textPin(I.original).git_blob==="b840c3c9660d445e8727e1b9c9d664677d220847");
 ck("exact original full15 public type",old.source_type===now.source_type&&now.names.length===15);
 ck("15 ordered caller operands",JSON.stringify(old.names)===JSON.stringify(now.names));
 ck("exact imported audit",I.audit===I.originalAudit&&H.textPin(I.audit).git_blob==="cd04b9360d829ae91e15d20837f3fd5fe08ac53f");
 ck("complete inverse",I.source.replace(I.inverse.insertedHelpers,"").replace(I.inverse.afterDeclaration,I.inverse.beforeDeclaration)===I.original);
 ck("inverse declaration targets",I.inverse.beforeDeclaration===U.decl(I.original,n)&&I.inverse.afterDeclaration===decl);
 for(const h of ["back_bit","growing_balance","column_constraints"])ck("literal donor "+h,bareDecl(I.source,h)===bareDecl(I.original,h));
 const names=["repair_first_ae","repair_second_ae","repair_first_f_balance","repair_second_f_balance","repair_first_f_rows","repair_second_f_rows"];
 ck("six new private helpers",names.every(h=>I.source.split("private theorem "+h).length===2)&&I.helpers===I.inverse.insertedHelpers);
 ck("imports options namespace exact",I.source.slice(0,I.source.indexOf(I.helpers))===I.original.slice(0,old.start));
 ck("query and suffix exact",I.source.slice(I.source.indexOf(decl)+decl.length)===I.original.slice(I.original.indexOf(I.inverse.beforeDeclaration)+I.inverse.beforeDeclaration.length));
 ck("public body has no omega",!/\bomega\b/.test(decl.slice(decl.indexOf(":= by"))));
 ck("no unfinished proofs or new axioms",!/\b(sorry|admit|native_decide)\b|^\s*axiom\b/m.test(I.source));
 ck("48 explicit scalar proof leaves",I.casePlan.length===48);
 let valid=0;const seen=new Set();
 for(const c of I.casePlan){
  const first=c.lemma==="first",F=c.A+10*c.n-(first?5:6)-c.b;
  const lo=Math.max(0,10*c.n-F),hi=Math.min(1,10*c.n+9-F),xl=Math.max(0,10*c.b-F),xh=Math.min(1,10*c.b+9-F);
  const feasible=F>=0&&F<=18&&lo<=hi&&xl<=xh;let ok=(c.row!==null)===feasible;
  if(feasible){valid++;seen.add(c.row);const g=I.groups[c.row],t=g.tuple;ok=ok&&F===t[0]&&c.A===t[1]&&c.D===t[3]&&c.n===t[4]&&c.b===t[5]&&(!first||c.c===t[7]);ok=ok&&([4,9,10,12].includes(c.row)?lo===hi&&xl===xh&&lo===(c.row===4?0:1)&&xl===g.free_ports[0][1]:lo===0&&hi===1&&xl===0&&xh===1);}
  ck("leaf "+[c.lemma,c.D,c.c,c.n,c.b].join("/"),ok,{F,lowerBitInterval:[lo,hi],nextBackBitInterval:[xl,xh],originalRow:c.row});
 }
 ck("all13 original correlated rows used once",valid===13&&seen.size===13);
 ck("A/E following reflected variables retained",names.slice(0,2).every(h=>U.signature(I.source,h).names.includes("ex")));
 ck("only same three point maps",decl.includes("rw [hMaps.1] at hFA")&&decl.includes("rw [hMaps.2.1,hPreviousBackA] at hAE")&&decl.includes("rw [hMaps.2.2] at hED"));
 ck("5/14 boundary phases",decl.includes("hPhaseZero : carry f i=0 → f (i-1)=5")&&decl.includes("hPhaseOne : carry f i=1 → f (i-1)=14"));
 ck("6/15 boundary phases",decl.includes("hParent : f (i-1)=6 ∨ f (i-1)=15")&&decl.includes("hPhaseOne : carry f i=1 → f (i-1)=15"));
 ck("one build no native",I.history.sourceBuilds===1&&I.history.nativeCommands===0);
 const findings=["Exact full15 statement/audit, donor3, options/imports/query preserved.","Six private arithmetic lemmas replace the original monolithic proof; public composition has no omega.","48 arithmetic proof leaves retain all13 old correlated rows; no608-choice classifier rerun.","Public equalities, phase splits and disjunction injections preserve all following A/E free bits.","Original compilation passed; replay exceeded its fixed limit and audit did not run.","No timeout diagnosis or predicted speedup is established.","Changed-source Lean compile/default replay/imported audit remain unexecuted; this is source review only."];
 return {schema:"p196-full15-proof-structure-author-report-v1",status:checks.every(c=>c.ok)?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL_SOURCE_COMPARISON",checks,findings,checkCount:checks.length,findingCount:findings.length,source:H.textPin(I.source),audit:H.textPin(I.audit),native:null,originalEnumerationReplay:false,sourceBuildReplay:false};
};