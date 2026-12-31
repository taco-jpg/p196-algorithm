return function check(R,H,parserSource,auditReaderSource,inventory,map){
 const P=Function(parserSource)(),A=Function("return ("+auditReaderSource+");")(),checks=[];
 const eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b});
 const yes=(n,a)=>eq(n,!!a,true),s=k=>R[k].body,id=k=>R[k].identity,j=k=>JSON.parse(s(k));
 const norm=x=>P.mask(x).replace(/\s+/g,"").trim();
 const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.blob});
 const same=(n,a,b)=>eq(n,pin(a),pin(b));
 const clean=d=>{const declaration=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};};
 const ds=k=>P.scan(s(k)).map(clean),d=(k,n)=>{const v=ds(k).find(x=>x.name===n);if(!v)throw Error(k+":"+n);return v;};
 for(const[k,r]of Object.entries(R)){same("whole-input:"+k,H.ident(r.body),r.identity);yes("whole-read:"+k,r.whole_readback);}
 for(const[group,rows]of Object.entries(inventory.groups))for(const row of rows){
  const entry=Object.entries(R).find(([,r])=>r.identity.git_blob===row.owner.git_blob);
  yes("literal-owner:"+group+":"+row.name,!!entry);
  const dec=d(entry[0],row.name);
  eq("literal-declaration:"+group+":"+row.name,row.declaration,dec.declaration);
  eq("ordered-arguments:"+group+":"+row.name,row.args,dec.args);
 }
 const supply=j("Q78B_SUPPLY_PUBLISHED"),parent=d("C7_MIXED_SOURCE","retain_same_ten_eight_all_low_return");
 eq("Original9-declaration",supply.original_nine.declaration,parent.declaration);
 eq("Original9-nine-arguments",parent.args,["t","P","d","p","g","ht","old","fourth","start"]);
 yes("Original9-parent-first",parent.body.includes("exact ⟨parent,"));
 const phase=d("C7_MIXED_SOURCE","TenEightAllLowReturnPhaseAt");
 eq("phase-whole-body",supply.phase.full_body,phase.body);
 const Cstep="SameNongrowingFourStep ((t - 9) - 1) K b c H\n            [5,9,4,16] [2,14,11,17]";
 yes("SAME-C-existing-step",phase.body.includes(Cstep));
 eq("SAME-C-field86",supply.phase.relevant_fields.find(x=>x.index===86).text,Cstep);
 yes("existing-unconditional-room",phase.body.includes("∧ 8 ≤ L ∧ wordPrefix (columnSum a L) 4 = [10,18,9,12]"));
 const step=d("Q78_B_ACTUAL_STEP_OWNER","SameNongrowingFourStep");
 for(const span of ["Canonical (orbit 196 (t-1)) e K","K = L","nextWidth (columnSum e K) K = L","(∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i)","DecimalDigits.carry (columnSum e K) K = 0","wordPrefix (columnSum e K) 4 = s","NoOverflow p (wordPrefix (columnSum e K) 4) 0 0"])
  yes("C-step:"+span,step.body.includes(span));
 eq("6c103-thirteen-inputs",d("C_TO_B_SAME_C_SUPPLIER","actual_ten_eighteen_to_fourteen").arity,13);
 const fam=d("Q78B_SOURCE_INITIAL_PUBLISHED","EightEightPredecessorCases");
 for(const vs of [[4,8,1,9,15],[4,8,1,14,14],[9,7,11,14,4]])
  yes("B-family:"+vs.join(","),new RegExp("b\\s+4\\s*=\\s*"+vs[0]+"\\s*∧\\s*b\\s+5\\s*=\\s*"+vs[1]+"\\s*∧\\s*b\\s+6\\s*=\\s*"+vs[2]+"\\s*∧\\s*b\\s+7\\s*=\\s*"+vs[3]+"\\s*∧\\s*b\\s+8\\s*=\\s*"+vs[4]).test(fam.body));
 const direct=d("C_TO_B_TWO_FOURTEEN_DESCENT_OWNER","actual_two_fourteen_return_or_remaining");
 eq("direct-six-arguments",direct.args,["t","L","d","hL","hd","hp"]);
 eq("direct-exact-conclusion",direct.type,"SixteenStepReturn t L ∨ RemainingOuterOccurrence t L");
 eq("direct-header-map",map.directly_reusable_contract.exact_header,direct.header);
 eq("direct-not-strict-only",map.directly_reusable_contract.direct_strict_return,false);
 eq("exact-residual-arms",norm(d("C_TO_B_TWO_FOURTEEN_DESCENT_OWNER","RemainingOuterCase").body),norm("p = 0 ∨ (p = 1 ∧ z = 0) ∨ (p = 1 ∧ z = 1 ∧ c = 1 ∧ OneGrowingResidual (t-7) J7 r)"));
 const strict=d("C_TO_B_SIXTEEN_RETURN_OWNER","SixteenStepReturn");
 for(const span of ["(t-16)","K+5 = L","8 ≤ K","t-16 < t","K < L","[2,14,11,17]"])yes("strict-return:"+span,strict.body.includes(span));
 yes("least-width-additional-premise",d("C_TO_B_SIXTEEN_RETURN_OWNER","least_width_eighteen_zero_impossible").binders.includes("hminimal : ∀ u K, TwoFourteenOccurrence u K → L ≤ K"));
 yes("global-residual-additional-premise",d("C_TO_B_TWO_FOURTEEN_DESCENT_OWNER","no_two_fourteen_of_no_remaining").binders.includes("hclosed : ∀ t L, RemainingOuterOccurrence t L → False"));
 const frame=d("C_TO_B_TWO_FOURTEEN_DESCENT_OWNER","SevenStepFrame");
 for(const span of ["J1 = L","J2+1 = J1","J3 = J2","PreviousColumnRow (t-2) J2 e2 e3 J3 0","wordPrefix (columnSum e3 J3) 4 = [5,7,9,14]"])yes("existing-frame:"+span,frame.body.includes(span));
 const plan=j("C_TO_B_EXISTING_PROVIDER_PLAN").providers["P196.Actual196TwoFourteenOuterDescent"],gate=j("C_TO_B_DESCENT_ORIGINAL_GATE"),target=gate.targets[6],receipt=j("C_TO_B_DESCENT_STRICT_RECEIPT");
 eq("historical-target6",target.module,"P196.Actual196TwoFourteenOuterDescent");
 for(const[n,src]of [["plan",plan.source],["gate",target.source_pin],["strict",receipt.source]])same("581de-source:"+n,src,id("C_TO_B_TWO_FOURTEEN_DESCENT_OWNER"));
 same("581de-plan-object",plan.object,target.object_pin);same("581de-strict-object",receipt.object,target.object_pin);
 same("581de-strict-record",target.strict_result,id("C_TO_B_DESCENT_STRICT_RECEIPT"));
 same("581de-gate-record",plan.evidence.gate,id("C_TO_B_DESCENT_ORIGINAL_GATE"));
 eq("581de-strict-exit",receipt.exit_code,0);eq("581de-gate-status",target.status,"PASSED");
 eq("581de-replay-audit-exits",target.stages.map(x=>x.exit_code),[0,0]);
 eq("581de-SAME-object",target.same_object_after_replay_and_audit,true);
 same("581de-strict-stdout",receipt.log,id("C_TO_B_DESCENT_ORIGINAL_AXIOMS"));
 same("581de-imported-stdout",target.stages[1].log_pin,id("C_TO_B_DESCENT_ORIGINAL_AXIOMS"));
 eq("581de-classification",plan.evidence.kind,"ORIGINAL_RESEARCH_THREE_GATES_1210S");
 eq("581de-no-fulltype-imputation",plan.evidence.full_type_gate_imputed,false);
 eq("581de-no-canonical-adoption",plan.evidence.canonical_adoption_imputed,false);
 yes("581de-endpoint-audited",target.audited_public_theorems.includes(direct.qualified));
 const allowed=["propext","Classical.choice","Quot.sound"];
 for(const[n,ax]of Object.entries(target.imported_axioms))yes("581de-axioms:"+n,ax.every(x=>allowed.includes(x)));
 for(const tag of ["NATIVE32","NATIVE49_B"]){
  const src="C_TO_B_"+tag+"_SOURCE",audit="C_TO_B_"+tag+"_AUDIT",result=j("C_TO_B_"+tag+"_RESULT");
  const allAssertions=A(s(audit),P),assertions=allAssertions.filter(a=>a.proof.startsWith("exact ")),sourceDecls=ds(src);
  const axiomQueries=[...s(audit).matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  same(tag+":source",result.source,id(src));same(tag+":audit",result.audit,id(audit));
  eq(tag+":accepted",result.accepted,true);eq(tag+":status",result.status,"COMPILE_REPLAY_FULL_AUDIT_PASS");
  eq(tag+":gate-order",result.stages.map(x=>x.kind),["compile","replay","audit"]);
  eq(tag+":zero-exits",result.stages.map(x=>x.returncode),[0,0,0]);
  eq(tag+":all-pass",result.stages.map(x=>x.status),["PASS","PASS","PASS"]);
  eq(tag+":audit-count",assertions.length,result.endpoints.length);
  eq(tag+":expected-count",assertions.length,tag==="NATIVE32"?5:1);
  eq(tag+":expected-args",assertions.reduce((n,a)=>n+a.args.length,0),tag==="NATIVE32"?34:10);
  for(let i=0;i<result.endpoints.length;i++){
   const e=result.endpoints[i],dec=sourceDecls.find(x=>x.qualified===e.name),a=assertions[i];
   yes(tag+":endpoint:"+i,!!dec);eq(tag+":ordered-args:"+i,e.arguments,dec.args);
   eq(tag+":result-type:"+i,norm(e.raw_type),norm(dec.binders+" : "+dec.type));
   eq(tag+":audit-binders:"+i,norm(a.binders),norm(dec.binders));
   eq(tag+":audit-conclusion:"+i,norm(a.type),norm(dec.type));
   eq(tag+":axiom-query:"+i,axiomQueries[i],dec.qualified);
   yes(tag+":complete-call:"+i,a.proof.includes("exact "+dec.qualified+" "+dec.args.join(" ")));
  }
  const bodyAssertions=allAssertions.filter(a=>a.proof==="rfl");
  eq(tag+":full-body-count",bodyAssertions.length,tag==="NATIVE32"?0:4);
  const bodyNames=tag==="NATIVE32"?[]:["CurrentFifth","SourceFifth","GrowingPorts","GrowingHistory"];
  for(let i=0;i<bodyNames.length;i++){
   const name=bodyNames[i],dec=sourceDecls.find(x=>x.name===name),a=bodyAssertions[i];
   eq(tag+":body-binders:"+name,norm(a.binders),norm(dec.binders));
   const op=dec.type==="Prop"?"↔":"=";
   eq(tag+":full-body:"+name,norm(a.type),norm(name+" "+dec.args.join(" ")+" "+op+"\n"+dec.body));
   yes(tag+":body-owner-open:"+name,a.opens.includes(dec.namespace));
  }
  for(let i=0;i<result.stages.length;i++){
   const st=result.stages[i];same(tag+":stage-source:"+i,st.source,id(src));same(tag+":stage-audit:"+i,st.audit,id(audit));
   same(tag+":object-after:"+i,st.object_after,result.object);if(i>0)same(tag+":object-before:"+i,st.object_before,result.object);
   eq(tag+":providers-unchanged:"+i,st.providers_unchanged,true);eq(tag+":inputs-unchanged:"+i,st.inputs_unchanged,true);eq(tag+":axioms-allowed:"+i,st.only_permitted_axioms,true);
  }
 }
 const r32=j("C_TO_B_NATIVE32_RESULT");
 for(const[i,k]of [[0,"C_TO_B_NATIVE32_STRICT_STDOUT"],[1,"C_TO_B_NATIVE32_REPLAY_STDOUT"],[2,"C_TO_B_NATIVE32_AUDIT_STDOUT"]])same("Native32-stdout:"+i,r32.stages[i].stdout,id(k));
 const gr=d("C_TO_B_NATIVE32_SOURCE","GrowingReturnHistory");
 yes("Native32-conditional-return",gr.body.includes("(p=1 → FourteenReturn t L)"));yes("Native32-p1-z1",gr.body.includes("(p=1 → z=1)"));
 const ret=d("C_TO_B_NATIVE32_SOURCE","FourteenReturn");
 for(const span of ["(t-13)","K+4=L","8≤K","t-13<t","K<L","[2,14,11,17]"])yes("Native32-return:"+span,ret.body.includes(span));
 const reply=j("C_TO_B_REPLY_SNAPSHOT"),anchor=j("C_TO_B_OWNER_ANCHOR_SNAPSHOT");
 eq("reply-ID",reply.id,8250859570);eq("reply-snapshot-time",reply.updated_at,"2026-12-31T10:03:46Z");
 for(const span of ["731de592fc990716f11d7bb1355ee6b44922bf23","beea32a8d25bd2d2884aa66a932fe66e661aaba6","b1dbb778e58feef11f3f54f2a1c9bcd680cfb291","specific upstream","[14,7,8,15,18]","twelve-step history","cannot be transferred","No generic fifth9 exclusion"])yes("scope:"+span,reply.body.includes(span));
 eq("anchor-ID",anchor.id,8220450387);eq("anchor-snapshot-time",anchor.updated_at,"2026-12-31T11:12:30Z");
 for(const span of ["Native49 B accepted, R rejected","94c9384fac6eb17c1254f86ee386b67258b667e0","M191 now repairs","No R object accepted"])yes("owner:"+span,anchor.body.includes(span));
 const peer=j("C_TO_B_F0BA_LATER_PEER"),pr=j("C_TO_B_F0BA_LATER_PEER_RECEIPT");
 same("f0ba-later-peer-source",peer.source,id("Q78B_SOURCE_INITIAL_PUBLISHED"));eq("f0ba-peer-status",peer.status,"PASS_SOURCE_API_ONLY_UNCOMPILED");same("f0ba-peer-receipt",pr.decision,id("C_TO_B_F0BA_LATER_PEER"));
 eq("M193-locator-gap",map.M193_fifth11_or14.exact_full_source_API_receipt_locator,null);
 eq("no-new-Lean-theorem",map.conclusion.new_Lean_theorems,0);eq("branch-open",map.conclusion.branch_still_open,true);

 const Rres=j("C_TO_B_R_RESULT"),Rindex=j("C_TO_B_NATIVE49_FILE_INDEX");
 same("R-original-source",Rres.source,id("C_TO_B_R_SOURCE"));same("R-original-audit",Rres.audit,id("C_TO_B_R_AUDIT"));
 same("R-index-source",Rindex["targets/TenEighteenNineThreeSelectedHistory/source.lean.txt"],id("C_TO_B_R_SOURCE"));
 same("R-index-audit",Rindex["targets/TenEighteenNineThreeSelectedHistory/audit.lean.txt"],id("C_TO_B_R_AUDIT"));
 same("R-index-result",Rindex["targets/TenEighteenNineThreeSelectedHistory/RESULT.json"],id("C_TO_B_R_RESULT"));
 eq("R-not-accepted",Rres.accepted,false);eq("R-measured-status",Rres.status,"FAILED");
 eq("R-only-compile-entered",Rres.stages.map(x=>x.kind),["compile"]);
 eq("R-original-exit1",Rres.stages.map(x=>x.returncode),[1]);yes("R-no-object",!Rres.object);
 const RA=A(s("C_TO_B_R_AUDIT"),P),Rpublic=RA.filter(a=>a.proof.startsWith("exact ")),Rdefs=RA.filter(a=>a.proof==="rfl"),Rds=ds("C_TO_B_R_SOURCE");
 eq("R-full-public-count",Rpublic.length,2);eq("R-full-public-args",Rpublic.reduce((n,a)=>n+a.args.length,0),16);eq("R-full-definition-bodies",Rdefs.length,7);
 for(let i=0;i<Rres.endpoints.length;i++){
  const e=Rres.endpoints[i],dec=Rds.find(x=>x.qualified===e.name),a=Rpublic[i];
  eq("R-original-header:"+i,norm(e.raw_type),norm(dec.binders+" : "+dec.type));
  eq("R-audit-binders:"+i,norm(a.binders),norm(dec.binders));
  eq("R-audit-conclusion:"+i,norm(a.type),norm(dec.type));eq("R-ordered-args:"+i,e.arguments,dec.args);
 }
 const rd=Rds.filter(x=>x.kind==="def"&&!x.private);
 for(let i=0;i<rd.length;i++){
  const dec=rd[i],a=Rdefs[i],op=dec.type==="Prop"?"↔":"=";
  eq("R-body-binders:"+dec.name,norm(a.binders),norm(dec.binders));
  eq("R-complete-definition:"+dec.name,norm(a.type),norm(dec.name+" "+dec.args.join(" ")+" "+op+"\n"+dec.body));
 }
 for(const [name,span]of [["SelectedHistory","[10,18,9,3,1+9*u]"],["SelectedHistory","[5,9,4,11,10+4*u]"],["BHistory","[2,14,11,15,4+2*u]"]])
  yes("R-scope-distinct:"+span,d("C_TO_B_R_SOURCE",name).body.includes(span));
 eq("root-q77-target-remains-missing",map.root_proposed_q77_phase_target.status,"PRECISE_MISSING_SUPPLIED_HISTORY_JOIN");
 eq("root-q77-no-new-exclusion",map.root_proposed_q77_phase_target.no_new_inverse_or_exclusion,true);

 return {schema:"p196.390.same-C-reuse-checks.v1",classification:"PURE_JS_SOURCE_DATA_CHECKS_ONLY",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
};