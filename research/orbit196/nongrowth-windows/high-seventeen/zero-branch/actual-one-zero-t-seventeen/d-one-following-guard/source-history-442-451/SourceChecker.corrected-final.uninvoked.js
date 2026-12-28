function checkActualD1FollowingSource433(I,U){
 const checks=[],failures=[];
 function ob(id,ok,detail){const r={id,pass:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);if(!ok)failures.push(r);}
 const norm=s=>s.replace(/\s+/g," ").trim();
 const rid=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const w=role=>{const id=I.roles[role];if(!id||!I.pool[id])throw Error("missing role "+role);return I.pool[id];};
 const body=role=>w(role).body;
 for(const [sha,x] of Object.entries(I.pool)){const r=rid(x.body);ob("body."+sha,same(r,x.record)&&r.computed_git_blob===sha);}
 ob("pool.count",Object.keys(I.pool).length===I.whole_body_count);
 const parse=Function(body("declaration_parser")+";return declaration;")();
 const lex=Function(body("lexical")+";return q14ThreeLexical437;")()();
 const cfg=I.config,source=body("source"),audit=body("audit");
 const d=parse(source,cfg.endpoint),p=parse(body("actual_parent_source"),cfg.parent_endpoint),raw=parse(body("raw_source"),cfg.raw_endpoint);
 const strip=lex.strip,split=lex.split,atoms=lex.atoms;
 const fq=cfg.module+"."+cfg.endpoint,pfq=cfg.parent_module+"."+cfg.parent_endpoint,rfq=cfg.raw_module+"."+cfg.raw_endpoint;
 ob("source.selected",same(rid(source),I.selected.source));
 ob("audit.selected",same(rid(audit),I.selected.audit));
 ob("header.original.literal",d.header===p.header&&d.header===cfg.original_header);
 ob("header.named7",d.args.length===7&&d.args.join("|")==="t|W|f|ht|hf|hRoom|hPrefix");
 const expectedPrefix=cfg.parent_result_prefix;
 ob("parent.prefix.literal",p.result.startsWith(expectedPrefix));
 ob("current.prefix.literal",d.result.startsWith(expectedPrefix));
 const pp=p.result.slice(expectedPrefix.length).trim(),np=d.result.slice(expectedPrefix.length).trim();
 const halves=split(np,"∧");
 ob("whole.parent.first",halves.length===2&&strip(halves[0])===strip(pp));
 ob("whole.parent.map",strip(pp)===strip(cfg.parent_payload));
 ob("new.branch.literal",strip(halves[1])===strip(cfg.new_branch));
 const branches=split(halves[1],"→");
 const expectedBranch=["s 14=1","s 15=0","d 17=17","r 17=8","d 18=1"];
 ob("new.branch.count",branches.length===6);
 expectedBranch.forEach((x,k)=>ob("new.branch."+k,norm(strip(branches[k]))===norm(x)));
 const outerPayload=split(branches[5],"∧");
 ob("output.guard20.first",outerPayload.length===2&&norm(strip(outerPayload[0]))===norm(cfg.guard20));
 const payload=[outerPayload[0],...split(outerPayload[1],"∧")];
 const rawHalves=split(raw.result,"∧"),rawConditions=split(rawHalves[1],"→");
 ob("raw.original63",raw.args.length===63);
 ob("raw.conditions5",rawConditions.length===6);
 rawConditions.slice(0,5).forEach((x,k)=>ob("raw.condition."+k,strip(x)===strip(cfg.raw_conditions[k])));
 const rawProfile=rawConditions[5];
 ob("raw.profile.whole",strip(rawProfile)===strip(cfg.raw_profile));
 function instantiate(s){
  return s.replace(/\(i\+11\)/g,"21").replace(/\(i\+10\)/g,"20")
   .replace(/\(L\+4\)/g,"(N+1)").replace(/\(L\+3\)/g,"N")
   .replace(/\(L\+2\)/g,"(W+2)").replace(/\(L\+1\)/g,"(W+1)")
   .replace(/\bi\+10\b/g,"20").replace(/\bL\b/g,"W").replace(/\bf\b/g,"ff");
 }
 const rawGroups=split(rawProfile,"∧");
 ob("raw.profile.ten",rawGroups.length===10);
 rawGroups.forEach((x,k)=>ob("output.profile."+k,norm(strip(payload[k+1]))===norm(strip(instantiate(x)))));
 ob("output.profile.map",norm(cfg.actual_profile)===norm(instantiate(rawProfile)));
 ob("output.strict20",norm(strip(payload[1]))==="20<W");
 ob("output.du",norm(payload[2]).includes("d 20=15")&&norm(payload[2]).includes("u 20=11"));
 const rows=split(payload[3],"∨"),expectedRows=[[2,5,14],[2,6,15],[3,7,16],[3,8,17]];
 ob("output.rows4",rows.length===4);
 expectedRows.forEach(([r,q,s],k)=>ob("output.row."+k,norm(strip(rows[k]))===norm("r 20="+r+" ∧ q 20="+q+" ∧ s 20="+s)));
 ob("output.eight",norm(payload[4]).includes("e 20=8")&&norm(payload[4]).includes("carry e 21=0")&&norm(payload[4]).includes("backCarry e (W+2) 20=0"));
 ob("output.bothA",split(payload[5],"∨").length===2&&payload[5].includes("a 20=4")&&payload[5].includes("a 20=13"));
 ob("output.freeS15",payload[8].includes("v 20=10+backCarry s (N+1) 21"));
 ob("output.freeS16",payload[8].includes("v 20=12+backCarry s (N+1) 21"));
 ob("output.freeV17",!split(payload[8],"∨")[3].includes("backCarry v"));
 ob("output.sevenBalances",split(payload[10],"∧").length===7);
 ob("proof.whole-parent-call-once",d.proof.split(pfq).length===2);
 ob("proof.new-raw-call-once",d.proof.split(rfq).length===2);
 const parentCall=lex.call(d.proof,pfq,"\n  refine");
 const fixedActual=["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11","hVNine","hQExceptional"];
 ob("proof.parent15",JSON.stringify(parentCall)===JSON.stringify(fixedActual));
 const rawCall=lex.call(d.proof,rfq,"\n  intro hDT");
 ob("proof.raw63.count",rawCall.length===63&&cfg.raw_operands.length===63);
 raw.args.forEach((name,k)=>ob("proof.raw63."+k,cfg.raw_operands[k].position===k+1&&cfg.raw_operands[k].name===name&&norm(cfg.raw_operands[k].term)===norm(rawCall[k])));
 const frame=x=>x.proof.slice(0,x.proof.indexOf("  have hWholeActual :="));
 ob("proof.frame.literal-parent",frame(d)===frame(p));
 ob("proof.frame.map",frame(d).trimEnd()===cfg.copied_frame.trim());
 ob("proof.whole-first",d.proof.includes("refine ⟨hWholeActual, ?_⟩"));
 ob("proof.parent-projection",d.proof.includes("have hPriorContinuation := hWholeActual.1.1")&&d.proof.includes("have hParentBranch := hPriorContinuation.1.2 hSHOne hSKZero")&&d.proof.includes("have hRoom18 : 18<W := (hParentBranch.1.1.2 hDT).1"));
 const grand=parse(body("actual_second_source"),I.dependencies.actual_second_endpoint);
 const base=parse(body("actual_continuation_source"),I.dependencies.actual_continuation_endpoint);
 const p1=split(pp,"∧")[0];
 const gp=grand.result.slice(expectedPrefix.length).trim();
 ob("projection.parent-first-is94a3",strip(p1)===strip(gp));
 const p2=split(p1,"∧")[0],bp=base.result.slice(expectedPrefix.length).trim();
 ob("projection.parent-first-first-is-c216",strip(p2)===strip(bp));
 ob("projection.room-line-from94a3",grand.proof.includes("have hParentBranch := hWholeActual.1.2 hSHOne hSKZero")&&grand.proof.includes("have hRoom18 : 18<W := (hParentBranch.1.1.2 hDT).1"));
 const exported=parse(body("actual_guard_source"),"actual_seven_step_guards_public");
 ob("guard.exporter.full",exported.result.includes("∀ i")&&exported.result.includes("W+4")&&exported.result.includes("DoubleLowGuard"));
 ob("guard.exporter.same",d.proof.includes("t W f s ht hf hSameActual hSNG hVNG hNextVNG hPal"));
 ob("guard.17.internal",d.proof.includes("scalar_actual_guard_seventeen W hRoom18")&&d.proof.includes("hGuards 17 hGuardRoom17")&&d.proof.includes("rw [hMirror17] at hGuardT"));
 ob("guard.20.internal",d.proof.includes("scalar_actual_guard_twenty W hRoom18")&&d.proof.includes("hGuards 20 hGuardRoom20")&&d.proof.includes("rw [hMirror20] at hGuardZ"));
 ob("guard.20.exact-change",d.proof.includes("change "+cfg.guard20.replace(/\n      /g,"\n    ")+" at hGuardZ"));
 ob("proof.final",d.proof.trimEnd().endsWith("exact ⟨hGuardZ,hDFollowing.2 hDT hRT hGuardT hDX hGuardZ⟩"));
 ob("proof.guards-before-return",d.proof.indexOf("hGuards 20 hGuardRoom20")<d.proof.indexOf("hDFollowing.2 hDT"));
 ob("proof.no-public-solver",!/\b(?:omega|unfold)\b/.test(d.proof));
 const privateNames=[...source.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]);
 ob("helpers.count8",privateNames.length===8&&cfg.copied_helpers.length===8);
 cfg.copied_helpers.forEach((h,k)=>{
  const current=parse(source,h.name),donor=parse(k===7?body("actual_second_source"):body("actual_parent_source"),h.name);
  ob("helper."+h.name,current.type===donor.type&&current.proof.replace(/\n\n\/-- Original13 caller, whole previous result, and the actual D1 following profile\. -\/$/,"")===donor.proof);
  ob("helper.body."+h.name,source.includes(h.declaration));
 });
 ob("helper.guard20.bound",source.includes("20<W+4 ∧ W+4-1-20=W+4-21"));
 const code=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ob("source.no-admission",!/\b(?:sorry|admit)\b|^\s*(?:unsafe\s+)?axiom\b/m.test(code));
 ob("source.imports",source.startsWith("import "+cfg.parent_module+"\nimport "+cfg.raw_module+"\n"));
 ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].forEach(x=>ob("source.option."+x,source.includes("set_option "+x)));
 const starts=[...audit.matchAll(/^example /gm)].map(m=>m.index);
 ob("audit.examples8",starts.length===8&&cfg.audit_examples.length===8);
 const introductory="  intro hPal hF7 hF8 hF9 hF10 hF11";
 const inlets=["hVNine","hQExceptional","hSHOne","hSKZero","hDT","hRT","hDX"];
 starts.forEach((start,k)=>{
  let end=k+1<starts.length?starts[k+1]:audit.indexOf("#print",start);if(end<0)end=audit.length;
  let chunk=audit.slice(start,end).replace(/\n-- full\d+\s*$/,"").trim();
  const a=parse(chunk.replace(/^example /,"theorem audit_"+k+" ")+"\nend AuditEnd","audit_"+k);
  const arity=13+k,expectedResult=k<=2?d.result:expectedPrefix+"\n    "+cfg.new_branch;
  ob("audit.header."+arity,a.header===d.header);
  ob("audit.type."+arity,norm(a.result)===norm(expectedResult));
  ob("audit.proof."+arity,a.proof===cfg.audit_examples[k].proof.trim());
  ob("audit.explicit."+arity,a.proof.includes(fq)&&cfg.audit_examples[k].arity===arity);
  if(k<=2){
   const actual=atoms(a.proof.slice(a.proof.indexOf(fq)+fq.length));
   ob("audit.applied."+arity,actual.length===arity&&JSON.stringify(actual)===JSON.stringify(fixedActual.slice(0,13+k)));
  }else{
   const actual=lex.call(a.proof,fq,"\n  exact hActual");
   const tail=atoms(a.proof.slice(a.proof.indexOf("exact hActual.2")+"exact hActual.2".length));
   ob("audit.applied."+arity,JSON.stringify(actual)===JSON.stringify(fixedActual)&&JSON.stringify(tail)===JSON.stringify(inlets.slice(2,k)));
  }
 });
 ob("audit.print",audit.split("#print axioms "+fq).length===2);
 ob("audit.single-import",audit.startsWith("import "+cfg.module+"\n"));
 function inverse(role,expectedBodies){
  const inv=JSON.parse(body(role)),pool=Object.fromEntries(inv.pool.map(x=>[x.record.computed_git_blob,x]));
  ob(role+".counts",inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.counts.complete_bodies===expectedBodies);
  inv.pool.forEach(x=>ob(role+".body."+x.record.computed_git_blob,same(rid(x.body),x.record)));
  inv.pairs.forEach((p,k)=>{
   let current=pool[p.before].body;
   p.stages.forEach(st=>{ob(role+".before."+k,rid(current).computed_git_blob===st.before);for(const span of st.spans){ob(role+".remove."+k,current.slice(span.position,span.position+span.remove.length)===span.remove);current=current.slice(0,span.position)+span.insert+current.slice(span.position+span.remove.length);}ob(role+".after."+k,rid(current).computed_git_blob===st.after);});
   ob(role+".final."+k,current===pool[p.after].body&&current===(k===0?source:audit));
   for(const st of [...p.stages].reverse())for(const span of [...st.spans].reverse()){ob(role+".reverse-insert."+k,current.slice(span.position,span.position+span.insert.length)===span.insert);current=current.slice(0,span.position)+span.remove+current.slice(span.position+span.insert.length);}
   ob(role+".restored."+k,current===pool[p.before].body);
   ob(role+".absence."+k,role!=="creation"||(!p.before_exists&&current===""));
  });
 }
 inverse("creation",3);inverse("donor_inverse",4);
 const first=JSON.parse(body("first_complete")),map=JSON.parse(body("operand_map")),history=JSON.parse(body("history"));
 ob("first.source",first.selected.source.body===source&&same(first.selected.source.record,rid(source)));
 ob("first.audit",first.selected.audit.body===audit&&same(first.selected.audit.record,rid(audit)));
 ob("first.pre-comparison",first.source_comparison_invocations===0);
 ob("map.raw63",JSON.stringify(map.raw.ordered_operands)===JSON.stringify(cfg.raw_operands));
 ob("map.profile",map.raw.instantiated_profile===cfg.actual_profile);
 ob("map.audit-arities",JSON.stringify(map.full_audit_examples.map(x=>x.arity))===JSON.stringify([13,14,15,16,17,18,19,20]));
 ob("history.no-edit",history.status==="NO_SELECTED_CORRECTION_BEFORE_FIRST_COMPARISON");
 ob("history.preparation",history.preparation.every(x=>x.source_comparison_invocations===0&&x.external_operations===0));
 const rawReview=JSON.parse(body("raw_peer_review")),parentReview=JSON.parse(body("actual_parent_author_review"));
 ob("raw.peer292",rawReview.status==="PASS_INDEPENDENT_SOURCE292_MANUAL16_NATIVE_PENDING"&&rawReview.source_comparison.count===292&&rawReview.source_comparison.failures.length===0);
 ob("raw.peer-selected",same(rawReview.selected.source,rid(body("raw_source")))&&same(rawReview.selected.audit,rid(body("raw_audit"))));
 ob("parent.history-readonly",I.history.parent_author_first_record.computed_git_blob==="cc30b05006a1e63592262fd773435e69ead6a684"&&I.history.parent_author_focused_record.computed_git_blob==="8cc467d0ea2f298d23607e897b936e8eb2573bca");
 ob("ownership",I.ownership.task==="p196-r179-433-actual13-d1-following-guard20"&&I.ownership.fence===1&&I.ownership.scope_event===13754);
 ob("manual.topics14",I.manual_topics.length===14);
 ob("closed-raw-pending-parent",I.dependency_closure.raw_peer_status==="CLOSED_SOURCE292"&&I.dependency_closure.actual_parent_peer_at_creation==="PENDING");
 ob("operations.pre-freeze",I.source_comparison_invocations_at_freeze===0&&Object.values(I.operations).every(x=>x===0));
 return {schema:"p196-actual13-d1-following-source-checks-v1",status:failures.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_ONLY_NATIVE_PENDING",count:checks.length,passed:checks.length-failures.length,failures,checks,selected:I.selected,original_frame_arguments:13,full_audit_arities:[13,14,15,16,17,18,19,20],new_raw_calls:1,new_raw_arguments:63,copied_helpers:8,new_helpers:0,manual_topics:14,inverses:{creation:"2/2/2/3",donor:"2/2/2/4"},source_corrections:0,operations:{author_source_comparison:1,ancestor_gate_replay:0,native:0,finite_search:0,fixture:0,actual_reader:0,decoder:0,provider_original:0,ref_mutation:0},native_result:null,object:null,observed_axioms:null};
}