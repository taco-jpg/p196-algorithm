function reviewActualD1Q14Source437(I,U){
 const checks=[],C=(name,ok,evidence)=>checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});
 const identity=w=>U.rawIdentity(U.utf8Encode(w.body,33554432));
 const same=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 for(const [k,w]of Object.entries(I.whole))C("whole-"+k,same(identity(w),w.record));
 const A=JSON.parse(I.author_input.body),cfg=A.config,m=A.operand_map;
 C("whole-author-assembled",same(identity(I.author_input),I.author_input.record)&&I.author_input.record.computed_git_blob==="6990ba718241cc8ed038c9999fd89e20962686e0");
 for(const [sha,w]of Object.entries(A.pool))C("pool-"+sha,same(identity(w),w.record)&&w.record.computed_git_blob===sha);
 C("complete263",Object.keys(A.pool).length===263&&A.whole_body_count===263);
 const get=k=>A.pool[A.roles[k]],json=k=>JSON.parse(get(k).body);
 for(const [k,sha]of Object.entries(A.roles))C("role-"+k,!!A.pool[sha]&&A.pool[sha].record.computed_git_blob===sha);
 const src=get("source"),aud=get("audit"),old=get("actual_parent_source");
 C("selected-source",src.record.computed_git_blob==="c216cd5220139f81555ca1e59625bb75628fad20");
 C("selected-audit",aud.record.computed_git_blob==="96fdec6b5c763a322c03d7e7df298851f2308cc2");
 const D=Function("return ("+I.tools.declaration.body+")")(),span=Function("return ("+I.tools.span.body+")")(),X=Function("return ("+I.tools.lexical.body+")")()();
 const canon=s=>X.strip(s).replace(/\s+/g,""),eq=(a,b)=>canon(a)===canon(b);
 const proj=(s,path)=>{for(const n of path.split(".").filter(Boolean)){const a=X.split(X.strip(s),"∧");if(a.length<2)throw Error("bad projection "+path);s=n==="1"?a[0]:a.slice(1).join(" ∧ ");}return s;};
 const apply=s=>X.split(X.strip(s),"→").slice(1).join(" → "),applyN=(s,n)=>{for(let k=0;k<n;k++)s=apply(s);return s;};
 const actual=s=>{const marker="v 11=9 → q 14=9 →";const n=s.indexOf(marker);if(n<0||s.indexOf(marker,n+1)>=0)throw Error("actual prefix marker");return{prefix:s.slice(0,n+marker.length),payload:s.slice(n+marker.length).trim()};};
 const subst=s=>X.subst(s).replace(/\(10\s*\+\s*(\d+)\)/g,(_,n)=>String(10+Number(n))).replace(/\b10\s*\+\s*(\d+)\b/g,(_,n)=>String(10+Number(n))).replace(/\(W\s*\+\s*3\)/g,"N").replace(/\(W\s*\+\s*4\)/g,"(N+1)");
 const d=D(src.body,cfg.endpoint),p=D(old.body,cfg.parent_endpoint),dd1=D(get("d1_strict_source").body,cfg.d1_endpoint),dq14=D(get("q14_source").body,cfg.q14_endpoint);
 const at=actual(d.result),pt=actual(p.result),payload=X.split(X.strip(at.payload),"∧");
 C("named-frame7",d.args.length===7&&JSON.stringify(d.args)===JSON.stringify(p.args));
 C("literal-actual-header",d.header===p.header);
 C("literal-original13-prefix",at.prefix===pt.prefix&&X.split(d.result,"→").length===9);
 C("whole-old-payload",payload.length===2&&eq(payload[0],pt.payload));
 C("map-full-original-prefix",m.original_actual_header===d.header&&m.original_actual_result_prefix.trim()===at.prefix.trim());
 C("map-whole-parent",eq(m.whole_actual_parent_payload,pt.payload));
 const originalArgs=["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11"];
 const priorArgs=[...originalArgs,"hVNine","hQExceptional"];
 const parentFQ=cfg.parent_module+"."+cfg.parent_endpoint;
 const parentOperands=X.call(d.proof,parentFQ,"refine");
 C("parent15-operands",JSON.stringify(parentOperands)===JSON.stringify(priorArgs));
 C("whole-parent-kept",d.proof.includes("refine ⟨hWholeActual, ?_⟩"));
 const oldPrefix=p.proof.slice(0,p.proof.indexOf("  have hWholeActual :="));
 const newPrefix=d.proof.slice(0,d.proof.indexOf("  have hWholeActual :="));
 C("literal-copied-frame",oldPrefix===newPrefix&&m.copied_frame.trim()===newPrefix.trim());
 C("seven-copied-helpers",cfg.copied_helpers.length===7);
 for(const name of cfg.copied_helpers)C("literal-helper-"+name,span(src.body,name)===span(old.body,name));
 const helper=D(src.body,"scalar_actual_guard_nineteen");
 C("new-one-Nat-helper",helper.args.length===2&&helper.header==="(W : Nat) (hRoom : 18<W)"&&eq(helper.result,"19<W+4 ∧ W+4-1-19=W+4-20"));
 C("helper-map-body",span(src.body,"scalar_actual_guard_nineteen")===m.new_helper.body&&m.new_helper.nat_values===1);
 C("declarations-only-new-helper",[...src.body.matchAll(/^private theorem /gm)].length===8);
 const imports=[...src.body.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 C("exact-three-imports",JSON.stringify(imports)===JSON.stringify([cfg.parent_module,cfg.d1_module,cfg.q14_module]));
 const actualConditions=["s 14=1","s 15=0","d 17=17","r 17=8"];
 const cond=X.split(X.strip(payload[1]),"→");C("four-returned-conditions",cond.length===5);
 actualConditions.forEach((x,n)=>C("returned-condition-"+n,eq(cond[n],x)));
 const bundle=X.split(X.strip(cond[4]),"∧");C("five-result-bundle",bundle.length===5);
 const expectedGuard="_root_.Direct196Nongrowth.DoubleLowGuard (s 19) (carry s 19+backCarry s (N+1) 20) (carry v 19+backCarry v (N+1) 20)";
 C("same-guard19",eq(bundle[0],expectedGuard));
 C("Q18-not17",eq(bundle[2],"q 18≠17"));
 const d1Actual=X.split(X.strip(apply(bundle[3])),"∧");
 const strict=subst(applyN(proj(dd1.result,"2"),4)),base=subst(applyN(proj(dd1.result,"1.2"),4));
 C("D1-returned-selection",eq(X.split(X.strip(bundle[3]),"→")[0],"d 18=1"));
 C("D1-strict-room-profile",d1Actual.length===2&&eq(d1Actual[0],strict));
 C("D1-whole-baseline",eq(d1Actual[1],base));
 const q14Actual=apply(bundle[4]),q14Raw=applyN(proj(dq14.result,"2"),4);
 C("Q14-returned-selection",eq(X.split(X.strip(bundle[4]),"→")[0],"q 18=14"));
 C("whole-Q14-profile",eq(q14Actual,subst(q14Raw)));
 const q17Actual=apply(bundle[1]),q17Raw=applyN(proj(dq14.result,"1.2"),4);
 C("Q17-returned-selection",eq(X.split(X.strip(bundle[1]),"→")[0],"q 18=17"));
 C("whole-inherited-Q17-profile",eq(q17Actual,subst(q17Raw)));
 C("Q17-sixth-negated-guard",eq(proj(q17Actual,"2.2.2.2.2"),"¬ "+expectedGuard));
 C("Q17-no-independent-call",!d.proof.includes(cfg.q17_module+"."+cfg.q17_endpoint));
 C("Q17-projection-and-contradiction",d.proof.includes("hQFourteen.1.2 hDT hRT hGuardT")&&d.proof.includes("exact (hQSeventeen hQX).2.2.2.2.2 hGuardY"));
 const oldBranch=applyN(proj(pt.payload,"2"),2),room18=proj(apply(proj(oldBranch,"1.1.2")),"1");
 C("parent18-room-exact",eq(room18,"18<W"));
 C("18-room-not-new-premise",d.proof.includes("have hRoom18 : 18<W := (hParentBranch.1.1.2 hDT).1")&&!d.header.includes("18<W"));
 const guard=D(get("actual_guard_source").body,"actual_seven_step_guards_public");
 C("all-column-exporter-domain",eq(guard.result,"∀ i, i<W+4 → _root_.Direct196Nongrowth.DoubleLowGuard (v i) (carry v i+carry v (W+4-1-i)) (carry (nextColumns v (W+4)) i+carry (nextColumns v (W+4)) (W+4-1-i))"));
 C("exporter-exact-actual-operands",d.proof.includes("t W f s ht hf hSameActual hSNG hVNG hNextVNG hPal"));
 C("guard19-room-and-mirror",d.proof.includes("scalar_actual_guard_nineteen W hRoom18")&&d.proof.includes("hGuards 19 hGuardRoom19")&&d.proof.includes("rw [hMirror19] at hGuardY"));
 C("guard19-SAME-width",d.proof.includes("change _root_.Direct196Nongrowth.DoubleLowGuard (s 19)\n    (carry s 19+backCarry s (N+1) 20)\n    (carry v 19+backCarry v (N+1) 20) at hGuardY"));
 const expectedRaw=["ff","a","e","d","W","10","hAdm","hA","hE","(by decide)","hOriginalRoom","hFG","hAG","hEG","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","hF9","hA9","hE9","hFLow10","hALow10","hELow10","hF10","hD10","hD11Small","hF11","u","r","q","s","hD","hU","hR","hQ","hDNG","hUNG","hRNG","hQG","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","(fun _ _ => rfl)","hQ10","⟨hDLow11,hULow11,hRLow11,hQLow11⟩","⟨hUBack11,hRBack11⟩","hResidue11","v","hS","hV","hSNG","(fun _ _ => rfl)","hS10","⟨hSLow11,hSLow10,hVLow10⟩","hPreviousGuard","hNextResidue","hVNine","hFollowingGuard","hGuardH","hQExceptional","hGuardI","hSHOne","hSKZero"];
 C("shared-raw-original63",dd1.args.length===63&&dq14.args.length===63&&JSON.stringify(dd1.args)===JSON.stringify(dq14.args));
 for(const [tag,fq,end]of [["D1",cfg.d1_module+"."+cfg.d1_endpoint,"have hQFourteen :="],["Q14",cfg.q14_module+"."+cfg.q14_endpoint,"intro hDT hRT"]]){
  const operands=X.call(d.proof,fq,end);C(tag+"-call63",operands.length===63);
  expectedRaw.forEach((x,n)=>C(tag+"-operand-"+(n+1),eq(operands[n],x)));
 }
 C("map-exact63-operands",m.raw_operands.length===63&&m.raw_operands.every((x,n)=>x.position===n+1&&x.name===dd1.args[n]&&eq(x.term,expectedRaw[n])));
 const callerSuffix=d.proof.slice(d.proof.indexOf("  have hWholeActual :="));
 C("new-public-solver-zero",!/\b(omega|native_decide|aesop|simp_all)\b/.test(callerSuffix));
 C("no-admit",!/\b(sorry|admit|unsafe)\b/.test(src.body)&&!/^axiom /m.test(src.body));
 const sections=aud.body.split(/^example\b/m);C("seven-full-audits",sections.length===8);
 const expectedArities=[13,15,17,19,20,20,20],expectedIntros=[
 ["hPal","hF7","hF8","hF9","hF10","hF11"],
 ["hPal","hF7","hF8","hF9","hF10","hF11","hVNine","hQExceptional"],
 ["hPal","hF7","hF8","hF9","hF10","hF11","hVNine","hQExceptional","hSHOne","hSKZero"],
 ["hPal","hF7","hF8","hF9","hF10","hF11","hVNine","hQExceptional","hSHOne","hSKZero","hDT","hRT"],
 ["hPal","hF7","hF8","hF9","hF10","hF11","hVNine","hQExceptional","hSHOne","hSKZero","hDT","hRT","hDX"],
 ["hPal","hF7","hF8","hF9","hF10","hF11","hVNine","hQExceptional","hSHOne","hSKZero","hDT","hRT","hQX"],
 ["hPal","hF7","hF8","hF9","hF10","hF11","hVNine","hQExceptional","hSHOne","hSKZero","hDT","hRT","hQX"]];
 const expectedEnds=[null,null,"exact hActual.2 hSHOne hSKZero","exact hActual.2 hSHOne hSKZero hDT hRT","exact (hActual.2 hSHOne hSKZero hDT hRT).2.2.2.1 hDX","exact (hActual.2 hSHOne hSKZero hDT hRT).2.2.2.2 hQX","exact (hActual.2 hSHOne hSKZero hDT hRT).2.1 hQX"];
 const afq=cfg.module+"."+cfg.endpoint,auditSummary=[];
 for(let n=0;n<7;n++){
  const block=sections[n+1].replace(/\n\/--[^\n]*-\/\s*$/,""),ad=D("theorem audit"+n+block,"audit"+n),ap=actual(ad.result);
  const intros=[...ad.proof.matchAll(/^\s*intro ([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  C("audit-original-header-"+n,ad.header===d.header);
  C("audit-original-prefix-"+n,eq(ap.prefix,at.prefix));
  C("audit-full-application-"+n,ad.args.length+intros.length===expectedArities[n]&&JSON.stringify(intros)===JSON.stringify(expectedIntros[n]));
  if(n<2)C("audit-whole-result-"+n,eq(ap.payload,at.payload));
  else {
   const aa=X.split(X.strip(ap.payload),"→");
   actualConditions.forEach((x,k)=>C("audit-returned-condition-"+n+"-"+k,eq(aa[k],x)));
   if(n<4)C("audit-whole-bundle-"+n,eq(aa.at(-1),cond[4]));
   else {
    const b=n===4?bundle[3]:n===5?bundle[4]:bundle[1],bb=X.split(X.strip(b),"→");
    C("audit-last-inlet-"+n,eq(aa[4],bb[0]));
    C("audit-full-profile-"+n,eq(aa.at(-1),bb[1]));
   }
  }
  const split=ad.proof.split(afq);C("audit-one-selected-call-"+n,split.length===2);
  const callText=n<2?split[1].trim():split[1].slice(0,split[1].indexOf("\n  exact")).trim();
  C("audit-call-operands-"+n,JSON.stringify(X.atoms(callText))===JSON.stringify(n===0?originalArgs:priorArgs));
  if(n>=2)C("audit-projection-"+n,ad.proof.trim().endsWith(expectedEnds[n]));
  auditSummary.push({application_arity:ad.args.length+intros.length,frame_arguments:ad.args.length,introduced:intros});
 }
 C("audit-full-axiom-query",(aud.body.match(/^#print axioms /gm)||[]).length===1&&aud.body.includes("#print axioms "+afq));
 C("axioms-unobserved",A.observed_axioms===null&&A.native_result===null&&A.object===null);
 for(const role of["creation","donor_inverse"]){
  const inv=json(role),pool=inv.pooled_bodies;let stages=0,positions=0;
  for(const [sha,w]of Object.entries(pool))C(role+"-body-"+sha,same(identity(w),w.record)&&w.record.computed_git_blob===sha);
  for(const pair of inv.pairs){
   let last=pair.before;for(const st of pair.stages){stages++;positions++;
    const b=pool[st.before.computed_git_blob].body,a=pool[st.after.computed_git_blob].body;
    C(role+"-continuity-"+pair.name,same(last,st.before));
    C(role+"-forward-"+pair.name,b.slice(st.offset,st.offset+st.removed.length)===st.removed&&b.slice(0,st.offset)+st.inserted+b.slice(st.offset+st.removed.length)===a);
    C(role+"-reverse-"+pair.name,a.slice(st.offset,st.offset+st.inserted.length)===st.inserted&&a.slice(0,st.offset)+st.removed+a.slice(st.offset+st.inserted.length)===b);
    last=st.after;
   }C(role+"-pair-end-"+pair.name,same(last,pair.after));
  }
  C(role+"-2-2-2",inv.pairs.length===2&&stages===2&&positions===2&&Object.keys(pool).length===(role==="creation"?3:4));
 }
 const ar=JSON.parse(I.whole.author_review.body),idx=JSON.parse(I.whole.author_index.body),r=JSON.parse(I.whole.author_first_result.body),fr=JSON.parse(I.whole.author_focused_result.body),cor=JSON.parse(I.whole.author_correction.body);
 C("author574-preserved",r.check_count===574&&r.failed.length===1&&fr.check_count===1&&fr.failed.length===0&&idx.source_comparison.effective_checks===574);
 C("author-no-whole-rerun",idx.source_comparison.whole_rerun===false&&cor.whole_comparison_replayed===false&&cor.source_changes===0&&cor.audit_changes===0);
 C("author-selected-exact",same(idx.selected.source,src.record)&&same(idx.selected.audit,aud.record)&&same(ar.selected.source,src.record));
 for(const [tag,sourceRole,auditRole,indexRole,reviewRole]of [
 ["actual-parent","actual_parent_source","actual_parent_audit","actual_parent_peer_index","actual_parent_peer_review"],
 ["D1-strict","d1_strict_source","d1_strict_audit","d1_strict_peer_index","d1_strict_peer_review"],
 ["Q14-late","q14_source","q14_audit","q14_peer_index","q14_peer_review"]]){
  const pi=json(indexRole),pr=json(reviewRole);
  C("closed-peer-"+tag,JSON.stringify(pi).includes(get(sourceRole).record.computed_git_blob)&&JSON.stringify(pr).includes(get(auditRole).record.computed_git_blob)&&pi.status.startsWith("PASS")&&pr.status.startsWith("PASS"));
 }
 C("late-Q14-whole-join",A.late_q14_closure.source_unchanged===true&&same(A.late_q14_closure.index,get("q14_peer_index").record)&&same(A.late_q14_closure.review,get("q14_peer_review").record));
 C("pending-at-freeze-retained",src.body.includes("Q14 independent review is pending\nat creation."));
 C("manual-topics15",I.manual_topics.length===15);
 C("source-only-operations",I.operations.native===0&&I.operations.ancestor_replay===0&&I.operations.author_replay===0&&I.operations.finite_search===0);
 const failed=checks.filter(c=>!c.pass);
 return{schema:"p196-r179-zero-gap437-actual13-d1-q14-independent-checks-v1",status:failed.length?"FAIL_PRESERVE_COMPLETE":"PASS_INDEPENDENT_SOURCE_NATIVE_PENDING",reviewer:437,source_author:433,selected:{source:src.record,audit:aud.record},check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,manual_topics:15,audits:auditSummary,source_comparison_invocations:1,operations:I.operations,native_result:null,object:null,observed_axioms:null};
}