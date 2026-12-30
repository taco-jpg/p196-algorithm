function review(I,pin) {
  const checks=[];function need(ok,id,detail=null){checks.push({id,pass:!!ok,...(detail===null?{}:{detail})});}
  function norm(s){return s.replace(/\s+/g,"").trim();}
  function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function imports(s){return [...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);}
  function printed(s){return [...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);}
  function body(s,n){const p=s.indexOf("def "+n+" ");if(p<0)throw Error("Missing def "+n);const a=s.indexOf(":=",p)+2;const m=s.slice(a).match(/\n(?:theorem |private theorem |#print |end )/);return s.slice(a,a+m.index).trim();}
  function header(s,n){const p=s.indexOf("theorem "+n);if(p<0)throw Error("Missing theorem "+n);return s.slice(p+("theorem "+n).length,s.indexOf(":= by",p)).trim();}
  const known={
    source:"92f57dcf37a84ccaeaeb1a434223934bf9965a4c",audit:"592ed56071fe6d920ffacb1497eb572f66729d67",plan:"1bd5ba33cd4ed5a98fbdf079cd04764580a0f3b9",
    parent_source:"e0eccef084856321464d12b2bae4d8a6726e7e01",parent_audit:"463e56da226513f2ca2490521cf897bd1b23723e",parent_plan:"c193c2f90c4c270b50e166ec57badb2e7114ac5d",
    obstruction_source:"c6ae97ec8de66f46360916437d055bbb7bdede9c",obstruction_audit:"ac87145f057fbcea3b1093961386ff572cbdaaaa"};
  for(const [k,g] of Object.entries(known))need(pin(I[k]).blob===g,"whole-input:"+k);
  const S=I.source,A=I.audit,P=JSON.parse(I.plan),B=JSON.parse(I.parent_plan);
  const M="P196.Direct196Overflow.BSixEightSevenSelectedGrowing",N="Direct196Overflow.BSixEightSevenSelectedGrowing";
  const T="actual_six_eight_seven_selected_growing_history",D="SixEightSevenSelectedGrowingHistory";
  const PS="P196.Direct196Overflow.BSixEightSevenGrowingRefinement",OS="P196.Direct196Overflow.BFifteenTwoFiveObstruction";
  need(P.target.module===M,"exact-target-module");need(P.target.status==="SOURCE_ONLY_TWO_PENDING_SUPPLIERS","target-source-only");
  need(P.accepted_provider_count===128&&P.pending_provider_count===2&&P.node_count===131,"128-accepted-two-pending-131-nodes");
  need(eq(imports(S),[PS,OS]),"exact-two-project-imports");
  need(eq(imports(A),[M]),"audit-imports-target-only");
  need(S.includes("namespace "+N+"\n")&&S.includes("end "+N),"namespace-boundary");
  need(S.includes("open _root_.Direct196Overflow.BSixEightSevenGrowingRefinement\n  (actual_six_eight_seven_growing_history)")&&S.includes("open _root_.Direct196Overflow.BFifteenTwoFiveObstruction\n  (actual_fifteen_two_five_impossible)"),"absolute-supplier-open-bindings");
  need(S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"),"source-options");
  need(!/\b(sorry|admit|native_decide|unsafe)\b/.test(S)&&!/^axiom /m.test(S),"no-hole-or-custom-axiom");
  need((S.match(/^theorem /gm)||[]).length===1&&(S.match(/^def /gm)||[]).length===1&&(S.match(/^private theorem /gm)||[]).length===0,"one-public-theorem-one-predicate-no-utility-copy");
  const old=body(I.parent_source,"SixEightSevenGrowingHistory"),now=body(S,D);
  const before="∃ a b, a<2 ∧ b<2 ∧",after="∃ a b, a<2 ∧ b<2 ∧ (a=1 ∨ b=1) ∧";
  need(old.split(before).length===2&&now.split(after).length===2,"one-insertion-site");
  need(old.replace(before,after)===now,"whole-predicate-literal-forward");
  need(now.replace(after,before)===old,"whole-predicate-literal-inverse");
  need(P.target.definition_endpoints.length===1&&P.target.definition_endpoints[0].name===N+"."+D,"plan-predicate-endpoint");
  need(P.target.definition_endpoints[0].raw_body.trim()===now,"plan-complete-body");
  need(P.target.definition_endpoints[0].signature==="Nat → Nat → (Nat → Nat) → Prop","predicate-signature");
  const auditStart=A.indexOf("(fun (t n : Nat) (d : Nat → Nat) =>");
  const auditEnd=A.indexOf(") := rfl",auditStart);
  const expanded=A.slice(auditStart+"(fun (t n : Nat) (d : Nat → Nat) =>".length,auditEnd);
  need(auditStart>=0&&auditEnd>auditStart&&norm(expanded)===norm(now),"entire-expanded-audit-rfl-body");
  need((A.match(/^example/gm)||[]).length===3&&(A.match(/:= rfl/g)||[]).length===1,"full-theorem-plus-signature-plus-body-assertions");
  need(A.includes("example : Nat → Nat → (Nat → Nat) → Prop := "+D),"complete-definition-signature-audit");
  const type=header(S,T);
  need(P.target.theorem_endpoints.length===1&&P.target.theorem_endpoints[0].name===N+"."+T,"plan-theorem-endpoint");
  need(type===P.target.theorem_endpoints[0].raw_type.trim(),"complete-public-type-plan-literal");
  need(norm(type)==="(tn:Nat)(d:Nat→Nat)(can:Canonical(orbit196t)dn)(head:wordPrefix(columnSumdn)3=[6,8,7]):"+D+"tnd","only-canonical-and-prefix-entry-premises");
  const ae=A.indexOf("\nexample\n");const colon=A.indexOf(":=",ae);
  need(norm(A.slice(ae+"\nexample".length,colon))===norm(type),"complete-theorem-audit-type");
  need(A.includes(T+" t n d can head"),"audit-exact-theorem-application");
  need(eq(printed(S),[D,T])&&eq(printed(A),[D,T]),"two-source-and-audit-axiom-endpoints");
  need(eq(P.target.axiom_endpoints,[N+"."+D,N+"."+T]),"plan-two-axiom-endpoints");
  need(P.target.full_theorem_assertions===1&&P.target.definition_signatures===1&&P.target.definition_body_assertions===1,"plan-full-counts");
  const returned=S.match(/  exact ⟨([\s\S]*?)⟩\n\n#print/)[1].replace(/\s+/g,"").split(",");
  const obtained=S.match(/  obtain ⟨([\s\S]*?)⟩ :=\n    actual_six_eight_seven_growing_history/)[1].replace(/\s+/g,"").split(",");
  need(eq(returned.filter(x=>x!=="selected"),obtained),"whole-old-tuple-retained-in-order");
  need(returned.filter(x=>x==="selected").length===1&&returned.indexOf("selected")===returned.indexOf("hb")+1,"selection-in-same-a-b-witness");
  need(S.split("actual_six_eight_seven_growing_history t n d can head").length===2,"parent-selected-once");
  need(S.includes("actual_fifteen_two_five_impossible (t-1) R r prev forbidden"),"obstruction-same-r-R-previous-time");
  need(S.includes("simpa only [a0,b0,Nat.mul_zero,Nat.add_zero] using prefix"),"zero-bits-specialize-original-prefix");
  need(S.includes("have a0 : a=0 := by omega")&&S.includes("have b0 : b=0 := by omega"),"binary-zero-complements-explicit");
  need(S.includes("by_cases aa : a=1")&&S.includes("by_cases bb : b=1")&&S.includes("exact Or.inl aa")&&S.includes("exact Or.inr bb"),"both-positive-bit-branches-preserved");
  const cases=[];for(let a=0;a<2;a++)for(let b=0;b<2;b++)cases.push({a,b,source:[15,2+9*a,5+9*b],survives:a===1||b===1});
  need(cases.filter(x=>!x.survives).length===1&&eq(cases.find(x=>!x.survives).source,[15,2,5]),"only-00-eliminated");
  need(eq(cases.filter(x=>x.survives).map(x=>x.source),[[15,2,14],[15,11,5],[15,11,14]]),"three-residual-prefixes-kept");
  const oh=header(I.obstruction_source,"actual_fifteen_two_five_impossible");
  need(norm(oh)==="(tn:Nat)(d:Nat→Nat)(can:Canonical(orbit196t)dn)(head:wordPrefix(columnSumdn)3=[15,2,5]):False","obstruction-complete-guard-free-API");
  const ph=header(I.parent_source,"actual_six_eight_seven_growing_history");
  need(norm(ph)==="(tn:Nat)(d:Nat→Nat)(can:Canonical(orbit196t)dn)(head:wordPrefix(columnSumdn)3=[6,8,7]):SixEightSevenGrowingHistorytnd","parent-complete-API");
  for(const [k,expected] of [["source",S],["audit",A]]){const q=pin(expected),r=P.target[k];need(q.bytes===r.bytes&&q.sha256===r.sha256&&q.blob===(r.git_blob||r.blob),"target-pin:"+k);}
  need(Object.keys(B.providers).length===128&&Object.keys(P.providers).length===130,"exact-inherited-and-selected-provider-counts");
  for(const [m,row] of Object.entries(B.providers))need(eq(row,P.providers[m]),"literal-inherited-row:"+m);
  for(const [m,src,aud] of [[PS,I.parent_source,I.parent_audit],[OS,I.obstruction_source,I.obstruction_audit]]){
    const r=P.providers[m];need(r.verification_status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null,"pending-not-upgraded:"+m);
    for(const [k,s] of [["source",src],["audit",aud]]){const q=pin(s);need(q.bytes===r[k].bytes&&q.sha256===r[k].sha256&&q.blob===(r[k].git_blob||r[k].blob),"pending-pin:"+m+":"+k);}
    need(eq(r.imports,imports(src)),"pending-imports:"+m);
  }
  const rows={...P.providers,[M]:P.target},nodes=Object.keys(rows),order=P.topological_order,where=new Map(order.map((m,i)=>[m,i]));
  need(nodes.length===131&&Object.keys(P.graph).length===131&&order.length===131&&where.size===131,"exact-distinct-graph-order-counts");
  let edges=0;for(const m of nodes){const deps=rows[m].imports.filter(x=>x.startsWith("P196."));need(eq(deps,P.graph[m]),"graph-row:"+m);for(const d of deps){edges++;need(where.has(d)&&where.get(d)<where.get(m),"topological-edge:"+d+"->"+m);}}
  const reachable=new Set();function visit(m){if(reachable.has(m))return;reachable.add(m);for(const d of P.graph[m]||[])visit(d);}visit(M);
  need(reachable.size===131&&nodes.every(m=>reachable.has(m)),"entire-131-node-closure-reachable");
  need(eq(P.standard_runtime_roots,["Lean","Std"]),"inherited-Lean-Std-roots");
  need(P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&P.p196==="UNRESOLVED","scope-and-zero-execution-qualification");
  const failures=checks.filter(x=>!x.pass);
  return {schema:"p196.687-selected.independent-static-checks.v1",status:failures.length?"FAIL":"PASS_SOURCE_API_NATIVE_PENDING",checks,check_count:checks.length,failures,failure_count:failures.length,graph:{accepted_providers:128,pending_providers:2,nodes:131,project_edges:edges},bit_cases:cases,proof_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0};
}
