function reviewCOne(I) {
  const H=new Function(I.hash_utility.body)(),decl=new Function("return "+I.declaration_utility.body)();
  const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
  const pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob??p.blob});
  function need(id,pass,detail=null){checks.push({id,pass:!!pass,detail:pass?null:detail});}
  function exact(id,x){need("identity:"+id,eq(H.pin(x.body),pin(x.pin)));}
  for(const [k,x]of Object.entries(I.selected))exact("selected:"+k,x);
  for(const [k,x]of Object.entries(I.original))exact("original:"+k,x);
  exact("repair",I.repair);exact("hash-utility",I.hash_utility);exact("declaration-utility",I.declaration_utility);
  for(const k of ["map","report","plan","qualification_report"])exact("reused-czero:"+k,I.reused_closed_czero_peer[k]);
  const S=I.selected.source.body,O=I.original.source.body,F=I.selected.full.body,A=I.selected.imported.body;
  const P=JSON.parse(I.selected.plan.body),PO=JSON.parse(I.original.plan.body),B=JSON.parse(I.reused_closed_czero_peer.plan.body);
  const R=JSON.parse(I.repair.body),prior=JSON.parse(I.reused_closed_czero_peer.report.body);
  const module="P196.Direct196Overflow.BFourteenThirteenSixEighteenExclusion",space="Direct196Overflow.BFourteenThirteenSixEighteenExclusion";
  const name="actual_fourteen_thirteen_six_eighteen_impossible",endpoint=space+"."+name;
  need("repair-one-constructor",R.forward.length===1&&R.inverse.length===1&&R.forward[0].from==="  refine ⟨e,K,carry q (K-3),canE,width,farbit3,?_⟩"&&R.forward[0].to==="  refine ⟨e,K,carry q (K-3),canE,width,by omega,?_⟩");
  need("repair-forward",O.split(R.forward[0].from).length===2&&O.replace(R.forward[0].from,R.forward[0].to)===S);
  need("repair-inverse",S.split(R.inverse[0].from).length===2&&S.replace(R.inverse[0].from,R.inverse[0].to)===O);
  need("repair-exact-pins",eq(R.original,I.original.source.pin)&&eq(R.selected,I.selected.source.pin)&&eq(R.original_plan,I.original.plan.pin)&&eq(R.selected_plan,I.selected.plan.pin));
  const oldPlan=JSON.parse(JSON.stringify(PO));oldPlan.targets[0].source=I.selected.source.pin;
  need("plan-only-source-rebinding",eq(oldPlan,P));
  need("repair-no-native-or-contract-claim",R.native_failure===false&&R.native_entries===0&&R.public_statement_changed===false&&R.audits_changed===false);
  const declarations=[...S.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)/gm)].map(x=>({private:!!x[1],name:x[2]}));
  const localNames=["previous_fourteen_thirteen_six_eighteen","previous_seven_six_thirteen_eight","previous_sixteen_nine_three_five_plus","previous_eight_four_eleven_twelve_plus"];
  need("exact-new-declarations",eq(declarations,[...localNames.map(name=>({private:true,name})),{private:false,name}]));
  need("no-placeholder-or-unsupported-tactic",!/\b(?:sorry|admit|native_decide|by_contra)\b|^axiom\s/m.test(S));
  need("no-reserved-prefix-binder",!/\b(?:have|let|intro)\s+prefix\b/.test(S));
  need("single-target-namespace",S.includes("namespace "+space+"\n")&&S.trimEnd().endsWith("end "+space));
  const imports=[...S.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  need("exact-source-imports",eq(imports,["Lean","P196.Direct196Overflow.BFiveNineTenFifteenFourSixth","P196.Actual196TwoFourteenPZeroAOneTenNineOneExclusion"]));
  const publicDecl=decl(S,name),publicHeader=publicDecl.split(" := by")[0];
  const expectedHeader="theorem "+name+" (t n : Nat) (d : Nat → Nat) (room : 4≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[14,13,6,18]) : False";
  need("complete-public-type",norm(publicHeader)===expectedHeader);
  need("public-type-unchanged",decl(O,name).split(" := by")[0]===publicHeader);
  const auditType=F.match(/^example([\s\S]*?) :=/m);
  need("full-audit-literal-type",!!auditType&&norm("theorem "+name+" "+auditType[1])===norm(publicHeader));
  need("full-audit-exact-application",F.includes(endpoint+" t n d room can head"));
  need("full-audit-one-example",(F.match(/^example\b/gm)||[]).length===1);
  for(const [key,text]of [["full",F],["imported",A]]){
    need(key+"-audit-import",eq([...text.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),[module]));
    need(key+"-audit-print",eq([...text.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]),[endpoint]));
  }
  need("source-stage-zero-queries",(S.match(/^#print axioms\b/gm)||[]).length===0);
  need("full-audit-namespace-availability",F.includes("open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge")&&F.includes("open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization"));
  const supplierMap=new Map(I.suppliers.map(x=>[x.module,x]));
  for(const s of I.suppliers){exact("supplier:"+s.module,s);need("supplier-selected-source:"+s.module,eq(pin(P.providers[s.module].source),s.pin));need("supplier-import-header:"+s.module,eq([...s.body.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),P.providers[s.module].imports));}
  for(const a of I.apis){exact("api:"+a.module+":"+a.name,a);need("complete-defining-api:"+a.name,decl(supplierMap.get(a.module).body,a.name)===a.body);}
  const api=n=>I.apis.find(x=>x.name===n).body;
  need("actual-bound-supplier-is-le-one",api("carry_bounded").includes("∀ i, i ≤ L → carry q i ≤ 1"));
  need("selected-bit-conversion-explicit",decl(S,localNames[1]).includes("canE,width,by omega,?_"));
  need("accepted-four-two-five-contract",norm(api("actual_four_two_five_nongrowing_step").split(" := by")[0]).includes("k = 0 ∧ ∃ e K, SameNongrowingFourStep t L d e K [4,2,5,16+2*k] [2,1,2,18]"));
  need("accepted-cap-width-six",norm(api("one_zero_eleven_eight_growing_history_impossible").split(" := by")[0]).includes("(hL : 6 ≤ L) (history : OneZeroElevenEightGrowingHistory t L d) : False"));
  need("nongrowing-wrapper-full-same-map",api("SameNongrowingFourStep").includes("Canonical (orbit 196 (t-1)) e K ∧ K = L")&&api("SameNongrowingFourStep").includes("∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i"));
  const aliasSpecs=[
    ["reuseCOneParent","P196.Direct196Overflow.BFiveNineTenFifteenFourSixth","Direct196Overflow.BFiveNineTenFifteenFourSixth",["previous_context","ng_step"]],
    ["reuseCOneTen","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn",["ng_cell","growing_emission"]],
    ["reuseCOneSixteen","P196.Actual196TwoFourteenPZeroAOneSixteenNine","Actual196TwoFourteenPZeroAOne",["growing_second_below_head_impossible"]]
  ];
  for(const [macro,m,n,names]of aliasSpecs){
    need("private-alias-owner:"+macro,S.includes('macro "'+macro+'[" n:ident "]" : term => do\n  let supplier := \x60'+m+'\n  let space := \x60'+n)&&S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
    need("private-alias-targets:"+macro,eq([...new Set([...S.matchAll(new RegExp(macro+"\\[([A-Za-z0-9_]+)\\]","g"))].map(x=>x[1]))].sort(),names.toSorted()));
    for(const n of names)need("private-declaration:"+macro+":"+n,decl(supplierMap.get(m).body,n).startsWith("private theorem "+n));
  }
  const ngStarts=[...S.matchAll(/reuseCOneParent\[ng_step\]([^\n]+)\n\s*((?:\(by [^)]+\)\s*){4})/g)];
  const expectedStarts=[
    "q n 0 0 0 14 ad (by omega) zero rfl zero out0",
    "q n 1 0 0 13 ad (by omega) zero low1 far1 out1",
    "q n 2 0 1 6 ad (by omega) zero low2 far2 out2",
    "q n 0 0 0 16 ad (by omega) zero rfl zero out0",
    "q n 2 0 1 3 ad (by omega) zero low2 far2 out2",
    "q n 3 1 1 (5+9*a) ad (by omega) zero low3 far3 out3",
    "q n 0 0 0 8 ad (by omega) zero rfl zero out0",
    "q n 1 0 0 4 ad (by omega) zero low1 far1 out1",
    "q n 2 0 0 11 ad (by omega) zero low2 far2 out2",
    "q n 3 0 1 (12+4*a) ad (by omega) zero low3 far3 out3"
  ];
  need("ten-nonneutral-calls",ngStarts.length===10);
  for(let i=0;i<expectedStarts.length;i++)need("ng-step-ordered-binding:"+i,!!ngStarts[i]&&norm(ngStarts[i][1])===expectedStarts[i]);
  need("two-neutral-boundary-calls",eq([...S.matchAll(/reuseCOneTen\[ng_cell\]([^\n]+)/g)].map(x=>norm(x[1])),["q n 3 1 0 18 ad (by omega) zero low3 far3 out3","q n 1 0 0 9 ad (by omega) zero low1 far1 out1"]));
  need("three-growing-emissions",eq([...S.matchAll(/reuseCOneTen\[growing_emission\] q K (\d) ad \(by decide\) \(by omega\) one/g)].map(x=>Number(x[1])),[1,2,3]));
  need("three-reflected-transitions",eq([...S.matchAll(/folded_carry_transition q K (\d) \(by omega\) ad\.2\.2\.2\.1/g)].map(x=>Number(x[1])),[1,2,3]));
  for(const i of [1,2,3])need("reflected-index:"+i,S.includes("change carry q (K-"+i+")=(q "+i+"+carry q (K-"+(i+1)+"))/10 at reverse"+i));
  const bodies=localNames.map(n=>decl(S,n));
  const expectedHeads=[
    ["[14,13,6,18]","[7,6,13,8]"],["[7,6,13,8]","[16,9,3,5+9*a]"],
    ["[16,9,3,5+9*a]","[8,4,11,12+4*a]"],["[8,4,11,12+4*a]","[4,2,5,16+2*a]"]
  ];
  for(let i=0;i<4;i++){
    const h=bodies[i].split(" := by")[0];
    need("join-input-output:"+i,h.includes("4="+expectedHeads[i][0])&&h.includes("4="+expectedHeads[i][1]));
    need("join-same-previous-clock:"+i,h.includes("Canonical (orbit 196 (t-1))"));
    need("join-final-same-witness:"+i,bodies[i].includes(i===1?"⟨e,K,carry q (K-3),canE,width,by omega,?_⟩":"⟨e,canE,?_⟩"));
  }
  need("width-shape",bodies[0].includes("(room : 7≤n)")&&bodies[1].includes("(room : 7≤n)")&&bodies[1].includes("K+1=n ∧ a<2")&&bodies[2].includes("(room : 6≤n) (abit : a<2)")&&bodies[3].includes("(room : 6≤n) (abit : a<2)"));
  need("three-local-q-width-normalizations",(S.match(/change nextWidth q K=n at next/g)||[]).length===3&&(S.match(/have width : K=n := by simpa \[nextWidth,zero\] using next/g)||[]).length===3);
  need("head-mode-uses",(S.match(/forward_head_gt_ten_nongrowing q K ad/g)||[]).length===2&&bodies[3].includes("short_forward_nongrowing 8 [4,11,12+4*a]")&&bodies[3].includes("8 4 [11,12+4*a] s (by decide) (by decide) (by decide) h"));
  need("six-named-actual-witnesses",["e1,can1,head1","e2,K,a,can2,width,abit,head2","e3,can3,head3","e4,can4,head4","_azero,e5,J,can5,same5","e6,H,can6,same6"].every(s=>publicDecl.includes(s)));
  const applicationClauses=[
    "previous_fourteen_thirteen_six_eighteen t n d large can head",
    "previous_seven_six_thirteen_eight (t-1) n e1 large can1 head1",
    "previous_sixteen_nine_three_five_plus (t-1-1) K a e2 roomK abit can2 head2",
    "previous_eight_four_eleven_twelve_plus (t-1-1-1) K a e3 roomK abit can3 head3",
    "actual_four_two_five_nongrowing_step (t-1-1-1-1) K a e4 (by omega) abit can4 head4",
    "actual_two_one_two_eighteen_nongrowing_step (t-1-1-1-1-1) J e5 (by omega) can5 head5",
    "one_zero_eleven_eight_growing_history_impossible (t-1-1-1-1-1-1) H e6 (by omega)",
    "actual_one_zero_eleven_eight_growing_history (t-1-1-1-1-1-1) H e6 (by omega) can6 head6"
  ];
  for(let i=0;i<applicationClauses.length;i++)need("actual-clock-and-witness-application:"+i,norm(publicDecl).includes(applicationClauses[i]));
  need("derived-width-six",publicDecl.includes("have roomK : 6≤K := by omega"));
  for(const [i,qs]of [[0,"q0,q3"],[1,"q1,q3"],[2,"q2,q3"]])need("reflection-width:"+(i+4),publicDecl.includes("ad.2.2.2.1 "+i+" (by omega)")&&publicDecl.includes("rw [show n-1-"+i+"=3 by omega,"+qs+"] at reflected"));
  need("exact-small-width-split",publicDecl.includes("show n=4 ∨ n=5 ∨ n=6 by omega"));
  need("literal-153-provider-set",Object.keys(P.providers).length===153&&Object.keys(B.providers).length===153&&eq(Object.keys(P.providers).sort(),Object.keys(B.providers).sort()));
  for(const [m,r]of Object.entries(B.providers))need("literal-prior-qualified-row:"+m,eq(P.providers[m],r));
  need("prior-whole-peer-closed",prior.status==="PASS_SOURCE_API_NO_FINDING_SOURCE_ONLY_UNCOMPILED"&&prior.passed===705&&prior.failed===0&&prior.source_findings===0&&eq(prior.selected.plan,I.reused_closed_czero_peer.plan.pin));
  need("qualification-reused-not-rerun",I.reused_closed_czero_peer.original_pair_join_count===1398&&I.reused_closed_czero_peer.census_rerun===false);
  const target=P.targets[0];
  need("target-count-and-state",P.targets.length===1&&target.module===module&&target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null&&Object.keys(P.pending_providers).length===0);
  need("target-pins",eq(target.source,I.selected.source.pin)&&eq(target.audit,I.selected.full.pin)&&eq(target.imported_audit,I.selected.imported.pin));
  need("target-full-query-metadata",target.full_theorem_count===1&&target.predicate_bodies===0&&eq(target.theorem_endpoints,[endpoint])&&eq(target.definition_endpoints,[]));
  need("no-pending-czero-or-growing-target",!Object.hasOwn(P.providers,"P196.Direct196Overflow.BFourteenThirteenSixNineZeroExclusion")&&!Object.hasOwn(P.graph,"P196.Direct196Overflow.BFiveNineTenFifteenNineGrowingReturn"));
  const all={...P.providers,[module]:target},G=P.graph,std=new Set(["Lean","Std"]),nodes=Object.keys(G);
  need("graph-node-set",P.node_count===154&&nodes.length===154&&eq(nodes.toSorted(),Object.keys(all).sort()));
  let edges=0;
  for(const m of nodes){need("graph-source-imports:"+m,eq(G[m],all[m].imports));need("graph-resolved:"+m,G[m].every(d=>std.has(d)||Object.hasOwn(all,d)));edges+=G[m].filter(d=>!std.has(d)).length;}
  need("project-edge-count",edges===233&&P.project_import_edges===233);
  need("inherited-project-graph-literal",Object.keys(P.providers).every(m=>eq(G[m],B.graph[m])));
  const order=P.topological_order,pos=new Map(order.map((m,i)=>[m,i]));
  need("topological-node-set",order.length===154&&pos.size===154&&nodes.every(m=>pos.has(m)));
  need("topological-dependency-order",nodes.every(m=>G[m].every(d=>std.has(d)||pos.get(d)<pos.get(m))));
  const reached=new Set();function walk(m){if(reached.has(m))return;reached.add(m);for(const d of G[m])if(!std.has(d))walk(d);}walk(module);
  need("minimal-closure",reached.size===153&&eq(P.minimal_target_closures[module],order.filter(m=>reached.has(m))));
  need("no-new-execution-or-acquisition",P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0&&Object.values(I.scope).every(x=>x===0));
  return {schema:"p196-cone-c1-independent-source-api-checks-v1",selected:{source:I.selected.source.pin,full:I.selected.full.pin,imported:I.selected.imported.pin,plan:I.selected.plan.pin},passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,counts:{private_new_theorems:4,public_theorems:1,complete_supplier_bodies:I.suppliers.length,complete_defining_apis:I.apis.length,nonneutral_ng_calls:10,neutral_or_eighteen_cells:2,growing_emissions:3,providers:153,pending:0,nodes:154,project_edges:233,minimal_nodes:153,query_counts:[0,0,1,1]},limits:{source_only:true,native_actions:0,provider_replays:0,raw_objects_acquired:0,finite_profile_enumerations:0}};
}