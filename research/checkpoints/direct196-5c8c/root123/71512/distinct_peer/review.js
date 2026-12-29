"use strict";
function review151159(X,I,H) {
  const checks=[];
  const ck=(id,ok,evidence)=>checks.push({id,passed:!!ok,...(evidence===undefined?{}:{evidence})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const blob=p=>p.git_blob||p.blob;
  const tuple=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:blob(p)});
  const pinok=(s,p)=>eq(tuple(H.pin(s)),tuple(p));
  const pinshape=p=>p&&Number.isInteger(p.bytes)&&p.bytes>0&&/^[0-9a-f]{64}$/.test(p.sha256)&&/^[0-9a-f]{40}$/.test(blob(p));
  const parse=k=>JSON.parse(X[k]);
  const imports=s=>Array.from(s.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm),m=>m[1]);
  const decomment=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  const M=parse("packet"),P=parse("plan"),B=parse("baseline"),C=parse("public_contracts.json");
  const S=X.source,A=X.audit,T=P.target.module,D=C.definition_endpoints[0],E=C.theorem_endpoints[0];
  ck("input.count",I.files.length===24&&Object.keys(X).length===24);
  for(const r of I.files)ck("input.pin."+r.key,typeof X[r.key]==="string"&&pinok(X[r.key],r),tuple(r));
  ck("packet.module",M.module===T&&T==="P196.Direct196Overflow.BSevenFifteenTwelvePrehistory");
  ck("packet.source_only",M.status==="SOURCE_ONLY_UNCOMPILED"&&P.status==="SOURCE_ONLY_UNCOMPILED");
  ck("packet.payload_count",M.files.length===10);
  for(const r of M.files){
    const k=r.name==="BSevenFifteenTwelvePrehistory.lean"?"source":r.name==="BSevenFifteenTwelvePrehistory.full1.audit.lean"?"audit":r.name==="dependency_plan.json"?"plan":r.name;
    ck("packet.payload."+r.name,pinok(X[k],r));
  }
  ck("packet.selected_source",pinok(S,M.source)&&pinok(S,P.target.source)&&pinok(S,C.source));
  ck("packet.selected_audit",pinok(A,M.audit)&&pinok(A,P.target.audit)&&pinok(A,C.audit));
  ck("packet.selected_plan",pinok(X.plan,M.plan));
  ck("packet.author_not_reviewer",M.author==="/root");
  ck("packet.author_checks_historical",eq(M.author_checks,{passed:25,failed:0,independent:false}));
  for(const k of ["native_actions","accepted_proof_copies","accepted_rebuilds","accepted_replays","object_acquisitions"])
    ck("packet.zero."+k,M[k]===0);
  const authorInputs=parse("author_inputs.json");
  ck("author_inputs.source_literal",authorInputs.source===S);
  ck("author_inputs.audit_literal",authorInputs.audit===A);
  ck("author_inputs.plan_literal",eq(authorInputs.plan,P));
  ck("author_inputs.baseline_literal",eq(authorInputs.baseline,B));
  ck("author_inputs.five_literal",authorInputs.five===X["donor:P196.Actual196TwoFourteenPZeroAOneFiveFiveThree"]);

  ck("contract.module",C.module===T);
  for(const k of ["imports","theorem_endpoints","definition_endpoints","full_theorem_count","definition_count"])
    ck("contract.plan."+k,eq(C[k],P.target[k]));
  ck("contract.counts",C.full_theorem_count===1&&C.definition_count===1&&C.theorem_endpoints.length===1&&C.definition_endpoints.length===1);
  ck("contract.public_name",E.name==="Direct196Overflow.BSevenFifteenTwelvePrehistory.actual_fifteen_eleven_five_nine_history");
  ck("contract.predicate_name",D.name==="Direct196Overflow.BSevenFifteenTwelvePrehistory.FifteenElevenFiveNineHistory");
  const header=S.slice(S.indexOf("theorem "+E.local_name),S.indexOf(":= by",S.indexOf("theorem "+E.local_name))).trim();
  ck("contract.full_public_header",header===E.header);
  ck("contract.public_callers",eq(E.callers,["t","n","d","can","head"]));
  ck("contract.predicate_callers",eq(D.callers,["t","n","d"]));
  ck("contract.only_canonical_and_fixed_head_guards",E.header==="theorem actual_fifteen_eleven_five_nine_history\n    (t n : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 4=[15,11,5,9]) :\n    FifteenElevenFiveNineHistory t n d");
  ck("contract.complete_predicate_source",S.includes(D.full_declaration)&&D.full_declaration===D.header+" :=\n  "+D.body);
  ck("audit.complete_public_type",A.includes("example"+E.audit_type+" :=\n  _root_."+E.name+" t n d can head"));
  ck("audit.complete_predicate_body",A.includes("example (t n : Nat) (d : Nat → Nat) :\n    _root_."+D.name+" t n d =\n    ("+D.body+") := rfl"));
  ck("audit.two_examples",(A.match(/^example\b/gm)||[]).length===2);
  const names=[E.name,D.name];
  ck("audit.two_exact_axiom_endpoints",eq(Array.from(A.matchAll(/^#print axioms _root_\.([A-Za-z0-9_.]+)$/gm),m=>m[1]),names));
  ck("source.two_exact_axiom_endpoints",eq(Array.from(S.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm),m=>m[1]),[E.local_name,D.local_name]));
  ck("audit.only_target_import",eq(imports(A),[T]));
  ck("source.exact_imports",eq(imports(S),P.target.imports));
  const plain=decomment(S);
  ck("source.one_public_theorem",eq(Array.from(plain.matchAll(/^theorem (\w+)/gm),m=>m[1]),[E.local_name]));
  ck("source.one_predicate",eq(Array.from(plain.matchAll(/^def (\w+)/gm),m=>m[1]),[D.local_name]));
  ck("source.one_new_private_room_lemma",eq(Array.from(plain.matchAll(/^private theorem (\w+)/gm),m=>m[1]),["actual_fifteen_eleven_five_nine_room"]));
  ck("source.no_holes_or_unchecked_execution",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(plain));
  ck("source.options",S.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 1000000"));
  ck("source.absolute_public_helper_opens",S.includes("open _root_.Actual196FourteenSourceNineReturnSlice")&&S.includes("open _root_.Actual196FourteenSourceEighteenZeroReturn (actual_nongrowing_four_relation)"));
  ck("source.exact_ten_alias",S.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn\n  let space := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn"));
  ck("source.exact_five_alias",S.includes("let supplier := "+String.fromCharCode(96)+"P196.Actual196TwoFourteenPZeroAOneFiveFiveThree\n  let space := "+String.fromCharCode(96)+"Actual196TwoFourteenPZeroAOne"));
  ck("source.private_name_constructor",(S.match(/Lean\.mkPrivateNameCore supplier \(space \+\+ n\.getId\)/g)||[]).length===2);
  ck("source.ten_alias_call_set",eq([...new Set(Array.from(S.matchAll(/accepted71512Ten\[(\w+)\]/g),m=>m[1]))].sort(),["actual_room_five_of_three","ng_cell","ng_old_inverse","nongrowing_next_cut"].sort()));
  ck("source.five_alias_call_set",eq([...new Set(Array.from(S.matchAll(/accepted71512Five\[(\w+)\]/g),m=>m[1]))],["nine_lower_zero_choices"]));

  const bodies=[
    ["one_same_predecessor","obtain ⟨r,R,canR,width,next,maps,zero,no⟩ :=\n    actual_nongrowing_four_relation t n 15 11 5 9 d (by omega) can head mode"],
    ["mode_high_head","exact forward_head_gt_ten_nongrowing q R ad (by omega)"],
    ["source_width_retained","have roomR : 8≤R := by omega"],
    ["same_column_map","have image := (image_four q R n d (by omega) maps).trans head"],
    ["cell0","accepted71512Ten[ng_cell] q R 0 0 0 15 ad"],
    ["cell1","accepted71512Ten[ng_cell] q R 1 0 1 11 ad"],
    ["cell2","accepted71512Ten[ng_cell] q R 2 1 1 5 ad"],
    ["cell3","accepted71512Ten[ng_cell] q R 3 1 0 9 ad"],
    ["reverse_not_dropped","have reverse : SevenColumn.carry (q 3) (carry q (R-4))=0 := high4Raw.symm"],
    ["accepted_neutral_inverse","accepted71512Five[nine_lower_zero_choices]\n    (q 3) (carry q (R-4)) (by omega) (by omega) reverse emission"],
    ["physical_bit","let b := carry q 4"],
    ["both_neutral_arms","rcases choices with four | nine"],
    ["bit_zero_quotient","change (q 3+carry q 3)/10=0\n        rw [four,low3]"],
    ["bit_one_quotient","change (q 3+carry q 3)/10=1\n        rw [nine,low3]"],
    ["eight_shared_cut","simpa only [show R-4=4 by omega] using far4"],
    ["nine_center_carry","change (q 4+carry q 4)/10=0 at terminal"],
    ["nine_center_parity","have even := ad.2.2.2.2 4 (by omega) (by omega)"],
    ["derived_prior_clock","actual_width_five_three (t-1) R r (by omega) canR"],
    ["complete_constructor","exact ⟨can,head,room,by omega,r,R,b,canR,ad,width,roomR,priorClock,bbit,\n    corner,larger,middle,next,maps,zero,source,no,\n    low1,far1,low2,far2,low3,far3,low4,far4,back,out,cut1,cut2,cut3,cut4⟩"]
  ];
  for(const [id,fragment]of bodies)ck("source.proof."+id,S.includes(fragment));
  ck("source.single_actual_predecessor_call",(S.match(/actual_nongrowing_four_relation t n/g)||[]).length===1);
  for(const [i,lo,hi]of [[0,"0","1"],[1,"1","1"],[2,"1","0"],[3,"b","0"]])
    ck("source.physical_cut."+String(i+1),S.includes("accepted71512Ten[nongrowing_next_cut] q R "+i+" "+lo+" "+hi+" zero low"+(i+1)+" far"+(i+1)));

  const API=parse("api_contracts");
  ck("api.reference_only",API.reference_only===true&&API.accepted_proof_copies_for_execution===0&&API.blocks.length===11);
  for(const a of API.blocks){
    const s=X["donor:"+a.module];
    ck("api.exact_body."+a.name,s.includes(a.body)&&a.source===blob(P.providers[a.module].source));
    ck("api.exact_header."+a.name,a.body.split(/:=\s*by/)[0].trim()===a.header);
  }
  const ten=X["donor:P196.Direct196Overflow.BTenEighteenZeroNineReturn"];
  ck("api.NgCell_expanded",ten.includes("private def NgCell (x lo hi y a b : Nat) : Prop :=\n  x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧\n  a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧\n  y + 10 * (a + hi) = 2 * x + lo + b"));
  ck("api.nonneutral_inverse_guards",API.blocks.find(x=>x.name==="ng_old_inverse").header.includes("(positive : 1≤y) (bound : y≤17) (notNine : y≠9) (lobit : lo<2)"));
  ck("api.neutral_inverse_keeps_two_arms",API.blocks.find(x=>x.name==="nine_lower_zero_choices").header.includes("z = 0 ∧ (a = 4 ∨ a = 9)"));
  ck("api.actual_predecessor_five_room",API.blocks.find(x=>x.name==="actual_nongrowing_four_relation").header.includes("(hL : 5 ≤ L)"));
  ck("api.actual_predecessor_same_time_width",API.blocks.find(x=>x.name==="actual_nongrowing_four_relation").header.includes("∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧"));
  ck("api.clock_no_extra_entry",API.blocks.find(x=>x.name==="actual_width_five_three").header.endsWith("(hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L) : 3 ≤ t"));
  const F=X["donor:P196.Foundations.LychrelDigitSums"];
  ck("api.Admissible_full",F.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
  ck("api.recursive_carry",F.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
  ck("api.canonical_admissible",F.includes("theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L)"));
  ck("api.actualState_full",X["donor:P196.Agent107FoldedTransducer.Agent107TransducerDefs"].includes("def actualState (L : Nat) (q : Nat → Nat) (i : Nat) : State :=\n  ⟨carry q L, carry q i, carry q (L - i),\n    if carry q L = 0 then -1 else Int.ofNat (extended q L (L - i)),\n    decide (0 < i)⟩"));

  const providers=Object.keys(P.providers),nodes=Object.keys(P.graph),std=new Set(["Lean","Std"]);
  ck("graph.original_table_identity",P.original_accepted_provider_table===I.files.find(x=>x.key==="baseline").git_blob);
  ck("graph.counts",providers.length===138&&P.accepted_provider_count===138&&P.pending_provider_count===0&&P.node_count===139&&nodes.length===139);
  ck("graph.standard_roots",eq(P.standard_runtime_roots,["Lean","Std"]));
  ck("graph.same_provider_set",eq(providers.slice().sort(),Object.keys(B.providers).sort()));
  for(const m of providers){
    const r=P.providers[m];
    ck("provider.literal_row."+m,eq(r,B.providers[m]));
    ck("provider.source_pin."+m,pinshape(r.source));
    ck("provider.object_pin."+m,pinshape(r.object));
    ck("graph.provider_imports."+m,eq(P.graph[m],r.imports.filter(x=>!std.has(x))));
  }
  ck("graph.target_imports",eq(P.graph[T],P.target.imports.filter(x=>!std.has(x))));
  const order=P.topological_order,pos=new Map(order.map((m,i)=>[m,i]));
  ck("graph.unique_order",order.length===139&&pos.size===139);
  ck("graph.order_set",eq(order.slice().sort(),nodes.slice().sort()));
  let edges=0;
  for(const [m,deps]of Object.entries(P.graph))for(const d of deps){edges++;ck("graph.topological_edge."+m+"<-"+d,pos.has(d)&&pos.get(d)<pos.get(m));}
  ck("graph.edge_count",edges===210);
  const seen=new Set();
  function visit(m){if(seen.has(m))return;seen.add(m);for(const d of P.graph[m]||[])visit(d);}
  visit(T);
  const unused=providers.filter(m=>!seen.has(m));
  ck("graph.reachable_scope_disclosed",seen.size===138&&eq(unused,["P196.Actual196BandP1EscapeRestriction"]),{reachable_providers:seen.size-1,retained_unused:unused});
  for(const r of I.files.filter(r=>r.module)){
    ck("graph.read_source_pin."+r.module,pinok(X[r.key],P.providers[r.module].source));
    ck("graph.read_actual_imports."+r.module,eq(imports(X[r.key]),P.providers[r.module].imports));
    ck("graph.used_api_source_reachable."+r.module,seen.has(r.module));
  }
  for(const k of ["native_actions","accepted_rebuilds","accepted_replays","object_acquisitions","original_transition_queries"])
    ck("plan.zero."+k,P[k]===0);

  const TI=parse("ten_acceptance"),TF=TI.accepted.find(x=>x.module==="P196.Direct196Overflow.BTenEighteenZeroNineReturn"),TP=P.providers[TF.module];
  ck("authority.ten_individual_snapshot",TI.status==="ONE_ACCEPTED_TARGET_SNAPSHOT"&&TI.batch_completion_status_not_asserted===true);
  ck("authority.ten_source",eq(tuple(TF.record.source),tuple(TP.source)));
  ck("authority.ten_object",eq(tuple(TF.record.object),tuple(TP.object)));
  ck("authority.ten_four_original_gates",eq(TF.actions.map(x=>x.name),["strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit"])&&TF.actions.every(x=>x.exit_code===0&&x.status==="passed"));
  const FM="P196.Actual196TwoFourteenPZeroAOneFiveFiveThree",FP=P.providers[FM],FR=parse("five_retained_result");
  ck("authority.five_reuse_qualification",FP.status==="EXACT_ORIGINAL_CP162_REUSED_ACCEPTED_PARENT"&&FP.evidence.qualification.includes("No new standalone gate claim"));
  ck("authority.five_original_source_tuple",eq(tuple(FP.source),tuple(FP.original_row.source))&&eq(tuple(FP.source),tuple(FP.evidence.terminal_original_input_pairs.source)));
  ck("authority.five_original_object_tuple",eq(tuple(FP.object),tuple(FP.original_row.object))&&eq(tuple(FP.object),tuple(FP.evidence.terminal_original_input_pairs.object)));
  ck("authority.terminal_record_not_five_standalone",FR.target.module!==FM&&FR.status==="PASSED");
  ck("authority.terminal_three_gates_preserved",eq(FR.stages.map(x=>x.name),["strict-build","official-replay","imported-audit"])&&FR.stages.every(x=>x.exit_code===0&&x.status==="passed"));
  ck("authority.no_acceptance_upgrades",eq(FP.evidence,B.providers[FM].evidence)&&eq(TP.authority,B.providers[TF.module].authority));

  function cells(lo,hi,y) {
    const out=[];
    for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)
      if(a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b)
        out.push({x,a,b});
    return out;
  }
  const cs=[[0,0,15],[0,1,11],[1,1,5],[1,0,9]].map(([lo,hi,y])=>({lo,hi,y,solutions:cells(lo,hi,y)}));
  const expected=[[{x:7,a:0,b:1}],[{x:15,a:1,b:1}],[{x:12,a:1,b:0}],[{x:4,a:0,b:0},{x:9,a:1,b:0}]];
  cs.forEach((c,i)=>ck("scalar.cell."+i,eq(c.solutions,expected[i]),c));
  for(const c of cs.slice(0,3))ck("scalar.nonneutral_guard."+c.y,c.y>=1&&c.y<=17&&c.y!==9&&c.lo<2);
  let paths=[{source:[],low:[0],high:[0]}];
  for(const y of [15,11,5,9]){
    const next=[];
    for(const p of paths)for(const c of cells(p.low.at(-1),p.high.at(-1),y))
      next.push({source:p.source.concat(c.x),low:p.low.concat(c.a),high:p.high.concat(c.b)});
    paths=next;
  }
  const wanted=[
    {source:[7,15,12,4],low:[0,0,1,1,0],high:[0,1,1,0,0]},
    {source:[7,15,12,9],low:[0,0,1,1,1],high:[0,1,1,0,0]}
  ];
  ck("scalar.complete_four_cell_paths",eq(paths,wanted),paths);
  ck("scalar.width5_reflection",5-1-3===1&&9!==11);
  ck("scalar.width6_reflection",6-1-3===2&&9!==5);
  ck("scalar.width7_center",7-1-3===3&&9%2===1);
  ck("scalar.width8_shared_cut",eq(paths.filter(p=>p.low[4]===p.high[4]).map(p=>p.source),[[7,15,12,4]]));
  const centers=paths.map(p=>({b:p.low[4],values:Array.from({length:19},(_,x)=>x).filter(x=>x%2===0&&Math.floor((x+p.low[4])/10)===p.high[4])}));
  ck("scalar.width9_centers",eq(centers,[{b:0,values:[0,2,4,6,8]},{b:1,values:[0,2,4,6,8]}]),centers);
  const fixtures=[];
  for(const R of [8,9])for(const b of [0,1]){
    if(R===8&&b===1)continue;
    for(const center of R===8?[null]:[0,2,4,6,8]){
      const pre=[7,15,12,4+5*b],q=pre.concat(center===null?[]:[center],pre.slice().reverse()),carry=[0],digits=[];
      for(const x of q){const n=x+carry.at(-1);digits.push(n%10);carry.push(Math.floor(n/10));}
      const current=digits.map((x,i)=>x+digits[R-1-i]);
      const cuts=[1,2,3,4].map(i=>[carry[R],carry[i],carry[R-i],-1,true]);
      const id=R+"."+b+"."+(center===null?"none":center);
      ck("local_model.admissible."+id,q.length===R&&q[0]>0&&q.every((x,i)=>x<=18&&x===q[R-1-i])&&(center===null||center%2===0));
      ck("local_model.nongrowing."+id,carry[R]===0);
      ck("local_model.current_head."+id,eq(current.slice(0,4),[15,11,5,9]));
      ck("local_model.physical_cuts."+id,eq(cuts,[[0,0,1,-1,true],[0,1,1,-1,true],[0,1,0,-1,true],[0,b,0,-1,true]]));
      fixtures.push({R,b,center,q,carry,current,cuts});
    }
  }
  return {
    schema:"p196.151159.independent-review-checks.v1",
    reviewer:"/root/lean_environment/retained169_scope_check",
    status:checks.every(c=>c.passed)?"PASS_STATIC_SOURCE_API_REVIEW_NATIVE_PENDING":"REVIEW_FINDINGS",
    passed:checks.filter(c=>c.passed).length,failed:checks.filter(c=>!c.passed).length,checks,
    graph:{declared_accepted_providers:138,pending_providers:0,nodes:139,project_edges:edges,reachable_providers:seen.size-1,reachable_project_edges:[...seen].reduce((n,m)=>n+(P.graph[m]||[]).length,0),retained_unused_providers:unused},
    scalar_evidence:{domain:"Each fixed cell exhausts x=0..18 and both outgoing carry bits. This is independent finite arithmetic, not an actual-orbit enumeration or Lean acceptance.",cells:cs,complete_paths:paths,width9_centers:centers,local_models:fixtures},
    native_actions:0,accepted_proof_replays:0,accepted_provider_rebuilds:0,raw_object_reads:0,ref_mutations:0,
    qualification:"Source/API and data checks only. Original 138 provider records and their qualifications are preserved literally; the inherited table has one unused accepted row. Current target remains uncompiled. Author checks were not rerun."
  };
}
