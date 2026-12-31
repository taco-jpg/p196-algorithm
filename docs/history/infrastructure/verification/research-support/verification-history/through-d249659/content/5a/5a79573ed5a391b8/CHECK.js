module.exports = function verify(I) {
  const H=new Function(I.utilities.hash.body)(), D=new Function("return "+I.utilities.declaration.body)();
  const checks=[];
  const ck=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const norm=x=>x.replace(/\s+/g," ").trim(), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const samePin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
  const queries=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
  const checkedBody=(label,v)=>ck(label+" complete bytes",samePin(H.pin(v.body),v.pin));
  for(const [key,v] of Object.entries(I.utilities))checkedBody("utility "+key,v);
  for(const [key,v] of Object.entries(I.origin))checkedBody("origin "+key,v);
  for(const [key,v] of Object.entries(I.author))checkedBody("author "+key,v);
  const oldBase=JSON.parse(I.origin.base125.body), oldParent=JSON.parse(I.origin.parent129.body);
  const corePlan=JSON.parse(I.selected.core.plan.body), thinPlan=JSON.parse(I.selected.thin.plan.body);
  const plans=[["core",corePlan,oldBase,125,0,126,195],["thin",thinPlan,oldParent,129,4,134,210]];
  for(const [which,p,original,np,nn,nt,ne] of plans){
    const selected=I.selected[which];
    for(const [part,v] of Object.entries(selected))checkedBody(which+" "+part,v);
    ck(which+" original whole provider count",Object.keys(p.providers).length===np);
    for(const [m,row] of Object.entries(p.providers))ck(which+" whole literal provider "+m,eq(row,original.providers[m]));
    const pending=Object.values(p.pending_providers), target=p.targets[0];
    ck(which+" pending and target counts",pending.length===nn&&p.targets.length===1&&p.target_count===1&&p.pending_provider_count===nn);
    ck(which+" target source/audits",samePin(target.source,selected.source.pin)&&samePin(target.audit,selected.full.pin)&&samePin(target.imported_audit,selected.imported.pin));
    ck(which+" target imports",eq(imports(selected.source.body),target.imports));
    ck(which+" literal audited source-only status",target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
    const rows=[...Object.values(p.providers),...pending,...p.targets], byModule=Object.fromEntries(rows.map(r=>[r.module,r]));
    const graphNames=Object.keys(p.graph);
    ck(which+" graph nodes",rows.length===nt&&graphNames.length===nt&&p.node_count===nt&&new Set(rows.map(r=>r.module)).size===nt);
    ck(which+" exact row imports and no missing project nodes",rows.every(r=>eq(p.graph[r.module],r.imports)&&r.imports.every(m=>byModule[m]||p.standard_roots.includes(m))));
    ck(which+" literal standard roots",eq(p.standard_roots,["Lean","Std"]));
    let edges=0,orderGood=true;
    const order=new Map(p.topological_order.map((m,i)=>[m,i]));
    for(const m of graphNames)for(const n of p.graph[m])if(byModule[n]){edges++;if(!(order.get(n)<order.get(m)))orderGood=false;}
    ck(which+" exact project edge count",edges===ne&&p.project_import_edges===ne);
    ck(which+" topological order and acyclicity",p.topological_order.length===nt&&order.size===nt&&graphNames.every(m=>order.has(m))&&orderGood);
    const seen=new Set(), visit=m=>{if(seen.has(m)||!byModule[m])return;seen.add(m);for(const n of p.graph[m])visit(n);};
    visit(target.module);
    ck(which+" complete target closure",seen.size===nt);
    const qs=queries(selected.source.body), fullqs=queries(selected.full.body), impqs=queries(selected.imported.body);
    ck(which+" full ordered query identity",eq(qs,target.query_names)&&eq(qs,fullqs)&&eq(qs,impqs));
    ck(which+" query stage contract",eq(target.source_stage_query_contract,[qs.length,0,qs.length,qs.length]));
    ck(which+" full/imported sole target import",eq(imports(selected.full.body),[target.module])&&eq(imports(selected.imported.body),[target.module]));
    const contracts=target.contracts;
    ck(which+" full theorem and predicate counts",contracts.filter(c=>c.kind==="theorem").length===target.full_theorem_count&&contracts.filter(c=>c.kind==="definition").length===target.predicate_bodies);
    for(const c of contracts){
      const name=c.name.split(".").pop(), decl=D(selected.source.body,name);
      const before=decl.slice(0,decl.indexOf(":=")).replace(new RegExp("^(?:private\\s+)?(?:theorem|def)\\s+"+name+"\\s*"),"").trim();
      ck(which+" source literal header "+name,norm(before)===norm(c.header));
      if(c.kind==="theorem"){
        ck(which+" full literal example "+name,norm(selected.full.body).includes(norm("example "+c.header+" := "+c.name+" "+c.arguments)));
      } else {
        const body=decl.slice(decl.indexOf(":=")+2).trim();
        ck(which+" complete definition body "+name,body===c.body);
        ck(which+" fully expanded predicate audit "+name,norm(selected.full.body).includes(norm(c.name+" "+c.arguments+" = ( "+c.body+" ) := rfl")));
      }
    }
    ck(which+" no proof placeholder or reserved bare binder",!/\b(?:sorry|admit|by_contra)\b/.test(clean(selected.source.body))&&!/\b(?:let|have|intro)\s+prefix\b/.test(clean(selected.source.body)));
    ck(which+" no unapproved execution primitive",!/\b(?:native_decide|run_tac|unsafe|axiom)\b/.test(clean(selected.source.body)));
    ck(which+" zero native/provider replay metadata",p.native_actions===0&&p.provider_replays===0);
  }
  for(const [m,row] of Object.entries(corePlan.providers))ck("shared whole provider "+m,eq(row,thinPlan.providers[m]));
  for(const [m,row] of Object.entries(oldParent.pending_providers))ck("old pending row retained whole "+m,eq(row,thinPlan.pending_providers[m]));
  ck("parent target moved whole to pending",eq(thinPlan.pending_providers[oldParent.targets[0].module],oldParent.targets[0]));
  ck("new P0 core pending row retained whole",eq(thinPlan.pending_providers[corePlan.targets[0].module],corePlan.targets[0]));
  const parentName="ThreeNineTwelveTenNineElevenFirstPortAt", newName="ThreeNineTwelveTenNineElevenSecondPortsAt";
  const parentBody=D(I.origin.parent_source.body,parentName).split(":=").slice(1).join(":=").trim();
  const thinBody=D(I.selected.thin.source.body,newName).split(":=").slice(1).join(":=").trim();
  ck("SAME entire P0 predicate plus only1<=r+s",thinBody===parentBody+" ∧ 1≤r+s");
  const ts=norm(I.selected.thin.source.body), cs=norm(I.selected.core.source.body);
  const witness="e,K,canE,roomK,width,ad,next,maps,one,p,r,s,u,v,w,pbit,rbit,sbit,ubit,vbit,wbit,sourceHead,low1,low2,low3,low4,low5,low6,far1,far2,far3,far4,far5,far6,pzero";
  const compact=s=>s.replace(/\s/g,"");
  ck("SAME destructor exact old witness",compact(ts).includes("obtain⟨"+witness+"⟩:="));
  ck("SAME constructor exact old fields plus active",compact(ts).includes("exact⟨"+witness+",active⟩"));
  ck("SAME parent call unchanged",ts.includes("actual_three_nine_twelve_ten_nine_eleven_first_port t n d room can head"));
  ck("SAME exclusion actual witness/clock",ts.includes("actual_twelve_six_six_four_impossible (t-1) K e roomK canE sourceFour"));
  ck("SAME prefix from existing six head",ts.includes("congrArg (fun xs : List Nat => xs.take 4) sourceHead")&&ts.includes("simpa [pzero,rzero,szero] using sourceFour0"));
  ck("SAME parent invoked exactly once",(ts.match(/actual_three_nine_twelve_ten_nine_eleven_first_port t/g)||[]).length===1);
  const oldTheorem=D(I.origin.parent_source.body,"actual_three_nine_twelve_ten_nine_eleven_first_port").split(":=")[0];
  const newTheorem=D(I.selected.thin.source.body,"actual_three_nine_twelve_ten_nine_eleven_second_ports").split(":=")[0];
  const callerHeader=s=>s.slice(s.indexOf("(t n : Nat)"),s.lastIndexOf(" :"));
  ck("same complete public caller premises",norm(callerHeader(oldTheorem))===norm(callerHeader(newTheorem)));
  for(const sup of I.suppliers){
    checkedBody("supplier "+sup.module,sup.source);
    const row=corePlan.providers[sup.module];
    ck("supplier source matches original authority "+sup.module,!!row&&samePin(row.source,sup.source.pin));
    ck("supplier complete import header "+sup.module,eq(imports(sup.source.body),row.imports));
    for(const d of sup.declarations)ck("whole defining API "+sup.module+"."+d.name,D(sup.source.body,d.name)===d.text);
  }
  const get=(module,name)=>I.suppliers.find(x=>x.module.endsWith(module)).declarations.find(x=>x.name===name).text;
  ck("private Base alias exact",cs.includes("let supplier := `P196.Direct196Overflow.BFiveNineTenFifteenFourSixth let space := `Direct196Overflow.BFiveNineTenFifteenFourSixth")&&get("BFiveNineTenFifteenFourSixth","growing_first").startsWith("private theorem"));
  ck("private Ten alias exact",cs.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn let space := `Direct196Overflow.BTenEighteenZeroNineReturn")&&["ng_cell","ng_old_inverse","growing_emission"].every(n=>get("BTenEighteenZeroNineReturn",n).startsWith("private theorem")));
  ck("correct actual-head-one namespace",cs.includes("open _root_.Actual196BSecondNongrowingRootOneLowFourStepMode (actual_head_one_growing_predecessor)"));
  ck("correct growing-output-bounds namespace",cs.includes("open _root_.Actual196BSecondNongrowingRootOneGrowingRestriction (growing_output_bounds)"));
  const low=norm(D(I.selected.core.source.body,"low_second_nongrowing"));
  ck("low-second source frame exact",low.includes("reuse1266Base[growing_first] q K A ad room positive atMostNine one out0"));
  ck("low-second physical reverse at0 exact",low.includes("(folded_carry_transition q K 0 (by omega) ad.2.2.2.1).2 rw [Nat.sub_zero,one,q0] at reverse0"));
  ck("low-second actual second emission exact",low.includes("reuse1266Ten[growing_emission] q K 1 ad (by decide) (by omega) one rw [out1,q0,low1] at emitted"));
  ck("low-second accepted bound exact arguments",low.includes("growing_output_bounds A 1 B (q 1) (carry q (K-1)) (by decide) (by omega) reverse0.symm emitted"));
  ck("low-second gap explicit",low.includes("(gap : B+1<A)")&&low.includes("omega"));
  const first=norm(D(I.selected.core.source.body,"actual_one_ten_fifteen_four_impossible"));
  ck("actual-head-one original inputs",first.includes("actual_head_one_growing_predecessor t n d (by omega) (by omega) can current0"));
  ck("actual-head-one let-q normalization",first.includes("change nextWidth q K=n at next change carry q K=1 at one"));
  ck("second-ten original current head projection",first.includes("current0 : columnSum d n 0=1 := congrArg (fun xs : List Nat => xs.getD 0 0) head"));
  ck("second-ten physical reverse exact",first.includes("(folded_carry_transition q K 1 (by omega) ad.2.2.2.1).2 rw [show K-1-1=K-2 by omega] at reverse1"));
  ck("second-ten physical equation exact",first.includes("equation1 : 10=(q 1+1)%10+carry q (K-1) := by omega"));
  ck("second-ten scalar bounded actual arguments",first.includes("second_ten_cell (q 1) (carry q (K-1)) (carry q (K-2)) (ad.2.2.1 1 (by omega)) (by omega) (by omega) reverse1 equation1"));
  ck("low2 normalized from actual recurrence",first.includes("low2 : carry q 2=1 := by change (q 1+carry q 1)/10=1 rw [q1,low1]"));
  ck("exact growing interior A9 B6 call",first.includes("growing_actual_interior_balance q K 2 9 6 1 ad (by decide) (by omega) one (by decide) (by decide) (by decide) q1 low2 (by rw [show K-2+1=K-1 by omega]; exact far1) out2"));
  ck("third reverse index and coefficient",first.includes("(folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2 rw [show K-1-2=K-3 by omega,q2] at reverse2"));
  ck("fourth emission exact",first.includes("reuse1266Ten[growing_emission] q K 3 ad (by decide) (by omega) one rw [out3,q2,low3] at emitted3"));
  ck("final bound exact actual reverse/sum",first.includes("growing_output_bounds 6 (carry q (K-2)) 4 (q 3) (carry q (K-3)) (by omega) (by omega) reverse2.symm emitted3"));
  ck("four exact current clock lemmas",(cs.match(/have clock := actual_width_five_three t n d/g)||[]).length===4);
  ck("three fixed previous-row calls",(cs.match(/ZeroGapASecondActual.previous_columns t n d/g)||[]).length===3);
  ck("all four let-q width normalizations",(cs.match(/change nextWidth q K=n at next/g)||[]).length===4);
  ck("two low-second guard K widths obtained",(cs.match(/have maxWidth : nextWidth q K≤K\+1/g)||[]).length===2);
  ck("two intended low-second mode applications",cs.includes("low_second_nongrowing q K 3 1 ad")&&cs.includes("low_second_nongrowing q K 6 3 ad"));
  ck("head12 forces NG by existing API",cs.includes("forward_head_gt_ten_nongrowing q K ad (by omega)"));
  const fixed=[
    {name:"actual_twelve_six_six_four_impossible",target:[12,6,6,4],source:[6,3,3,2],low:[0,0,0,0],far:[0,0,0,0],callee:"actual_six_three_three_two_impossible"},
    {name:"actual_six_three_three_two_impossible",target:[6,3,3,2],source:[3,1,11,10],low:[0,0,1,1],far:[0,1,1,1],callee:"actual_three_one_eleven_ten_impossible"},
    {name:"actual_three_one_eleven_ten_impossible",target:[3,1,11,10],source:[1,10,15,4],low:[0,1,1,0],far:[1,1,0,1],callee:"actual_one_ten_fifteen_four_impossible"}
  ];
  for(const f of fixed){
    const decl=norm(D(I.selected.core.source.body,f.name));
    ck(f.name+" exact SAME final call",decl.includes(f.callee+" (t-1) n e room canE sourceFour"));
    ck(f.name+" exact fixed head",decl.includes("wordPrefix q 4=["+f.source.join(",")+"]"));
    for(let i=0;i<4;i++){
      const lo=i?f.low[i-1]:0,hi=i?f.far[i-1]:0,y=f.target[i];
      ck(f.name+" source coefficient"+i,decl.includes("change q "+i+"="+f.source[i]+" at q"+i));
      ck(f.name+" low"+(i+1),decl.includes("change carry q "+(i+1)+"="+f.low[i]+" at low"+(i+1)));
      ck(f.name+" far"+(i+1),decl.includes("change carry q (n-"+(i+1)+")="+f.far[i]+" at far"+(i+1)));
      const lowHyp=i?"low"+i:"rfl",farHyp=i?"far"+i:"zero";
      ck(f.name+" exact physical NG call"+i,decl.includes("reuse1266Ten[ng_cell] q n "+i+" "+lo+" "+hi+" "+y+" ad (by omega) zero "+lowHyp+" "+farHyp+" out"+i));
      ck(f.name+" exact inverse call"+i,decl.includes("reuse1266Ten[ng_old_inverse] (q "+i+") "+lo+" "+hi+" "+y+" (carry q "+(i+1)+") (carry q (n-"+(i+1)+")) cell"+i+" (by decide) (by decide) (by decide) (by decide)"));
    }
  }
  const attributed=get("Actual196FourteenSourceEighteenZeroReturnSourceForms","one_ten_nine_growing_source");
  ck("first-cell reuse explicitly attributed",I.selected.core.source.body.includes("c59a81d0e594c2fb18c9b30c5915c3b51dfef181")&&attributed.includes("have hAports : A = 18 ∧ p = 1"));
  const cells=JSON.parse(I.author.cell_results.body);
  ck("saved author9 cell evidence retained",cells.checked===9&&cells.failed===0&&cells.qualification.includes("do not establish"));
  const ng=(src,low,far,out)=>{
    let lo=0,hi=0;
    for(let i=0;i<src.length;i++){
      const x=src[i],a=low[i],b=far[i];
      if(!(x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&out[i]+10*(a+hi)===2*x+lo+b))return false;
      lo=a;hi=b;
    }
    return true;
  };
  for(let i=0;i<3;i++){
    const f=fixed[i],ch=cells.chains[i];
    ck("saved chain"+i+" exact source/target/ports",ch.rows.length===1&&eq(ch.target,f.target)&&eq(ch.rows[0].q,f.source)&&eq(ch.rows[0].low,f.low)&&eq(ch.rows[0].far,f.far));
    ck("saved chain"+i+" original NG equations",ng(ch.rows[0].q,ch.rows[0].low,ch.rows[0].far,ch.target));
  }
  for(const row of cells.second)ck("saved second-ten original equations "+JSON.stringify(row),row.x===18&&row.b===1&&row.low===1&&10===(row.x+1)%10+row.b&&row.b===Math.floor((row.x+row.z)/10));
  for(const row of cells.third)ck("saved third15 original equations "+JSON.stringify(row),row.x===6+9*row.b&&row.low===row.b&&15===(row.x+1)%10+(18+row.b)%10&&row.b===Math.floor((row.x+row.z)/10));
  ck("claimed fourth bound exactly matches accepted lowerA",cells.fourth_min===5&&get("Actual196BSecondNongrowingRootOneGrowingRestriction","growing_output_bounds").includes("A ≤ v+1"));
  ck("low-second numerical gaps valid",cells.lowMode.length===2&&cells.lowMode.every(x=>x.B+1<x.A&&x.hits.length===0));
  const manifest=JSON.parse(I.author.manifest.body);
  ck("original author manifest targets exact",manifest.modules.every(m=>samePin(m.source,(m.target.module===corePlan.targets[0].module?I.selected.core:I.selected.thin).source.pin)));
  ck("no unexecuted activity promoted",I.scope.native_actions===0&&I.scope.provider_replays===0&&I.scope.object_acquisitions===0&&I.scope.source_edits===0&&I.scope.old_inverse_graph_reruns===0);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-3912-p0-independent-whole-peer-result-v1",checked:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed,checks,scope:"Executed literal source/metadata/statement/ordered-witness and saved-cell equation checks only. No Lean/kernel execution, accepted-proof replay or inverse enumeration."};
};
