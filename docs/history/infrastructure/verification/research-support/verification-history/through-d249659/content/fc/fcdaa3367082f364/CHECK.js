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
  const plans=[["core",corePlan,oldBase,125,0,126,195],["thin",thinPlan,oldParent,129,2,132,206]];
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
  ck("parent row preserved whole",eq(thinPlan.pending_providers[oldParent.targets[0].module],oldParent.targets[0]));
  ck("new core pending row preserved whole",eq(thinPlan.pending_providers[corePlan.targets[0].module],corePlan.targets[0]));
  const parentName="ThreeNineTwelveTenNineElevenGrowingAt", newName="ThreeNineTwelveTenNineElevenFirstPortAt";
  const parentBody=D(I.origin.parent_source.body,parentName).split(":=").slice(1).join(":=").trim();
  const thinBody=D(I.selected.thin.source.body,newName).split(":=").slice(1).join(":=").trim();
  ck("SAME whole old predicate plus only p=0",thinBody===parentBody+" ∧ p=0");
  const ts=norm(I.selected.thin.source.body), cs=norm(I.selected.core.source.body);
  const witness="e,K,canE,roomK,width,ad,next,maps,one,p,r,s,u,v,w,pbit,rbit,sbit,ubit,vbit,wbit,sourceHead,low1,low2,low3,low4,low5,low6,far1,far2,far3,far4,far5,far6";
  const compact=s=>s.replace(/\s/g,"");
  ck("SAME destructor exact original witness",compact(ts).includes("obtain⟨"+witness+"⟩:="));
  ck("SAME constructor exact old fields plus conclusion",compact(ts).includes("exact⟨"+witness+",pzero⟩"));
  ck("SAME parent call unchanged",ts.includes("actual_three_nine_twelve_ten_nine_eleven_growing t n d room can head"));
  ck("SAME actual exclusion witness/clock",ts.includes("actual_twelve_fifteen_six_family_impossible (t-1) K r e roomK rbit canE sourceThree"));
  ck("SAME prefix projection from existing head",ts.includes("congrArg (fun xs : List Nat => xs.take 3) sourceHead"));
  ck("SAME thin exactly one old history invocation",(ts.match(/actual_three_nine_twelve_ten_nine_eleven_growing t/g)||[]).length===1);
  const oldTheorem=D(I.origin.parent_source.body,"actual_three_nine_twelve_ten_nine_eleven_growing").split(":=")[0];
  const newTheorem=D(I.selected.thin.source.body,"actual_three_nine_twelve_ten_nine_eleven_first_port").split(":=")[0];
  const callerHeader=s=>s.slice(s.indexOf("(t n : Nat)"),s.lastIndexOf(" :"));
  ck("same complete public caller premises",norm(callerHeader(oldTheorem))===norm(callerHeader(newTheorem)));
  for(const sup of I.suppliers){
    checkedBody("supplier "+sup.module,sup.source);
    const row=corePlan.providers[sup.module];
    ck("supplier source matches original authority "+sup.module,!!row&&samePin(row.source,sup.source.pin));
    ck("supplier complete imports "+sup.module,eq(imports(sup.source.body),row.imports));
    for(const d of sup.declarations)ck("whole API "+sup.module+"."+d.name,D(sup.source.body,d.name)===d.text);
  }
  const get=(module,name)=>I.suppliers.find(x=>x.module.endsWith(module)).declarations.find(x=>x.name===name).text;
  ck("private supplier alias Base correct",cs.includes("let supplier := `P196.Direct196Overflow.BFiveNineTenFifteenFourSixth let space := `Direct196Overflow.BFiveNineTenFifteenFourSixth")&&get("BFiveNineTenFifteenFourSixth","growing_first").startsWith("private theorem"));
  ck("private supplier alias Ten correct",cs.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn let space := `Direct196Overflow.BTenEighteenZeroNineReturn")&&["ng_cell","ng_old_inverse","growing_emission"].every(n=>get("BTenEighteenZeroNineReturn",n).startsWith("private theorem")));
  ck("equal balance exact source call",cs.includes("growing_actual_equal_balance q K 1 3 1 ad (by decide) (by omega) one (by decide) q0 low1 (by rw [show K-1+1=K by omega]; exact one) out1"));
  ck("interior balance exact corrected coefficient",cs.includes("growing_actual_interior_balance q K 1 6 1 1 ad (by decide) (by omega) one (by decide) (by decide) (by decide) q0 low1 (by rw [show K-1+1=K by omega]; exact one) out1"));
  ck("folded reverse uses source second and physical K-2",cs.includes("(folded_carry_transition q K 1 (by omega) ad.2.2.2.1).2 rw [show K-1-1=K-2 by omega,q1] at reverse1"));
  ck("three independent current clocks",(cs.match(/have clock := actual_width_five_three t n d/g)||[]).length===3);
  ck("three SAME previous-column calls",(cs.match(/ZeroGapASecondActual.previous_columns t n d/g)||[]).length===3);
  ck("three let-q width normalizations",(cs.match(/change nextWidth q K=n at next/g)||[]).length===3);
  ck("existing one-large call has exact actual witness",cs.includes("actual_one_large_impossible (t-1) n e (by omega) (by omega) canE q0 large"));
  ck("high-six calls exact earlier-three witness",cs.includes("actual_three_three_high_impossible (t-1) n (q 2) e room large canE sourceThree"));
  ck("twelve calls exact earlier-six witness",cs.includes("actual_six_seven_high_impossible (t-1) n (q 2) e room (by omega) (by omega) canE sourceThree"));
  ck("two complete growing/NG branches",(cs.match(/by_cases zero : carry q K=0/g)||[]).length===2);
  ck("head12 mode uses existing exact API",cs.includes("forward_head_gt_ten_nongrowing q K ad (by omega)"));
  ck("bit-bound-to-growth conversion present",(cs.match(/have top := carry_bounded q K ad.2.2.1 K \(Nat.le_refl K\)/g)||[]).length===2&&(cs.match(/have one : carry q K=1 := by omega/g)||[]).length===2);
  const cells=JSON.parse(I.author.cell_results.body), correction=JSON.parse(I.author.coefficient_correction.body);
  ck("original author local evidence retained",cells.checked===10&&cells.failed===0&&cells.qualification.includes("uncompiled"));
  ck("coefficient correction preserved honestly",correction.id==="P1-COEFFICIENT-01"&&correction.status==="RESOLVED_DURING_FORMALIZATION"&&samePin(correction.selected_source,I.selected.core.source.pin)&&correction.native_actions===0);
  const ng=(src,low,far,out)=>{
    let lo=0,hi=0;
    for(let i=0;i<src.length;i++){
      const x=src[i],a=low[i],b=far[i];
      if(!(x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&out[i]+10*(a+hi)===2*x+lo+b))return false;
      lo=a;hi=b;
    }
    return true;
  };
  for(const ch of cells.chains){
    ck("saved r"+ch.r+" first original NG equations",ch.u.length===1&&ng(ch.u[0].q,ch.u[0].low,ch.u[0].far,ch.start));
    ck("saved r"+ch.r+" second original NG equations",ch.v.length===1&&ng(ch.v[0].q,ch.v[0].low,ch.v[0].far,ch.u[0].q));
    ck("saved r"+ch.r+" theorem chain values",eq(ch.u[0].q,[6,7,13+4*ch.r])&&eq(ch.v[0].q,[3,3,16+2*ch.r]));
  }
  ck("saved NG33 old cap original equations",ng(cells.oldCap[0].q,cells.oldCap[0].low,cells.oldCap[0].far,[3,3])&&eq(cells.oldCap[0].q,[1,11]));
  for(const row of cells.equal)ck("saved equal-balance physical second "+JSON.stringify(row),row.x===9*row.b&&row.low===row.b&&row.b===Math.floor((row.x+row.z)/10)&&3===(row.x+1)%10+(12+row.b)%10&&9+(row.x+row.z)%10<=10);
  for(const row of cells.seven)ck("saved corrected interior second "+JSON.stringify(row),row.x===1+9*row.b&&row.low===row.b&&row.b===Math.floor((row.x+row.z)/10)&&7===(row.x+1)%10+(15+row.b)%10&&9+(row.x+row.z)%10<=11);
  ck("old coefficient2 has concrete wrong emission", (2+1)%10+(15+0)%10===8&&(1+1)%10+(15+0)%10===7);
  ck("no unexecuted activity promoted",I.scope.native_actions===0&&I.scope.provider_replays===0&&I.scope.object_acquisitions===0&&I.scope.source_edits===0&&I.scope.old_inverse_graph_reruns===0);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-3912-p1-independent-whole-peer-result-v1",checked:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed,checks,scope:"Executed source/metadata/statement/ordered-witness and saved-cell equation checks only. No Lean/kernel execution, accepted-proof replay or inverse enumeration."};
};
