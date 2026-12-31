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
  const plans=[["core",corePlan,oldBase,125,1,127,196],["thin",thinPlan,oldParent,129,6,136,213]];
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
  for(const [m,row] of Object.entries(oldParent.pending_providers))ck("inherited pending row "+m,eq(row,thinPlan.pending_providers[m]));
  ck("whole old parent target retained as pending",eq(thinPlan.pending_providers[oldParent.targets[0].module],oldParent.targets[0]));
  ck("whole new core retained as pending",eq(thinPlan.pending_providers[corePlan.targets[0].module],corePlan.targets[0]));
  const pendingPlan=JSON.parse(I.pending_API.plan.body), pendingTarget=pendingPlan.targets[0];
  for(const part of ["source","full","imported","plan","closed_peer"])checkedBody("pending helper "+part,I.pending_API[part]);
  ck("exact low-second parent row",eq(corePlan.pending_providers[I.pending_API.module],pendingTarget));
  ck("pending helper remains uncompiled",I.pending_API.status==="SOURCE_ONLY_UNCOMPILED"&&pendingTarget.status==="SOURCE_ONLY_UNCOMPILED"&&pendingTarget.object===null);
  ck("pending helper source/full/imported identity",samePin(pendingTarget.source,I.pending_API.source.pin)&&samePin(pendingTarget.audit,I.pending_API.full.pin)&&samePin(pendingTarget.imported_audit,I.pending_API.imported.pin));
  for(const d of I.pending_API.declarations)ck("complete pending API "+d.name,D(I.pending_API.source.body,d.name)===d.text);
  const parentName="ThreeNineTwelveTenNineElevenSecondPortsAt", newName="ThreeNineTwelveTenNineElevenFifthPortAt";
  const parentBody=D(I.origin.parent_source.body,parentName).split(":=").slice(1).join(":=").trim();
  const thinBody=D(I.selected.thin.source.body,newName).split(":=").slice(1).join(":=").trim();
  ck("SAME whole original predicate plus only u<=r",thinBody===parentBody+" ∧ u≤r");
  const ts=norm(I.selected.thin.source.body), cs=norm(I.selected.core.source.body), compact=s=>s.replace(/\s/g,"");
  const witness="e,K,canE,roomK,width,ad,next,maps,one,p,r,s,u,v,w,pbit,rbit,sbit,ubit,vbit,wbit,sourceHead,low1,low2,low3,low4,low5,low6,far1,far2,far3,far4,far5,far6,pzero,active";
  ck("SAME exact complete destructor",compact(ts).includes("obtain⟨"+witness+"⟩:="));
  ck("SAME exact complete constructor plus fifth bound",compact(ts).includes("exact⟨"+witness+",fifthBound⟩"));
  ck("one exact original history call",(ts.match(/actual_three_nine_twelve_ten_nine_eleven_second_ports t n d room can head/g)||[]).length===1);
  ck("same actual earlier row and clock",ts.includes("actual_twelve_six_six_thirteen_fourteen_impossible (t-1) K e roomK canE sourceFive"));
  ck("existing prefix projection takes exactly five",ts.includes("congrArg (fun xs : List Nat => xs.take 5) sourceHead"));
  ck("only violating bit arm selected",ts.includes("by_cases h : u≤r")&&ts.includes("have rzero : r=0 := by omega")&&ts.includes("have uone : u=1 := by omega")&&ts.includes("have sone : s=1 := by omega"));
  ck("exact five-prefix simplification",ts.includes("simpa [pzero,rzero,sone,uone] using sourceFive0"));
  const oldTheorem=D(I.origin.parent_source.body,"actual_three_nine_twelve_ten_nine_eleven_second_ports").split(":=")[0];
  const newTheorem=D(I.selected.thin.source.body,"actual_three_nine_twelve_ten_nine_eleven_fifth_port").split(":=")[0];
  const callerHeader=s=>s.slice(s.indexOf("(t n : Nat)"),s.lastIndexOf(" :"));
  ck("unchanged complete public caller premises",norm(callerHeader(oldTheorem))===norm(callerHeader(newTheorem)));
  for(const sup of I.suppliers){
    checkedBody("supplier "+sup.module,sup.source);
    const row=corePlan.providers[sup.module];
    ck("supplier exact original source "+sup.module,!!row&&samePin(row.source,sup.source.pin));
    ck("supplier complete imports "+sup.module,eq(imports(sup.source.body),row.imports));
    for(const d of sup.declarations)ck("whole exact API "+sup.module+"."+d.name,D(sup.source.body,d.name)===d.text);
  }
  const get=(suffix,name)=>I.suppliers.find(x=>x.module.endsWith(suffix)).declarations.find(x=>x.name===name).text;
  ck("Ten private module and namespace",cs.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTenEighteenZeroNineReturn let space := "+String.fromCharCode(96)+"Direct196Overflow.BTenEighteenZeroNineReturn"));
  ck("P0 private module and namespace",cs.includes("let supplier := "+String.fromCharCode(96)+"P196.Direct196Overflow.BTwelveSixSixFourExclusion let space := "+String.fromCharCode(96)+"Direct196Overflow.BTwelveSixSixFourExclusion"));
  ck("private helper declaration kind",I.pending_API.declarations[0].text.startsWith("private theorem low_second_nongrowing"));
  ck("Ten private declaration kinds",get("BTenEighteenZeroNineReturn","NgCell").startsWith("private def")&&["ng_cell","ng_old_inverse"].every(n=>get("BTenEighteenZeroNineReturn",n).startsWith("private theorem")));
  ck("terminal scalar binds exact NgCell18",cs.includes("private theorem ng_zero_one_eighteen_impossible (x a b : Nat) (cell : reuse126613Ten[NgCell] x 0 1 18 a b) : False := by obtain ⟨bound,abit,bbit,low,high,emission⟩ := cell omega"));
  ck("ng_old_inverse preserves nonneutral <=17 domain",get("BTenEighteenZeroNineReturn","ng_old_inverse").includes("(bound : y≤17) (notNine : y≠9)"));
  ck("three independently derived actual clocks",(cs.match(/have clock := actual_width_five_three t n d \(by omega\) can/g)||[]).length===3);
  ck("three SAME predecessor extractions",(cs.match(/ZeroGapASecondActual.previous_columns t n d \(by omega\) can/g)||[]).length===3);
  ck("three exact local-q width folds",(cs.match(/change nextWidth q K=n at next/g)||[]).length===3);
  ck("two incoming low-second mode calls",(cs.match(/reuse126613P0\[low_second_nongrowing\]/g)||[]).length===2);
  ck("head-three mode arguments",cs.includes("q K 3 1 ad (by omega) (by decide) (by decide) (by decide) out0 out1"));
  ck("head-six mode arguments",cs.includes("q K 6 3 ad (by omega) (by decide) (by decide) (by decide) out0 out1"));
  ck("both source-width lower bounds precede helper",(cs.match(/have maxWidth : nextWidth q K≤K\+1 := by unfold nextWidth split <;> omega/g)||[]).length===2);
  ck("head-twelve mode uses original exact API",cs.includes("forward_head_gt_ten_nongrowing q K ad (by omega)"));
  ck("three width equalities retain nongrowth",(cs.match(/have width : K=n := by simpa \[nextWidth,zero\] using next subst K/g)||[]).length===3);
  const cases=[
    {name:"actual_three_one_eleven_twelve_eighteen_impossible",out:[3,1,11,12,18],src:[1,10,15,5],low:[0,1,1,0],far:[1,1,0,1]},
    {name:"actual_six_three_three_six_seventeen_impossible",out:[6,3,3,6,17],src:[3,1,11,12,18],low:[0,0,1,1,1],far:[0,1,1,1,0]},
    {name:"actual_twelve_six_six_thirteen_fourteen_impossible",out:[12,6,6,13,14],src:[6,3,3,6,17],low:[0,0,0,0,1],far:[0,0,0,1,0]}
  ];
  let inverseCount=0,cellCount=0;
  for(const row of cases){
    const d=norm(D(I.selected.core.source.body,row.name));
    for(let i=0;i<5;i++){
      const lo=i===0?0:row.low[i-1],hi=i===0?0:row.far[i-1],y=row.out[i];
      ck(row.name+" original outgoing coefficient "+i,d.includes("have out"+i+" : nextColumns q K "+i+"="+y+" := (maps "+i+" (by omega)).trans (congrArg (fun xs : List Nat => xs.getD "+i+" 0) head)"));
      ck(row.name+" exact physical NG cell "+i,d.includes("have cell"+i+" := reuse126613Ten[ng_cell] q n "+i+" "+lo+" "+hi+" "+y+" ad (by omega) zero "+(i===0?"rfl zero":"low"+i+" far"+i)+" out"+i));
      cellCount++;
      if(i<row.src.length){
        ck(row.name+" exact inverse arguments "+i,d.includes("(q "+i+") "+lo+" "+hi+" "+y+" (carry q "+(i+1)+") (carry q (n-"+(i+1)+")) cell"+i+" (by decide) (by decide) (by decide) (by decide)"));
        ck(row.name+" actual source coefficient "+i,d.includes("change q "+i+"="+row.src[i]+" at q"+i));
        ck(row.name+" actual reflected carry "+i,d.includes("change carry q (n-"+(i+1)+")="+row.far[i]+" at far"+(i+1)));
        ck(row.name+" actual low carry "+i,d.includes("change carry q "+(i+1)+"="+row.low[i]+" at low"+(i+1)));
        ck(row.name+" inverse permitted output "+i,1<=y&&y<=17&&y!==9);
        ck(row.name+" original forward/low equation "+i,row.low[i]===Math.floor((row.src[i]+lo)/10));
        ck(row.name+" original reflected equation "+i,hi===Math.floor((row.src[i]+row.far[i])/10));
        ck(row.name+" original emission equation "+i,y+10*(row.low[i]+hi)===2*row.src[i]+lo+row.far[i]);
        inverseCount++;
      }
    }
  }
  ck("exact inverse call count",inverseCount===14&&(cs.match(/:= reuse126613Ten\[ng_old_inverse\]/g)||[]).length===14);
  ck("exact physical cell call count",cellCount===15&&(cs.match(/:= reuse126613Ten\[ng_cell\]/g)||[]).length===15);
  ck("terminal18 uses direct cell and actual fifth ports",cs.includes("exact ng_zero_one_eighteen_impossible (q 4) (carry q 5) (carry q (n-5)) cell4"));
  ck("first SAME join exact actual time/width",cs.includes("exact actual_three_one_eleven_twelve_eighteen_impossible (t-1) n e room canE sourceFive"));
  ck("second SAME join exact actual time/width",cs.includes("exact actual_six_three_three_six_seventeen_impossible (t-1) n e room canE sourceFive"));
  ck("minimal scalar contradiction in lowcarry0 branch",18+10>2*9+1);
  ck("minimal scalar contradiction in lowcarry1 branch",18+20>2*18+1);
  ck("thin violating bit case has exact concrete prefix",eq([12,6+9*0,6+9*0,4+9*1,5+9*1],[12,6,6,13,14]));
  const cells=JSON.parse(I.author.cell_results.body), repair=JSON.parse(I.author.checker_repair.body), initial=JSON.parse(I.author.initial_check_result.body);
  ck("original saved local evidence not promoted",cells.checked===4&&cells.failed===0&&cells.qualification.includes("uncompiled"));
  ck("saved row1 matches independently checked equations",eq(cells.rows[0][0].q,cases[2].src)&&eq(cells.rows[0][0].low,cases[2].low)&&eq(cells.rows[0][0].far,cases[2].far));
  ck("saved row2 matches independently checked equations",eq(cells.rows[1][0].q,cases[1].src)&&eq(cells.rows[1][0].low,cases[1].low)&&eq(cells.rows[1][0].far,cases[1].far));
  ck("saved terminal emptiness explicitly retained",eq(cells.rows[2],[])&&eq(cells.impossible,[]));
  ck("initial author checker result preserved",initial.checked===50&&initial.failed===1&&repair.classification==="AUTHOR_CHECKER_ONLY"&&samePin(repair.initial_result,I.author.initial_check_result.pin));
  ck("author-only label fix did not change candidates",eq(repair.candidate_sources_unchanged,[I.selected.core.source.pin,I.selected.thin.source.pin])&&repair.native_invocations===0&&repair.replacement.includes("sourceFive"));
  ck("no unexecuted activity promoted",I.scope.native_actions===0&&I.scope.provider_replays===0&&I.scope.object_acquisitions===0&&I.scope.source_edits===0&&I.scope.old_inverse_graph_reruns===0);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-3912-p0-fifth-independent-whole-peer-result-v1",checked:checks.length,passed:checks.length-failed.length,failed:failed.length,failures:failed,checks,scope:"Executed source/metadata/statement/ordered-witness and fixed original coefficient checks only. No Lean/kernel execution, accepted-proof replay or inverse enumeration."};
};
