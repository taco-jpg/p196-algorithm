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
  const plans=[["core",corePlan,oldBase,125,2,128,197],["thin",thinPlan,oldParent,129,10,140,219]];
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

  const parentCore=JSON.parse(I.origin.core_parent_plan.body),parentThin=JSON.parse(I.origin.thin_parent_plan.body);
  for(const [m,r]of Object.entries(parentCore.pending_providers))ck("retained core pending row "+m,eq(corePlan.pending_providers[m],r));
  ck("Sixth core moved literally to pending",eq(corePlan.pending_providers[parentCore.targets[0].module],parentCore.targets[0]));
  for(const [m,r]of Object.entries(parentThin.pending_providers))ck("retained thin pending row "+m,eq(thinPlan.pending_providers[m],r));
  ck("old Sixth thin moved literally to pending",eq(thinPlan.pending_providers[parentThin.targets[0].module],parentThin.targets[0]));
  ck("new core moved literally into thin pending",eq(thinPlan.pending_providers[corePlan.targets[0].module],corePlan.targets[0]));
  for(const [m,row]of Object.entries(corePlan.providers))ck("shared whole provider row "+m,eq(row,thinPlan.providers[m]));
  for(const a of I.suppliers){
    checkedBody("supplier "+a.module,a.source);
    const r=corePlan.providers[a.module];
    ck("supplier exact source "+a.module,!!r&&(r.source.git_blob||r.source.blob)===a.source.pin.git_blob);
    for(const d of a.declarations)ck("whole defining API "+a.module+"."+d.name,D(a.source.body,d.name)===d.body);
  }
  for(const a of I.pending_API){
    checkedBody("pending exact source "+a.module,a.source);
    ck("pending source binding "+a.module,corePlan.pending_providers[a.module].source.git_blob===a.source.pin.git_blob);
    for(const d of a.declarations)ck("whole pending API "+a.module+"."+d.name,D(a.source.body,d.name)===(d.body??d.text));
  }
  const C=I.selected.core.source.body,T=I.selected.thin.source.body,PS=I.origin.core_parent_source.body;
  const defBody=(s,n)=>{const d=D(s,n);return d.slice(d.indexOf(":=")+2).trim();};
  const oldPred=defBody(I.origin.thin_parent_source.body,"ThreeNineTwelveTenNineElevenSixthPortAt");
  const newPred=defBody(T,"ThreeNineTwelveTenNineElevenFixedZeroHistoryAt");
  const suffix=" ∧\n      (r=0 → FixedZeroSixHistoryAt (t-1) K e)";
  ck("entire old predicate exact prefix",newPred===oldPred+suffix);
  ck("same original actual caller unchanged",thinPlan.targets[0].contracts[0].header.replace("ThreeNineTwelveTenNineElevenFixedZeroHistoryAt","ThreeNineTwelveTenNineElevenSixthPortAt")===parentThin.targets[0].contracts[0].header);
  ck("single old supplier selection",(T.match(/actual_three_nine_twelve_ten_nine_eleven_sixth_port t n d room can head/g)||[]).length===1);
  ck("same e/K derived head",T.includes("simpa [pzero,rzero,sone,uzero,vzero] using sourceHead"));
  ck("same source argument to history",T.includes("actual_fixed_zero_six_history (t-1) K e roomK canE sourceSix"));
  ck("free terminal w retained",T.includes("p,r,s,u,v,w,pbit,rbit,sbit,ubit,vbit,wbit,sourceHead")&&!/\bw\s*=\s*[01]/.test(clean(T)));
  ck("thin complete reconstruction",T.includes("pzero,active,fifthBound,sixthBound,earlier⟩"));
  const oldAudit=I.origin.original_thin_audit.body,newAudit=I.selected.thin.full.body;
  const openLine="open _root_.Direct196Overflow.BTwelveSixFixedZeroEarlier\n";
  ck("FIXED0-AUDIT-01 exact inverse",newAudit.replace(openLine,"")===oldAudit&&(newAudit.match(/open _root_\.Direct196Overflow\.BTwelveSixFixedZeroEarlier/g)||[]).length===1);
  ck("original exact finding",!oldAudit.includes(openLine)&&oldAudit.includes("(r=0 → FixedZeroSixHistoryAt"));
  const oldPlan=JSON.parse(I.origin.original_thin_plan.body),inverse=JSON.parse(I.selected.thin.plan.body);
  inverse.targets[0].audit=oldPlan.targets[0].audit;
  ck("plan only target audit changed",JSON.stringify(inverse,null,2)+"\n"===I.origin.original_thin_plan.body);
  ck("finding preserved",I.finding.id==="FIXED0-AUDIT-01"&&I.finding.candidate_source_changed===false&&I.finding.public_contract_changed===false);
  ck("original/final core unchanged",JSON.parse(I.origin.original_author_map.body).core.source.git_blob===corePlan.targets[0].source.git_blob);
  ck("original/final thin unchanged",JSON.parse(I.origin.original_author_map.body).thin.source.git_blob===thinPlan.targets[0].source.git_blob);
  const modeMacros=[
    ["reuseFixedZero","P196.Direct196Overflow.BTwelveSixSixThirteenFiveFifteenExclusion","Direct196Overflow.BTwelveSixSixThirteenFiveFifteenExclusion",C],
    ["reuse1266135Ten","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn",PS],
    ["reuse1266135Base","P196.Direct196Overflow.BFiveNineTenFifteenFourSixth","Direct196Overflow.BFiveNineTenFifteenFourSixth",PS],
    ["reuse1266135P0","P196.Direct196Overflow.BTwelveSixSixFourExclusion","Direct196Overflow.BTwelveSixSixFourExclusion",PS]
  ];
  for(const [m,mod,ns,s]of modeMacros){const start=s.indexOf('macro "'+m+'['),end=s.indexOf("\n\n",start),b=s.slice(start,end);ck("exact private macro "+m,start>=0&&b.includes("let supplier := \x60"+mod)&&b.includes("let space := \x60"+ns)&&b.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));}
  const g=D(C,"actual_one_ten_fifteen_five_seventeen_seventeen_earlier");
  ck("growing own width derived before source",g.indexOf("have wide : 7≤n := reuseFixedZero[six_room]")>=0&&g.indexOf("have wide")<g.indexOf("actual_head_one_growing_predecessor"));
  ck("growing distinct actual ends",g.includes("columnSum d n 0=1")&&g.includes("columnSum d n 5=17"));
  ck("growing same nextWidth q and top",g.includes("change nextWidth q K=n at next")&&g.includes("change carry q K=1 at one"));
  ck("growing width join",g.includes("have width : K+1=n := by simpa [nextWidth,one] using next"));
  ck("second ten existing scalar",g.includes("reuse1266135P0[second_ten_cell] (q 1)")&&g.includes("reverse1 equation1"));
  ck("third interior exact A9/B6",g.includes("growing_actual_interior_balance q K 2 9 6 1 ad"));
  ck("fourth existing five-after-six",g.includes("reuseFixedZero[five_after_six_cell]")&&g.includes("reverse3 emitted3"));
  ck("fifth exact reverse bound",g.includes("show K-1-4=K-5 by omega,far4zero")&&g.includes("have q4 : q 4=7 := by omega"));
  ck("sixth literal zero-add normalization",g.includes("simpa only [Nat.add_zero] using emitted5"));
  ck("last reverse port actual",g.includes("show K-1-5=K-6 by omega")&&g.includes("reverse5 equation5"));
  ck("complete growing constructor",g.includes("low1,low2,low3one,low4,low5,low6,\n    far1,far2one,far3zero,far4zero,far5one,far6one"));
  for(let i=1;i<=5;i++){
    ck("growing exact emission or balance index "+i,i===2?g.includes("growing_actual_interior_balance q K 2 9 6 1 ad"):g.includes("reuse1266135Ten[growing_emission] q K "+i+" ad"));
    ck("growing exact output binding "+i,g.includes("have out"+i+" : nextColumns q K "+i+"="+[1,10,15,5,17,17][i]));
  }
  const growDef=defBody(C,"OneTenFifteenFiveSeventeenSeventeenEarlierAt"),fixedDef=defBody(C,"FixedZeroSixHistoryAt");
  ck("growing full12 carries",(growDef.match(/carry \(columnSum e K\)/g)||[]).length===13);
  const grlow=[1,1,1,1,0,0],grfar=[1,1,0,0,1,1];
  for(let i=1;i<=6;i++){
    ck("growing predicate low "+i,growDef.includes("carry (columnSum e K) "+i+"="+grlow[i-1]));
    ck("growing predicate far "+i,growDef.includes("carry (columnSum e K) (K-"+i+")="+grfar[i-1]));
  }
  const rows=[
    ["twelve_six_fixed_nongrowing","u",1,[12,6,6,13,5,6],[6,3,3,6,12,12],[0,0,0,0,1,1],[0,0,0,1,1,1]],
    ["six_three_fixed_nongrowing","v",2,[6,3,3,6,12,12],[3,1,11,12,15,15],[0,0,1,1,1,1],[0,1,1,1,1,1]],
    ["three_one_fixed_nongrowing","w",3,[3,1,11,12,15,15],[1,10,15,5,17,17],[0,1,1,0,1,1],[1,1,0,1,1,0]]
  ];
  for(const [n,w,clock,ys,xs,ls,hs]of rows){
    const d=D(C,n);ck("NG actual clock "+n,d.includes("actual_width_five_three t n d")&&d.includes("ZeroGapASecondActual.previous_columns t n d (by omega) can"));
    ck("NG width equality before indices "+n,d.indexOf("subst K")>=0&&d.indexOf("subst K")<d.indexOf("have cell0"));
    ck("NG typed complete row "+n,d.includes("NongrowingSixAt t n d ["+xs.join(",")+"] ["+ls.join(",")+"] ["+hs.join(",")+"]"));
    ck("NG mode source "+n,n.startsWith("twelve")?d.includes("forward_head_gt_ten_nongrowing q K ad"):d.includes("reuse1266135P0[low_second_nongrowing]\n    q K "+ys[0]+" "+ys[1]+" ad"));
    ck("same canonical history clock "+n,fixedDef.includes("Canonical (orbit 196 (t-"+clock+")) "+w+" n"));
    for(let i=0;i<6;i++){
      const lo=i?ls[i-1]:0,hi=i?hs[i-1]:0,x=xs[i],a=ls[i],b=hs[i],y=ys[i];
      ck("NG output "+n+" "+i,d.includes("have out"+i+" : nextColumns q K "+i+"="+y));
      ck("NG cell binding "+n+" "+i,d.includes("ng_cell] q n "+i+" "+lo+" "+hi+" "+y+" ad"));
      ck("old inverse range "+n+" "+i,y>=1&&y<=17&&y!==9&&lo<2);
      ck("original low equation "+n+" "+i,a===Math.floor((x+lo)/10));
      ck("original reverse equation "+n+" "+i,hi===Math.floor((x+b)/10));
      ck("original balance equation "+n+" "+i,y+10*(a+hi)===2*x+lo+b);
      ck("exact source equality "+n+" "+i,d.includes("change q "+i+"="+x+" at q"+i));
      ck("exact physical low "+n+" "+i,d.includes("change carry q "+(i+1)+"="+a+" at low"+(i+1)));
      ck("exact physical far "+n+" "+i,d.includes("change carry q (n-"+(i+1)+")="+b+" at far"+(i+1)));
      ck("retained history low "+n+" "+i,fixedDef.includes("carry (columnSum "+w+" n) "+(i+1)+"="+a));
      ck("retained history far "+n+" "+i,fixedDef.includes("carry (columnSum "+w+" n) (n-"+(i+1)+")="+b));
    }
    ck("same full witness constructor "+n,d.includes("⟨e,canE,ad,next,maps,zero,sourceSix,\n    low1,low2,low3,low4,low5,low6,far1,far2,far3,far4,far5,far6⟩"));
  }
  ck("fixed predicate retains all36 NG carries",(fixedDef.match(/carry \(columnSum [uvw] n\)/g)||[]).length===39);
  ck("exact NG map joins",fixedDef.includes("=columnSum d n i")&&fixedDef.includes("=columnSum u n i")&&fixedDef.includes("=columnSum v n i"));
  const comb=D(C,"actual_fixed_zero_six_history");
  ck("three same-row calls",comb.includes("twelve_six_fixed_nongrowing t n d room can head")&&comb.includes("six_three_fixed_nongrowing (t-1) n u room canU headU")&&comb.includes("three_one_fixed_nongrowing (t-2) n v room canV' headV"));
  ck("two exact truncated clock equalities",comb.includes("(t-1)-1=t-2")&&comb.includes("(t-2)-1=t-3"));
  ck("oldest SAME w growing call",comb.includes("actual_one_ten_fifteen_five_seventeen_seventeen_earlier\n    (t-3) n w room canW' headW"));
  for(let t=0;t<=8;t++)ck("clock arithmetic sample "+t,Math.max(0,Math.max(0,t-1)-1)===Math.max(0,t-2)&&Math.max(0,Math.max(0,t-2)-1)===Math.max(0,t-3));
  const upper=[];for(let x=0;x<=18;x++)for(let z=0;z<2;z++)for(let w=0;w<2;w++)
    if(z===Math.floor((x+w)/10)&&17===x%10+(7+z)%10)upper.push({x,z,w});
  ck("independent NEW upper-seven scalar",eq(upper,[{x:9,z:1,w:1}]));
  const authorLocal=JSON.parse(I.author.local_result.body);
  ck("saved author arithmetic has no occurrence claim",authorLocal.failed===0&&authorLocal.checked===8&&authorLocal.qualification.includes("not established"));
  for(let i=0;i<3;i++)ck("saved author profile matches exact new binding "+i,eq(authorLocal.cases[i].target,rows[i][4])&&eq(authorLocal.cases[i].low,rows[i][5])&&eq(authorLocal.cases[i].far,rows[i][6]));
  ck("no source execution in this peer",I.scope.native===0&&I.scope.provider_replays===0&&I.scope.old_graph_recomputations===0&&I.scope.object_acquisitions===0);
  return {schema:"p196-fixed-r0-independent-source-api-peer-result-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_NATIVE_PENDING":"PEER_CHECK_FAILED",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,new_upper_seven_scalar:upper,native:0,provider_replays:0,old_graph_recomputations:0};
};
