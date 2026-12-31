function reviewSelected514Ten(I,H,D) {
  const checks=[];
  const check=(id,ok,detail)=>{checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=s=>s.replace(/\s+/g," ").trim();
  const pinEq=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  const artifact=(id,x)=>check("identity:"+id,pinEq(H.pin(x.body),x.pin));
  const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  const queries=s=>[...s.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  const short=s=>s.split(".").at(-1);
  const declarationParts=(s,name)=>{
    const decl=D(s,name);
    const m=/^(?:(?:private|protected|noncomputable)\s+)?(?:def|theorem|abbrev)\s+\S+\s*/.exec(decl);
    if(!m)throw Error("unrecognized declaration "+name);
    const rest=decl.slice(m[0].length), at=rest.indexOf(":=");
    if(at<0)throw Error("missing assignment "+name);
    return {header:rest.slice(0,at).trim(),body:rest.slice(at+2).trim(),decl};
  };
  const plans=Object.fromEntries(Object.entries(I.selected).map(([k,v])=>[k,JSON.parse(v.plan.body)]));
  const base=JSON.parse(I.original124_plan.body);
  const rows=p=>({...p.providers,...p.pending_providers,...Object.fromEntries(p.targets.map(t=>[t.module,t]))});
  for(const [tag,m] of Object.entries(I.selected)) {
    for(const part of ["source","full","imported","plan"])artifact(tag+":"+part,m[part]);
    const cs=I.contracts[tag].public, source=m.source.body, full=m.full.body;
    check("closed-elaboration-options:"+tag,source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
    check("no-proof-placeholder:"+tag,!/\b(?:sorry|admit|native_decide|unsafe)\b|\baxiom\s+[A-Za-z_]/.test(source));
    check("audit-imports:"+tag,eq(imports(full),[m.module])&&eq(imports(m.imported.body),[m.module]));
    const expected=[];
    for(const c of cs) {
      const name=c.name||c.endpoint, parts=declarationParts(source,short(name));
      check("complete-header:"+name,norm(parts.header)===norm(c.header||c.type));
      if(c.kind==="definition") {
        check("complete-predicate:"+name,norm(parts.body)===norm(c.body));
        check("literal-predicate-audit:"+name,norm(full).includes(norm(name+" "+c.arguments+" = (\n"+parts.body+"\n) := rfl")));
      } else {
        check("literal-full-type:"+name,norm(full).includes(norm("example "+parts.header+" :=")));
        const args=c.arguments||(tag==="parent"?"t n v d room high can head":null);
        check("full-type-application:"+name,!!args&&norm(full).includes(norm(name+" "+args)));
      }
      expected.push(name);
    }
    const ordered=tag==="parent"?expected:[expected[1],expected[0]];
    const actual=[queries(source).length,0,queries(m.imported.body).length,queries(full).length];
    check("query-counts:"+tag,eq(actual,I.contracts[tag].queries),actual);
    check("query-names:"+tag,eq(queries(m.imported.body),ordered)&&eq(queries(full),ordered)&&(tag==="parent"?queries(source).length===0:eq(queries(source),ordered)));
    check("audit-example-count:"+tag,(full.match(/^example\b/gm)||[]).length===cs.length);
    const r=rows(plans[tag])[m.module];
    check("selected-source-audit-pins:"+tag,pinEq(r.source,m.source.pin)&&pinEq(r.audit,m.full.pin)&&pinEq(r.imported_audit,m.imported.pin));
    check("selected-source-imports:"+tag,eq(imports(source),r.imports));
    check("source-only-object:"+tag,r.object===null&&/UNCOMPILED|PENDING|SOURCE_ONLY/i.test(r.status));
  }
  for(const [tag,p] of Object.entries(plans)) {
    const rr=rows(p), names=Object.keys(rr), order=p.topological_order, pos=Object.fromEntries(order.map((x,i)=>[x,i]));
    check("graph-node-set:"+tag,eq(names.slice().sort(),Object.keys(p.graph).sort())&&names.length===p.node_count);
    check("topological-permutation:"+tag,new Set(order).size===names.length&&eq(order.slice().sort(),names.slice().sort()));
    let projects=0,standards=0;
    for(const name of names) {
      const deps=p.graph[name], declared=rr[name].imports;
      check("project-import-projection:"+tag+":"+name,eq(deps.filter(x=>x.startsWith("P196.")).slice().sort(),declared.filter(x=>x.startsWith("P196.")).slice().sort()));
      let valid=true;
      for(const dep of deps) {
        if(dep.startsWith("P196.")){projects++;valid&&=Object.hasOwn(rr,dep)&&pos[dep]<pos[name];}
        else {standards++;valid&&=p.standard_roots.includes(dep);}
      }
      check("closed-acyclic-imports:"+tag+":"+name,valid);
    }
    check("graph-edge-count:"+tag,projects===p.project_import_edges,{project:projects,standard:standards,total:projects+standards});
    check("no-native-credit:"+tag,p.native_actions===0&&(p.provider_replays===0||p.provider_replays===undefined));
    if(p.minimal_target_closures)for(const [target,claimed] of Object.entries(p.minimal_target_closures)){
      const seen=new Set(),visit=x=>{if(seen.has(x))return;seen.add(x);for(const y of p.graph[x])if(y.startsWith("P196."))visit(y);};visit(target);
      const edges=[...seen].reduce((a,x)=>a+p.graph[x].filter(y=>y.startsWith("P196.")).length,0);
      check("minimal-closure:"+tag+":"+target,seen.size===claimed.node_count&&edges===claimed.project_import_edges&&eq([...seen].sort(),claimed.nodes.slice().sort()));
    }
  }
  artifact("original124-plan",I.original124_plan);
  check("base124-count",Object.keys(base.providers).length===124);
  for(const [name,row] of Object.entries(plans.core.providers))
    check("whole-original124-row:"+name,eq(row,base.providers[name])&&eq(row,plans.parent.providers[name]));
  for(const [name,row] of Object.entries(plans.thin.providers))
    check("whole-parent127-row:"+name,eq(row,plans.parent.providers[name]));
  const prior={...plans.parent.pending_providers,...Object.fromEntries(plans.parent.targets.map(x=>[x.module,x]))};
  for(const [name,row] of Object.entries(plans.thin.pending_providers))
    check("whole-pending-parent-row:"+name,eq(row,prior[name]));
  check("exact-scope-counts",eq(
    Object.values(plans).map(p=>[Object.keys(p.providers).length,Object.keys(p.pending_providers).length,p.targets.length,p.node_count,p.project_import_edges]),
    [[127,3,1,131,201],[124,0,1,125,194],[127,4,2,133,205]]));
  check("core-target-shared",eq(plans.core.targets[0],plans.thin.targets[0]));
  const combinedRows=rows(plans.thin);
  for(const item of I.api_sources){
    artifact("api:"+item.module,item.source);
    const row=combinedRows[item.module];
    check("api-selected-row:"+item.module,!!row&&pinEq(row.source,item.source.pin));
    check("api-source-imports:"+item.module,eq(imports(item.source.body),row.imports));
    for(const decl of item.declarations)
      check("whole-defining-api:"+item.module+"."+decl.name,D(item.source.body,decl.name)===decl.text);
  }
  artifact("transitive-pending-source",I.transitive_pending_source.source);
  check("transitive-pending-source-pin",pinEq(combinedRows[I.transitive_pending_source.module].source,I.transitive_pending_source.source.pin));
  check("transitive-pending-source-imports",eq(imports(I.transitive_pending_source.source.body),combinedRows[I.transitive_pending_source.module].imports));
  const S=I.selected, core=S.core.source.body, thin=S.thin.source.body, parent=S.parent.source.body;
  const apiAliases=[
    [core,"reuse141810Ten","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn",["NgCell","ng_cell","ng_old_inverse"]],
    [parent,"reuse514HighBase","P196.Direct196Overflow.BFiveNineTenFifteenFourSixth","Direct196Overflow.BFiveNineTenFifteenFourSixth",["previous_context","ng_step","growing_first"]],
    [parent,"reuse514HighTen","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn",["growing_emission"]],
    [parent,"reuse514HighPrevious","P196.Direct196Overflow.BFiveFourteenTenFiveFourSixth","Direct196Overflow.BFiveFourteenTenFiveFourSixth",["first_two_growing_columns"]]
  ];
  for(const [s,alias,module,space,names] of apiAliases) {
    const marker='macro "'+alias+'["', a=s.indexOf(marker), b=s.indexOf("\nprivate theorem",a), block=s.slice(a,b);
    check("private-alias-namespace:"+alias,a>=0&&block.includes("let supplier := "+String.fromCharCode(96)+module)&&block.includes("let space := "+String.fromCharCode(96)+space)&&block.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
    for(const name of names)check("private-alias-use:"+alias+":"+name,s.includes(alias+"["+name+"]"));
  }
  const fragments={
    "parent-actual-source-clock":"Canonical (orbit 196 (t-1)) e K",
    "parent-width-six-collision":"rw [show n-1-1=4 by omega,d1,d4] at reflected",
    "parent-ng-rejection-same-row":"(t-1) n e room canE prefix5",
    "parent-actual-first-balance":"(q 1) (carry q (K-1)) (carry q (K-2))",
    "parent-second-balance":"growing_actual_interior_balance q K 2 9 1 1 ad",
    "parent-third-balance":"q K 3 1 4 (carry q (K-2)) ad",
    "parent-equal-balance":"q K 4 4 (carry q (K-3)) ad",
    "parent-reverse-four":"show K-1-4=K-5 by omega,q4",
    "parent-reverse-five":"show K-1-5=K-6 by omega",
    "parent-upper-cut-same-six":"(t-1) K (carry q (K-3)) (q 5) e roomK (by omega) canE prefix6",
    "parent-upper-cut-same-five":"(t-1) K 9 e roomK canE prefix5",
    "parent-conditional-final-bit":"(c=0 → r=z)",
    "parent-actual-final-bits":"carry q (K-5),carry q (K-6),canE,ad,roomK,width,next,maps,one",
    "parent-local-q-bound":"have bound5 : q 5≤18 := ad.2.2.1 5 (by omega)"
  };
  for(const [id,text] of Object.entries(fragments))check(id,norm(parent).includes(norm(text)));
  const coreFragments={
    "core-actual-clock":"actual_width_five_three t n d (by omega) can",
    "core-actual-predecessor":"ZeroGapASecondActual.previous_columns t n d (by omega) can",
    "core-forced-mode":"forward_head_gt_ten_nongrowing q K ad (by omega)",
    "core-same-width":"have width : K=n := by simpa [nextWidth,zero] using next",
    "core-same-substitution":"subst K",
    "core-second-cell":"reuse141810Ten[ng_cell] q n 1 0 0 18 ad",
    "core-fourth-cell":"reuse141810Ten[ng_cell] q n 3 0 0 (4+9*a) ad",
    "core-fifth-cell":"reuse141810Ten[ng_cell] q n 4 0 a 0 ad",
    "core-sixth-cell":"reuse141810Ten[ng_cell] q n 5 a 0 9 ad",
    "core-constructor":"exact ⟨e,canE,ad,next,maps,zero,carry q 6,cbit,ca,sourceHead, low1,low2,low3,low4,low5,rfl,far1,far2,far3,far4,far5,far6⟩"
  };
  for(const [id,text] of Object.entries(coreFragments))check(id,norm(core).includes(norm(text)));
  check("thin-one-parent-call",(thin.match(/actual_five_fourteen_ten_five_four_high_sixth_history\s+t n 10/g)||[]).length===1);
  check("thin-one-core-call",(thin.match(/actual_fourteen_eighteen_ten_zero_fifth_nine_earlier\s+\(t-1\) K a e roomK abit canE selectedSix/g)||[]).length===1);
  check("thin-same-source-constructor",norm(thin).includes(norm("exact ⟨e,K,a,canE,ad,roomK,width,next,maps,one,abit,selectedSix,")));
  check("thin-r-follows-correlation",norm(thin).includes(norm("have h := correlation c0")));
  check("thin-complete-parent-destructuring",norm(thin).includes(norm("⟨_upper,e,K,a,b,c,z,r,canE,ad,roomK,width,next,maps,one, abit,bbit,cbit,zbit,rbit,ba,bc,cz,sourceSix,value,correlation, low1,low2,low3,low4,low5,low6,far1,far2,far3,far4,far5,far6⟩")));
  for(const [tag,width,low,far] of [
    ["parent","K",["1","1","1","a","b","c"],["1","1","a","b","z","r"]],
    ["core","n",["0","0","0","0","a","c"],["0","0","0","a","0","1-a"]],
    ["thin","K",["1","1","1","a","0","0"],["1","1","a","0","1","1"]]
  ]){
    const spec=I.contracts[tag].public.find(x=>x.kind==="definition");
    const text=spec?spec.body:I.contracts[tag].public[0].type;
    for(let i=1;i<=6;i++){
      check("low-port:"+tag+":"+i,norm(text).includes(norm("carry (columnSum e "+width+") "+i+"="+low[i-1])));
      check("far-port:"+tag+":"+i,norm(text).includes(norm("carry (columnSum e "+width+") ("+width+"-"+i+")="+far[i-1])));
    }
  }
  artifact("original-thin-audit",I.original_audit);
  artifact("original-combined-plan",I.original_combined_plan);
  artifact("finding",I.finding);
  const fix="open _root_.Direct196Overflow.BFourteenEighteenTenZeroFifthNineHistory\n";
  check("audit-fix-one-line-inverse",S.thin.full.body.split(fix).length===2&&S.thin.full.body.replace(fix,"")===I.original_audit.body);
  const oldPlan=JSON.parse(I.original_combined_plan.body);
  oldPlan.targets[1].audit=plans.thin.targets[1].audit;
  check("audit-fix-only-plan-pin",eq(oldPlan,plans.thin));
  check("audit-finding-not-source-failure",JSON.parse(I.finding.body).native_failure===false&&JSON.parse(I.finding.body).source_changes===0);
  // New small nongrowing cells are evaluated directly from original decimal
  // emissions and both carry recurrences, rather than the supplier NgCell formula.
  const cells=(lo,hi,y)=>{
    const r=[];
    for(let x=0;x<=18;x++)for(let back=0;back<2;back++){
      const next=Math.floor((x+lo)/10);
      if(Math.floor((x+back)/10)===hi&&(x+lo)%10+(x+back)%10===y)r.push({x,next,back});
    }
    return r;
  };
  const e18=cells(0,0,18);
  check("new-eighteen-cell",eq(e18,[{x:9,next:0,back:0}]));
  const zeros=[],nines=[];
  for(let a=0;a<2;a++){
    for(const v of cells(0,a,0))zeros.push({a,...v});
    for(const v of cells(a,0,9))nines.push({a,...v});
  }
  check("new-zero-cell",zeros.length===2&&zeros.every(x=>x.x===10*x.a&&x.next===x.a&&x.back===0));
  check("new-neutral-nine-cell",nines.length===3&&nines.every(x=>x.next<=x.a&&x.x===4+5*x.next&&x.back===1-x.a));
  const coupled=[];
  for(let a=0;a<2;a++)for(let c=0;c<=a;c++){
    const x=[7,9,5,2+4*a,10*a,4+5*c],
      lo=[0,0,0,0,0,a,c],far=[0,0,0,0,a,0,1-a],expected=[14,18,10,4+9*a,0,9];
    const emitted=x.map((v,i)=>(v+lo[i])%10+(v+far[i+1])%10);
    check("new-six-cell-profile:"+a+":"+c,eq(emitted,expected)&&x.every((v,i)=>Math.floor((v+lo[i])/10)===lo[i+1]&&Math.floor((v+far[i+1])/10)===far[i]));
    coupled.push({a,c,source:x,ordinary:lo.slice(1),reflected:far.slice(1),emitted});
  }
  artifact("saved-high-profiles",I.parent_author.saved_scalar);
  const saved=JSON.parse(I.parent_author.saved_scalar.body).profiles;
  check("saved-high-profile-count",saved.length===6);
  for(const [i,p] of saved.entries()){
    const {x,b,z,r,v}=p,c=x===9?0:x===18?1:-1;
    check("saved-high-profile-raw-equations:"+i,x<=18&&b<2&&z<2&&r<2&&b<=z&&z===Math.floor((x+r)/10)&&v===(x+b)%10+(9*b+z)%10&&v>=9&&v<=10);
    check("saved-high-profile-conclusion:"+i,c>=0&&b<=c&&c<=z&&Math.floor((x+b)/10)===c&&v===9+(1-c)*z&&(c!==0||r===z));
  }
  const ten=saved.filter(x=>x.v===10);
  check("selected-ten-profile",eq(ten,[{x:9,b:0,z:1,r:1,v:10}]));
  check("parent-final-bit-remains-free",saved.some(x=>x.x===18&&x.r!==x.z));
  for(const [name,x] of Object.entries(I.parent_author))if(x&&typeof x==="object"&&typeof x.body==="string")artifact("parent-author:"+name,x);
  artifact("new-author-map",I.current_author_map);
  artifact("hash-utility",I.utilities.hash);artifact("declaration-utility",I.utilities.declaration);
  check("actions-remain-zero",Object.values(I.limits).every(x=>x===0));
  const failed=checks.filter(x=>!x.pass);
  return {
    schema:"p196-selected514ten-independent-whole-source-api-results-v1",
    status:failed.length?"REVIEW_CHECK_FAILURE":"PASS_SOURCE_API_PEER_RESOLVED_AUDIT_ONLY_FINDING_SOURCE_ONLY_UNCOMPILED",
    passed:checks.length-failed.length,failed:failed.length,checks,
    independent_new_cells:{eighteen:e18,zero:zeros,nine:nines,coupled},
    reused_high_sixth_profiles:saved,
    qualifications:[
      "The saved six high-sixth profiles were validated individually, not re-enumerated. Completeness was checked by reading the full private proof.",
      "The three new small cell checks use original ordinary/reflected decimal equations. They are necessary local profiles, not actual-orbit occurrence claims.",
      "All graph arithmetic is source dependency metadata only; no accepted finite-state graph, supplier proof, object or native executable was rerun.",
      "514TEN-AUDIT-01 is a static audit name-resolution finding. Its exact one-line successor preserves every source and public type.",
      "Standard roots are reported separately from project-dependency counts."
    ],
    lean_invocations:0,provider_replays:0,object_acquisitions:0,ref_changes:0
  };
}
