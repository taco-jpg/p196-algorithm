function run(I) {
  const H=new Function(I.utilities.hash.body)(), D=new Function("return "+I.utilities.declaration.body)();
  const checks=[], check=(id,v,detail)=>checks.push({id,passed:Boolean(v),...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const exact=(id,x)=>{const p=H.pin(x.body),q=x.pin;check(id,p.git_blob===(q.git_blob||q.blob)&&p.sha256===q.sha256&&p.bytes===q.bytes);};
  const imports=s=>[...s.matchAll(/^import ([^\s]+)$/gm)].map(x=>x[1]);
  const names=(s,k)=>[...s.matchAll(new RegExp("^"+k+" ([^\\s(]+)","gm"))].map(x=>x[1]);
  const queries=s=>[...s.matchAll(/^#print axioms ([^\s]+)$/gm)].map(x=>x[1]);
  for(const k of ["hash","declaration"])exact("utility."+k,I.utilities[k]);
  for(const k of ["contracts","fixtures","predicate_inverse"])exact("input."+k,I[k]);
  for(const k of ["provider_union","parent_plan","parent_peer_map","parent_peer_report"])exact("inherited."+k,I.inherited[k]);
  const C=JSON.parse(I.contracts.body), U=JSON.parse(I.inherited.provider_union.body), old=JSON.parse(I.inherited.parent_plan.body), oldPending={...old.pending_providers};
  for(const t of old.targets)oldPending[t.module]=t;
  const sourceMap={};
  for(const k of ["parent_first_port","parent_fourth_core","parent_fourth_consumer"]){const m=I.inherited[k];sourceMap[m.module]=m;for(const f of ["source","full","imported"])exact(k+"."+f,m[f]);}
  for(let i=0;i<I.selected.length;i++){
    const m=I.selected[i],ns=m.module.replace(/^P196\./,"");sourceMap[m.module]=m;
    for(const f of ["source","full","imported"])exact("selected."+i+"."+f,m[f]);
    check("contract.selected."+i,eq(m.contracts,C.modules[i].contracts));
    const ts=m.contracts.filter(x=>x.kind==="theorem"),ds=m.contracts.filter(x=>x.kind==="definition");
    check("public.names."+i,eq(names(m.source.body,"theorem"),ts.map(x=>x.name.slice(ns.length+1))));
    check("definition.names."+i,eq(names(m.source.body,"def"),ds.map(x=>x.name.slice(ns.length+1))));
    for(const c of m.contracts){const n=c.name.slice(ns.length+1),d=D(m.source.body,n),j=d.indexOf(":="),h=d.slice((c.kind==="theorem"?"theorem ":"def ").length+n.length,j).trim();
      check("contract.header."+c.name,h===c.header);
      if(c.kind==="theorem")check("audit.header."+c.name,m.full.body.includes("example\n    "+h+"\n    :="));
      else {const b=d.slice(j+2).trim();check("contract.body."+c.name,b===c.body);check("audit.body."+c.name,m.full.body.includes("("+b+") := rfl"));check("audit.no_private_contamination."+c.name,!/\b(?:private theorem|private def|#print)\b/.test(b));}
    }
    const expected=[...ts,...ds].map(x=>x.name),norm=s=>queries(s).map(x=>x.includes(".")?x:ns+"."+x);
    check("queries.source."+i,eq(norm(m.source.body),expected));check("queries.full."+i,eq(norm(m.full.body),expected));check("queries.imported."+i,eq(queries(m.imported.body),expected));check("queries.count."+i,eq(m.stage_query_counts,[expected.length,0,expected.length,expected.length]));
    check("source.no_unproved_marker."+i,!/\b(?:sorry|admit|native_decide|axiom)\b/.test(m.source.body.replace(/^#print axioms.*$/gm,"")));
    check("source.no_known_bad_tactic."+i,!/\bby_contra\b|(?:have|let)\s+prefix\b/.test(m.source.body));
    check("source.options."+i,m.source.body.includes("set_option autoImplicit false")&&m.source.body.includes("set_option Elab.async false"));
  }
  const core=I.selected[0],thin=I.selected[1];
  const expectedCore=["(t n v : Nat) (d : Nat → Nat) (room : 6≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 5=[5,12,15,13,v]) :\n    v≤15","(t n v : Nat) (d : Nat → Nat) (room : 5≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 5=[11,5,12,8,v]) :\n    v≤12"];
  for(let i=0;i<2;i++)check("public.mathematical_claim."+i,core.contracts[i].header===expectedCore[i]);
  const required=[
    ["accepted.same_growing_parent","reuse115128Tiny[actual_five_twelve_ten_plus_growing_predecessor]"],
    ["balance.5.7","growing_source_balance 5 7 1"],["balance.7.8","growing_source_balance 7 8 z"],["balance.8.5","growing_source_balance 8 5 w"],
    ["normalize.1","rw [aLow,aForm] at tail1"],["normalize.2","rw [bLow,bForm] at tail2"],["normalize.3","rw [cLow,cForm] at tail3"],
    ["existing.upper_bound","(growing_output_bounds 5 x v d y hx hy reverse4 emission4).2"],
    ["source.width5","growing_prefix_frame 5 [12,15,13,v] q K ad (by change 5≤K; omega) one image"],
    ["current.width5.case","by_cases short : n=5"],["current.width5.reflection","ownAd.2.2.2.1 1"],["current.width5.index","index : n-1-1=3"],
    ["same.NG.mode","forward_head_gt_ten_nongrowing q K ad (by omega)"],["same.source.bound","(t-1) K (q 4) e roomK canE sourceFive"],
    ["final.NG.cell","ng_cell] q K 4 1 1 v"],["final.low.one","have low5one : carry q 5=1 := by omega"]
  ];
  for(const[id,s]of required)check("source."+id,core.source.body.includes(s));
  for(const[i,v]of[[0,5],[1,12],[2,15],[3,13]])check("source.NG.first4."+i,core.source.body.includes("change q "+i+"="+v+" at q"+i));
  check("source.no_final_inverse_exception",!core.source.body.includes("ng_old_inverse]\n    (q 4)"));
  for(const[alias,module,ns]of[["Tiny","P196.Actual196FourteenETinyFifthObstruction","Actual196FourteenETinyFifthObstruction"],["Ten","P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"]])check("private.exact_namespace."+alias,core.source.body.includes("let supplier := "+String.fromCharCode(96)+module)&&core.source.body.includes("let space := "+String.fromCharCode(96)+ns));
  const V=JSON.parse(I.predicate_inverse.body),nd=D(thin.source.body,V.new_name),od=D(I.inherited.parent_fourth_consumer.source.body,V.old_name);
  check("inverse.old_source",eq(V.old_source,I.inherited.parent_fourth_consumer.source.pin));check("inverse.new_source",eq(V.new_source,thin.source.pin));
  check("inverse.old_body",od===V.old_definition);check("inverse.new_body",nd.trim()===V.new_definition.trim());
  check("inverse.whole_parent",nd.trim().replace(V.new_name,V.old_name).replace("\n    "+V.new_conjunct,"")===od.trim());
  for(const[id,s]of[["new_cut","∧ (B=8 → b=1 → r=0 → C+9*s≤12)"],["same_row","(t-1) K (C+9*s) e (by omega) canE bounded"],["old_cut","∧ (B=6 → b=0 → r=1)"],["terminal","SevenColumn.carry (C+9*s) f=s"],["free_far5","carry (columnSum e K) (K-5)=f"]])check("thin."+id,thin.source.body.includes(s));
  const oc=D(I.inherited.parent_fourth_consumer.source.body,"previous_two_seven_eight_selected_fourth"),oh=oc.slice("theorem previous_two_seven_eight_selected_fourth".length,oc.indexOf(":=")).trim();
  check("thin.original_public_hypotheses",thin.contracts[2].header===oh.replace("TwoSevenEightSelectedFourthCutAt","TwoSevenEightSelectedFifthCutAt"));
  for(const[key,pf]of Object.entries(I.plans)){
    exact("plan."+key+".pin",pf);const p=JSON.parse(pf.body),target=Object.fromEntries(p.targets.map(x=>[x.module,x])),rows={...p.providers,...p.pending_providers,...target};
    check("plan."+key+".counts",eq([p.provider_count,p.pending_provider_count,p.target_count,p.node_count,p.project_import_edges],key==="standalone"?[138,0,1,139,210]:[141,3,2,146,224]));
    check("plan."+key+".keys",eq(Object.keys(rows).sort(),Object.keys(p.graph).sort()));
    for(const[n,r]of Object.entries(p.providers)){check("plan."+key+".literal."+n,eq(r,U.providers[n]));check("plan."+key+".imports."+n,eq(r.imports,p.graph[n]));}
    for(const[n,r]of Object.entries(p.pending_providers)){check("plan."+key+".pending_literal."+n,eq(r,oldPending[n]));check("plan."+key+".pending_status."+n,r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null);}
    for(const t of p.targets){const m=sourceMap[t.module];check("plan."+key+".target_pin."+t.module,eq(t.source,m.source.pin)&&eq(t.audit,m.full.pin)&&eq(t.imported_audit,m.imported.pin));check("plan."+key+".target_imports."+t.module,eq(t.imports,imports(m.source.body)));check("plan."+key+".target_status."+t.module,t.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);}
    check("plan."+key+".topology_keys",eq([...p.topological_order].sort(),Object.keys(rows).sort()));const pos=Object.fromEntries(p.topological_order.map((n,i)=>[n,i]));let edges=0;
    for(const[n,ds]of Object.entries(p.graph))for(const d of ds){if(d==="Lean"||d==="Std")continue;edges++;check("plan."+key+".edge."+n+"->"+d,d in rows&&pos[d]<pos[n]);}
    check("plan."+key+".edges",edges===p.project_import_edges);
    const walk=roots=>{const s=new Set();const f=n=>{if(n==="Lean"||n==="Std"||s.has(n))return;s.add(n);p.graph[n].forEach(f);};roots.forEach(f);return s;};
    check("plan."+key+".no_unused",walk(p.targets.map(x=>x.module)).size===p.node_count);
    for(const t of p.targets){const s=walk([t.module]),c=p.minimal_target_closures[t.module];check("plan."+key+".minimal."+t.module,eq([...s].sort(),c.nodes)&&s.size===c.node_count);}
  }
  for(const a of I.apis){exact("api.source."+a.module,a.source);const p=a.source.pin,r=U.providers[a.module].source;check("api.original_pair."+a.module,p.bytes===r.bytes&&p.sha256===r.sha256&&(p.git_blob||p.blob)===(r.git_blob||r.blob));for(const d of a.declarations)check("api.declaration."+a.module+"."+d.name,D(a.source.body,d.name)===d.text);}
  const F=JSON.parse(I.fixtures.body);
  for(const kind of["growing","nongrowing"])for(let j=0;j<F[kind].length;j++){const f=F[kind][j],n=f.source.length;check("fixture."+kind+"."+j+".shape",f.low.length===n+1&&f.far.length===n+1&&f.output.length===n);check("fixture."+kind+"."+j+".mode",f.low[0]===0&&f.far[0]===(kind==="growing"?1:0));for(let i=0;i<n;i++){const x=f.source[i],lo=f.low[i],b=f.far[i+1];check("fixture."+kind+"."+j+".low."+i,Math.floor((x+lo)/10)===f.low[i+1]);check("fixture."+kind+"."+j+".far."+i,Math.floor((x+b)/10)===f.far[i]);const y=kind==="nongrowing"?(x+lo)%10+(x+b)%10:(i===0?1+x%10:(x+lo)%10+(f.source[i-1]+f.far[i])%10);check("fixture."+kind+"."+j+".emission."+i,y===f.output[i]);}}
  const rows=[];for(let x=0;x<=15;x++)for(let f=0;f<2;f++){if(Math.floor((x+f)/10)!==1)continue;const a=Math.floor((x+1)/10),v=(x+1)%10+(x+f)%10;rows.push({source:x,far:f,low_next:a,output:v});check("new_final_cell."+x+"."+f,a===1&&v<=12&&v+10*(a+1)===2*x+1+f);}
  check("new_final_cell.count",rows.length===13);check("new_final_cell.neutral9",rows.some(x=>x.source===14&&x.far===0&&x.output===9));check("new_final_cell.wrapped0",rows.some(x=>x.source===9&&x.far===1&&x.output===0));check("new_final_cell.upper12",rows.some(x=>x.output===12));
  for(const c of[6,8]){check("selected_C."+c+".s1_conflict",c+9>12);check("selected_C."+c+".s0_retained",c<=12);}
  check("discarded_shortcut",F.nongrowing[3].source[2]===16&&F.nongrowing[3].source[2]>6);check("operations.zero",Object.values(I.operations).every(x=>x===0));
  return{schema:"p196.first-port-b8-fifth-cut.executed-source-checks.v1",status:checks.every(x=>x.passed)?"PASS_SOURCE_CHECKS_KERNEL_NOT_RUN":"FAIL_SOURCE_CHECKS",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,new_final_cell_rows:rows,qualification:"Text/full-contract/literal-dependency joins and new local coefficient checks only. No Lean/kernel/native action, provider replay, prior inverse enumeration or actual-occurrence inference."};
}
