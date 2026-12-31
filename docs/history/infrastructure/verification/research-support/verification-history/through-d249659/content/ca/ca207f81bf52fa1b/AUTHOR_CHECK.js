function check(I) {
  const H=new Function(I.utilities.hash.body)();
  const D=new Function("return "+I.utilities.declaration.body)();
  const C=[],need=(id,b,detail)=>C.push({id,pass:!!b,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=s=>s.replace(/\s+/g,"");
  const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
  const header=(s,n)=>{const d=D(s,n);return d.slice(0,d.indexOf(":=")).replace(new RegExp("^theorem\\s+"+n+"\\b"),"").trim();};
  const prints=(s,ns)=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1].includes(".")?m[1]:ns+"."+m[1]);
  const docs=[["plan",I.plan],["core_plan",I.core_plan],["contracts",I.contracts],["old_union",I.old148_union],["ZeroQ_authority",I.ZeroQ_qualification],["inverse",I.inverse],["fixtures",I.fixtures],["prior_art_headers",I.prior_art_header_inventory]];
  for(const [k,v] of Object.entries(I.old_first_port))docs.push(["old_first_port."+k,v]);
  for(const [k,v] of Object.entries(I.utilities))docs.push(["utility."+k,v]);
  for(const [k,m] of Object.entries(I.selected))for(const p of ["source","full","imported"])docs.push([k+"."+p,m[p]]);
  for(const a of I.apis)docs.push(["api."+a.module,a.source]);
  for(const [id,f] of docs)need("pin."+id,eq(H.pin(f.body),f.pin));
  const union=JSON.parse(I.old148_union.body),originalPlan=JSON.parse(I.old_first_port.plan.body);
  const combined=JSON.parse(I.plan.body),standalone=JSON.parse(I.core_plan.body);
  for(const [label,p,expected] of [["combined",combined,[141,1,2,144,220]],["standalone",standalone,[141,0,1,142,214]]]){
    need(label+".counts",eq([p.provider_count,p.pending_provider_count,p.target_count,p.node_count,p.project_import_edges],expected));
    need(label+".source-only",p.status==="SOURCE_ONLY_UNCOMPILED"&&p.native_actions===0&&p.provider_replays===0&&p.object_acquisitions===0);
    for(const [m,r] of Object.entries(p.providers)){
      need(label+".literal-row."+m,eq(r,union.providers[m]));
      need(label+".project-edges."+m,eq(p.graph[m].filter(x=>x.startsWith("P196.")),r.imports.filter(x=>x.startsWith("P196."))));
    }
    const rows={...p.providers,...p.pending_providers,...Object.fromEntries(p.targets.map(t=>[t.module,t]))};
    need(label+".closed-node-domain",eq(Object.keys(rows).sort(),Object.keys(p.graph).sort()));
    const pos=Object.fromEntries(p.topological_order.map((m,i)=>[m,i]));
    need(label+".topological-domain",new Set(p.topological_order).size===p.node_count&&eq(Object.keys(pos).sort(),Object.keys(rows).sort()));
    let edges=0,ordered=true,closed=true;
    for(const [m,ds] of Object.entries(p.graph))for(const d of ds){
      if(d.startsWith("P196.")){edges++;if(!(d in rows))closed=false;if(!(pos[d]<pos[m]))ordered=false;}
      else if(!p.standard_roots.includes(d))closed=false;
    }
    need(label+".edge-count",edges===p.project_import_edges);
    need(label+".acyclic",ordered);
    need(label+".closed-imports",closed);
    const seen=new Set();function visit(m){if(seen.has(m)||!p.graph[m])return;seen.add(m);p.graph[m].forEach(visit);}p.targets.forEach(t=>visit(t.module));
    need(label+".minimal-union",seen.size===p.node_count);
    for(const t of p.targets){
      const m=Object.values(I.selected).find(m=>m.module===t.module);
      need(label+".target-source."+t.module,eq(t.source,m.source.pin)&&t.object===null&&t.status==="SOURCE_ONLY_UNCOMPILED");
      need(label+".target-audits."+t.module,eq(t.audit,m.full.pin)&&eq(t.imported_audit,m.imported.pin));
      need(label+".target-imports."+t.module,eq(t.imports,imports(m.source.body))&&eq(t.imports,p.graph[t.module]));
    }
  }
  const oldName="P196.Direct196Overflow.BTwoSevenEightSelectedFirstPort";
  need("pending.original-target-literal",eq(combined.pending_providers[oldName],originalPlan.targets.find(t=>t.module===oldName)));
  need("standalone.no-pending",Object.keys(standalone.pending_providers).length===0);
  for(const [key,m] of Object.entries(I.selected)){
    const names=m.contracts.filter(c=>c.kind==="theorem").map(c=>c.name),defs=m.contracts.filter(c=>c.kind==="definition");
    const all=[...names,...defs.map(d=>d.name)];
    need(key+".query-contract",eq(m.query_counts,[all.length,0,all.length,all.length]));
    need(key+".source-query",eq(prints(m.source.body,m.namespace),all));
    need(key+".full-query",eq(prints(m.full.body,m.namespace),all));
    need(key+".imported-query",eq(prints(m.imported.body,m.namespace),all));
    need(key+".audit-only-import",eq(imports(m.full.body),[m.module])&&eq(imports(m.imported.body),[m.module]));
    const examples=m.full.body.split(/^example\b/m).slice(1);
    need(key+".full-count",examples.length===all.length);
    names.forEach((n,j)=>{const short=n.split(".").pop(),a=header(m.source.body,short),b=examples[j].slice(0,examples[j].indexOf(":=")).trim();need(key+".full-type."+short,norm(a)===norm(b));need(key+".contract."+short,m.contracts.find(c=>c.name===n).header===a);});
    need(key+".no-placeholder",!/\b(?:sorry|admit)\b/.test(m.source.body)&&!/^axiom\s/m.test(m.source.body));
    need(key+".namespace",m.source.body.includes("namespace "+m.namespace)&&m.source.body.trim().endsWith("end "+m.namespace));
  }
  const inverse=JSON.parse(I.inverse.body),oldDef=D(I.old_first_port.source.body,"TwoSevenEightSelectedFiveAt").trim();
  const newDef=D(I.selected.thin.source.body,"TwoSevenEightSelectedFourthCutAt").trim();
  need("definition.old-exact",oldDef===inverse.old_definition);
  need("definition.new-exact",newDef===inverse.new_definition);
  need("definition.forward",oldDef.replace("TwoSevenEightSelectedFiveAt","TwoSevenEightSelectedFourthCutAt")+inverse.forward.append===newDef);
  need("definition.inverse",newDef.replace("TwoSevenEightSelectedFourthCutAt","TwoSevenEightSelectedFiveAt").replace(inverse.forward.append,"")===oldDef);
  const defBody=newDef.slice(newDef.indexOf(":=")+2).trim(),eqExample=I.selected.thin.full.body.split(/^example\b/m)[4];
  const mark="TwoSevenEightSelectedFourthCutAt t n B C d =",begin=eqExample.indexOf(mark),end=eqExample.indexOf(":= rfl"),rhs=eqExample.slice(begin+mark.length,end).trim();
  need("definition.full-literal",rhs.startsWith("(")&&rhs.endsWith(")")&&norm(rhs.slice(1,-1))===norm(defBody));
  const oldHeader=header(I.old_first_port.source.body,"previous_two_seven_eight_selected_five");
  const newHeader=header(I.selected.thin.source.body,"previous_two_seven_eight_selected_fourth");
  need("caller.only-result-refined",oldHeader.replaceAll("TwoSevenEightSelectedFiveAt","TwoSevenEightSelectedFourthCutAt")===newHeader);
  const core=I.selected.core.source.body,thin=I.selected.thin.source.body;
  need("lower.actual-caller",header(core,"actual_five_twelve_eleven_fourth_ge_three").includes("(room : 5≤n)")&&header(core,"actual_five_twelve_eleven_fourth_ge_three").endsWith("3≤v"));
  need("exclusion.actual-caller",header(core,"actual_eleven_five_three_six_impossible").includes("[11,5,3,6]")&&header(core,"actual_eleven_five_three_six_impossible").endsWith("False"));
  need("lower.both-modes",core.includes("by_cases zero : carry q K=0")&&core.includes("have one : carry q K=1"));
  need("lower.original-ng-terminal-reuse",core.includes("reuse11536ZeroQ[five_twelve_eleven_nongrowing_source] _ raw")&&core.includes("reuse11536ZeroQ[actual_two_sixteen_five_impossible]"));
  need("lower.same-source-terminal",core.includes("(t-1) K e (by omega) canE sourceThree"));
  need("lower.grow-balance-five-seven",core.includes("growing_source_balance 5 7 1 a z r"));
  need("lower.grow-balance-seven-four",core.includes("growing_source_balance 7 4 z b w s"));
  need("lower.accepted-output-bound",core.includes("growing_output_bounds 4 w v c x hw hx hy3 hv3"));
  need("exclusion.head-above-ten",core.includes("forward_head_gt_ten_nongrowing q K ad (by omega)"));
  need("exclusion.same-actual-bound-call",core.includes("(t-1) K 2 e roomK canE sourceFour"));
  const outputs=[11,5,3,6],lo=[0,0,1,1],hi=[0,1,1,0],sources=[5,12,11,2],fars=[1,1,0,1],lows=[0,1,1,0];
  for(let i=0;i<4;i++){
    need("ng.application."+i,core.includes("ng_cell] q K "+i+" "+lo[i]+" "+hi[i]+" "+outputs[i]+" ad"));
    need("ng.inverse-guards."+i,1<=outputs[i]&&outputs[i]<=17&&outputs[i]!==9&&lo[i]<2);
    need("ng.inverse-source."+i,10*hi[i]+Math.floor((outputs[i]-lo[i])/2)===sources[i]);
    need("ng.inverse-high."+i,(outputs[i]-lo[i])%2===fars[i]);
    need("ng.inverse-low."+i,hi[i]===lows[i]);
    need("ng.same-physical-index."+i,core.includes("(carry q "+(i+1)+") (carry q (K-"+(i+1)+")) cell"+i));
  }
  const fixtures=JSON.parse(I.fixtures.body),ng=fixtures.nongrowing,g=fixtures.growing_lower_boundary;
  for(let i=0;i<4;i++){
    need("fixture.ng-low."+i,Math.floor((ng.source[i]+ng.low[i])/10)===ng.low[i+1]);
    need("fixture.ng-far."+i,Math.floor((ng.source[i]+ng.far[i+1])/10)===ng.far[i]);
    need("fixture.ng-output."+i,(ng.source[i]+ng.low[i])%10+(ng.source[i]+ng.far[i+1])%10===ng.output[i]);
    need("fixture.g-low."+i,Math.floor((g.source[i]+g.low[i])/10)===g.low[i+1]);
    need("fixture.g-far."+i,Math.floor((g.source[i]+g.far[i+1])/10)===g.far[i]);
    need("fixture.g-output."+i,(i===0?1+g.source[0]%10:(g.source[i]+g.low[i])%10+(g.source[i-1]+g.far[i])%10)===g.output[i]);
  }
  need("fixture.lower-three-retained",g.output[3]===3&&g.source[3]===9&&g.low[3]===1&&g.far[3]===0);
  for(const a of I.apis){
    const record=combined.providers[a.module],p=record.source;
    need("api.accepted-source."+a.module,(p.git_blob||p.blob)===a.source.pin.git_blob);
    for(const d of a.declarations)need("api.complete-decl."+a.module+"."+d.name,D(a.source.body,d.name)===d.body);
  }
  for(const n of ["five_twelve_eleven_nongrowing_source","actual_two_sixteen_five_impossible"]){
    const a=I.apis.find(a=>a.module==="P196.Actual196FiveFamilyFinalFZeroQBits");
    need("api.private-existing."+n,D(a.source.body,n).startsWith("private theorem "+n)&&!core.includes("private theorem "+n));
  }
  const qt=String.fromCharCode(96);
  need("alias.ZeroQ.module",core.includes("let supplier := "+qt+"P196.Actual196FiveFamilyFinalFZeroQBits"));
  need("alias.ZeroQ.namespace",core.includes("let space := "+qt+"Actual196FiveFamilyFinalFZeroQBits"));
  need("alias.Ten.module",core.includes("let supplier := "+qt+"P196.Direct196Overflow.BTenEighteenZeroNineReturn"));
  need("alias.Ten.namespace",core.includes("let space := "+qt+"Direct196Overflow.BTenEighteenZeroNineReturn"));
  need("thin.same-eK",thin.includes("actual_eleven_five_three_six_impossible (t-1) K e")&&thin.includes("(by omega) canE forbidden"));
  need("thin.only-six-bzero-cut",thin.includes("B=6 → b=0 → r=1")&&thin.includes("intro B6 b0"));
  need("thin.no-reselection",thin.includes("obtain ⟨e,K,b,r,s,f,canE")&&!thin.includes("previous_columns"));
  need("thin.old-caller-once",thin.split("previous_two_seven_eight_selected_five t n B C d room").length===2);
  const authority=JSON.parse(I.ZeroQ_qualification.body);
  need("authority.exact-ZeroQ",JSON.stringify(authority).includes("442376c108e725e3ff02c27a0aee52399e210ea2"));
  need("authority.original-three-gate-evidence",JSON.stringify(authority).includes("71fe8ecf3de57982a0059d7cf8f48f6852d3478e"));
  return {schema:"p196.first-port-fourth-cut.actual-author-check.v1",passed:C.filter(c=>c.pass).length,failed:C.filter(c=>!c.pass).length,status:C.every(c=>c.pass)?"PASS_SOURCE_STATEMENT_METADATA":"CHECK_FAILURE",checks:C,scope:I.scope,qualification:"Author-side JavaScript checks and two chosen local coefficient fixtures. No Lean/kernel/native execution or provider replay."};
}
return check(I);
