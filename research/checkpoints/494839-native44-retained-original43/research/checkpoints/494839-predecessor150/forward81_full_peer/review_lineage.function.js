function reviewForward81Lineage(input,H) {
  const checks=[],levels=[],links=[],closed=[],seeds=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=x=>x.join(",");
  const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
  const check=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
  const P=input.prior,D=input.delta,U=input.union,C=input.census;
  const stage=new Map(P.source_stages.map(x=>[x.phase,x]));
  const old=new Map(P.levels.map(x=>[x.phase,x])),add=new Map(D.levels.map(x=>[x.phase,x]));
  const uni=new Map(U.levels.map(x=>[x.phase,x]));
  const oldSets=new Map(P.levels.map(x=>[x.phase,new Set(x.nodes.map(key))]));
  const unionSets=new Map(U.levels.map(x=>[x.phase,new Set(x.nodes.map(key))]));
  const oldCases=new Map(input.oldCases.map(c=>[c.canonical,c]));
  const extraCodes=[2513,2914,2938,8923,9324,9348,16089,18981,22499,28526,28542,32850,32950,34936,34952,41653,48063];
  const extras=new Set(extraCodes),usedNew=new Set(),allClosedCodes=new Set(),mergeRecords=[];
  check("prior_pin",eq(H.pin(input.priorText),input.boundary.inputs.prior_selector));
  check("census_pin",eq(H.pin(input.censusText),input.boundary.inputs.zero_codes));
  check("delta_program_pin",eq(H.pin(input.deltaProgramText),input.boundary.program));
  check("actual_seed_supplier_pin",input.boundary.actual_supplier_source===H.pin(input.seedSupplierText).git_blob);
  check("exact_new_seeds",eq(D.seeds,[[276,1,0,0],[276,1,0,1]])&&eq(D.seeds,input.boundary.new_seeds));
  check("seed23_physical_row",eq(stage.get(23).states[276],[16,11,8,10,11,13,5,17,13,8,5,9]));
  check("new_seed_scope",D.seed_phase===23&&D.model_calls===0&&D.old_selector_replays===0&&D.Lean_invocations===0);
  check("union_no_model",U.model_queries===0&&U.selector_replays===0&&U.Lean_invocations===0);
  check("original_source_stages_contiguous",eq(P.source_stages.map(x=>x.phase),Array.from({length:44},(_,i)=>22+i)));
  check("all1737_prior_cases_unique",oldCases.size===1737);
  check("all17_delta_cases_disjoint",extraCodes.every(x=>!oldCases.has(x))&&extras.size===17);
  const canonical=raw=>raw-100*(Math.floor(raw/100)&2);
  for(const c of input.oldCases)check("prior_case_encoding:"+c.canonical,c.canonical===canonical(c.canonical)&&c.raw_used_codes.every(x=>canonical(x)===c.canonical));
  for(const u of U.levels) {
    const s=u.phase,oldNodes=old.get(s)?.nodes??[],newNodes=add.get(s)?.nodes??[];
    check("disjoint_old_new:"+s,newNodes.every(n=>!oldSets.get(s)?.has(key(n))));
    const nodes=[...oldNodes,...newNodes].map(n=>n.slice()).sort(cmp);
    check("complete_node_union:"+s,eq(u.nodes,nodes)&&new Set(nodes.map(key)).size===nodes.length);
    const families=Array.from({length:8},()=>[]);
    for(const n of nodes) {
      check("node_domain:"+s+":"+key(n),n.length===4&&Number.isInteger(n[0])&&n[0]>=0&&n.slice(1).every(x=>x===0||x===1)&&Array.isArray(stage.get(s).states[n[0]]));
      families[4*n[1]+2*n[2]+n[3]].push(stage.get(s).states[n[0]]);
    }
    families.forEach(a=>a.sort(cmp));
    check("exact_eight_family_projection:"+s,eq(families,u.families)&&eq(families.map(a=>a.length),u.counts));
    check("no_row_alias_in_family:"+s,families.every(a=>new Set(a.map(key)).size===a.length));
    levels.push({phase:s,old_node_count:oldNodes.length,new_node_count:newNodes.length,combined_node_count:nodes.length,counts:u.counts,nodes,rows_pin:H.pin(JSON.stringify(families)+"\n")});
  }
  for(const [kind,sourceLevels] of [["prior",P.levels],["delta",D.levels]]) for(const level of sourceLevels) {
    const s=level.phase;
    if(s>=51){check("unused_tail_is_empty:"+kind+":"+s,level.nodes.length===0&&level.links.length===0&&level.closed.length===0);continue;}
    for(let j=0;j<level.links.length;j++) {
      const l=level.links[j],n=level.nodes[l[0]];
      check("link_shape:"+kind+":"+s+":"+j,Array.isArray(n)&&(l.length===(kind==="delta"?10:9))&&(l[1]===0||l[1]===1)&&(l[2]===0||l[2]===1));
      const e0=stage.get(s+1).edges[l[4]],e1=stage.get(s+2).edges[l[5]],e2=stage.get(s+3).edges[l[6]],e3=stage.get(s+4).edges[l[7]];
      check("four_exact_original_edges:"+kind+":"+s+":"+j,
        Array.isArray(e0)&&Array.isArray(e1)&&Array.isArray(e2)&&Array.isArray(e3)&&
        e0[0]===n[0]&&e0[1]===n[1]&&e1[0]===e0[2]&&e1[1]===n[2]&&
        e2[0]===e1[2]&&e2[1]===n[3]&&e3[0]===e2[2]&&e3[1]===l[1]);
      check("three_carry_target:"+kind+":"+s+":"+j,eq(l[3],[e1[2],n[3],l[1],l[2]])&&unionSets.get(s+2)?.has(key(l[3])));
      check("saved_nonclosed_cell:"+kind+":"+s+":"+j,Number.isInteger(l[8])&&l[8]>=0&&l[8]<C.outdegree.length&&C.outdegree[l[8]]>0);
      if(kind==="delta"){const merged=oldSets.get(s+2)?.has(key(l[3]))===true;check("exact_merge_flag:"+s+":"+j,l[9]===merged);if(merged)mergeRecords.push({from_phase:s,from:n,to_phase:s+2,to:l[3]});}
      links.push({origin:kind,phase:s,index:j,source_node:n,record:l,original_edges:[e0,e1,e2,e3]});
    }
    for(let j=0;j<level.closed.length;j++) {
      const r=level.closed[j],n=level.nodes[r[0]],raw=r[3],canon=canonical(raw);
      check("closed_record_domain:"+kind+":"+s+":"+j,r.length===4&&Array.isArray(n)&&[r[1],r[2]].every(x=>x===0||x===1));
      check("saved_zero_support:"+kind+":"+s+":"+j,Number.isInteger(raw)&&raw>=0&&raw<C.outdegree.length&&C.outdegree[raw]===0);
      check("closed_case_retained:"+kind+":"+s+":"+j,oldCases.has(canon)||extras.has(canon));
      allClosedCodes.add(raw);if(!oldCases.has(canon))usedNew.add(canon);
      closed.push({origin:kind,phase:s,index:j,source_node:n,record:r,canonical:canon,case:oldCases.has(canon)?{module:oldCases.get(canon).module,name:oldCases.get(canon).name,theorem:oldCases.get(canon).theorem}: {module:"P196.W20ScalarT240.ClockZeroFiveRowDeltaCellFinite",name:"delta"+String(extraCodes.indexOf(canon)).padStart(2,"0"),theorem:"delta"+String(extraCodes.indexOf(canon)).padStart(2,"0")+"_closed"}});
    }
  }
  check("all9047_links",links.length===9047&&links.filter(x=>x.origin==="prior").length===8875&&links.filter(x=>x.origin==="delta").length===172);
  check("all2587_closed_occurrences",closed.length===2587&&closed.filter(x=>x.origin==="prior").length===2551&&closed.filter(x=>x.origin==="delta").length===36);
  check("exact_new_closed_cases",eq([...usedNew].sort((a,b)=>a-b),extraCodes));
  check("exact_delta_merge_records",eq(mergeRecords,D.merges)&&mergeRecords.length===4);
  check("no_unclosed_delta_nodes",eq(D.terminal_new_nodes,[])&&D.counts.unclosed_new_nodes===0);
  check("delta_total103",D.levels.reduce((a,l)=>a+l.nodes.length,0)===103&&D.counts.new_nodes===103);
  check("exact_all4751_nodes",U.levels.reduce((a,l)=>a+l.nodes.length,0)===4751&&U.counts.nodes===4751);
  check("same51_empty",U.levels.at(-1).phase===51&&U.levels.at(-1).nodes.length===0&&U.levels.at(-1).families.every(x=>x.length===0));
  for(let i=0;i<P.roots.length;i++) {
    const r=P.roots[i],u=U.roots[i],seen=new Map();
    check("root_scope:"+i,eq([r.V,r.K,r.x,r.y,r.row22],[u.V,u.K,u.x,u.y,u.row22])&&u.carry23_or24_required===(i===4));
    check("root22_original_row:"+i,eq(stage.get(22).states[r.row22_index],r.row22));
    for(let j=0;j<r.seeds.length;j++){
      const seed=r.seeds[j],edge=stage.get(23).edges[seed.edge22];
      check("root22_exact_saved_edge:"+i+":"+j,eq(edge,[r.row22_index,seed.c22,seed.node[0]])&&unionSets.get(23).has(key(seed.node)));
      check("root_bit_scope:"+i+":"+j,seed.node.slice(1).every(c=>c===0||c===1)&&(i!==4||seed.node[2]===1));
      seen.set(key(seed.node),seed.node);seeds.push({root:i,record:seed,original_edge:edge});
    }
    const baseNodes=[...seen.values()];
    check("root_unconditional_bits:"+i,baseNodes.length===(i===4?4:8));
    if(i===4){
      const all=[...baseNodes,...D.seeds],rowIndex=baseNodes[0][0],expected=[];
      for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)if(a===1||b===1)expected.push([rowIndex,a,b,c]);
      check("fifth_exact_c23_or_c24",eq(all.sort(cmp),expected.sort(cmp))&&rowIndex===276);
    }
  }
  check("source_guard_horizon",eq(U.scope,{first_empty_state_phase:51,last_actual_lookahead_phase:53,established_Terminal53_guards:true,new_late53_65_masks:false}));
  check("union_program_has_no_model",!/\b(?:M\.next|model\.next|evaluateTransition)\b/.test(input.unionProgramText)&&input.unionProgramText.includes("stored_link_bindings_checked"));
  return {schema:"P196.five-row-forward81-independent-saved-lineage.v1",status:"FULL_SAVED_RECORD_BINDING_PASS_NO_TRANSITION_EVALUATION",checks,counts:{checks:checks.length,nodes:4751,links:links.length,closed_occurrences:closed.length,new_cases:17,merges:4,roots:5},inputs:input.pins,levels,links,closed,seeds,qualifications:{saved_graph_records_compared:true,original_selection_programs_read_not_invoked:true,finite_kernel_claims_not_executed:true,actual_supplier_not_invoked:true,new_late_masks_used:false},model_calls:0,selector_calls:0,Lean_invocations:0};
}