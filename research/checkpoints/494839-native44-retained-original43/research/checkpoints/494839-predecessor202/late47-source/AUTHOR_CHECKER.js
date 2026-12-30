function compareLate162CertificateSources(H, sources, own, called, refs, rendered, late, prior) {
  let count=0;const failed=[],sourceRows=[],partitionRows=[],treeRows=[],transportRows=[];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ck=(label,ok,detail=null)=>{count++;if(!ok)failed.push({label,detail});};
  const sm=new Map(sources.map(d=>[d.module,d])),am=new Map(own.map(r=>[r.qualified_name,r]));
  const lns="W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69",ens="W20ScalarT240.Terminal22Selected16CodeOneThirdResidualThrough69";
  const lmod="P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69",emod="P196.W20ScalarT240.Terminal22Selected16CodeOneThirdResidualThrough69";
  ck("counts",sources.length===47&&own.length===719&&called.length===140&&rendered.partitions.length===296);
  function parseTree(body){
    const toks=body.match(/\.node|\.empty|\[[0-9,]*\]|\(|\)/g)||[];
    if(toks.join("")!==body.replace(/\s+/g,""))throw Error("TREE_TOKEN_COVERAGE");
    let i=0;function go(){
      if(toks[i]===".empty"){i++;return [];}
      if(toks[i++]!=="("||toks[i++]!==".node")throw Error("TREE_NODE");
      const left=go(),value=JSON.parse(toks[i++]),right=go();if(toks[i++]!==")")throw Error("TREE_END");
      return left.concat([value],right);
    }const rows=go();if(i!==toks.length)throw Error("TREE_TRAILING");return rows;
  }
  const key=q=>q.reduce((a,x)=>19*a+x,0);
  let prints=0;
  for(const d of sources){
    ck("source.pin."+d.module,eq(H.pin(d.text),d.pin));
    ck("source.mode."+d.module,!/\b(sorry|admit|axiom)\b/.test(d.text.replace(/^#print axioms .*$/gm,""))&&!d.text.includes("native_decide"));
    ck("source.options."+d.module,d.text.includes("set_option autoImplicit false")&&d.text.includes("set_option Elab.async false"));
    const imports=[...d.text.matchAll(/^import ([^\n]+)/gm)].map(m=>m[1]);
    for(const im of imports)ck("import.bound."+d.module+"/"+im,sm.has(im)||refs.some(r=>r.module===im));
    const raw=[...d.text.matchAll(/^#print axioms ([^\n]+)/gm)].map(m=>m[1]);
    const ns=d.text.match(/^namespace ([^\n]+)/m)[1];prints+=raw.length;
    for(const p of raw)ck("print.bound."+ns+"."+p,am.has(ns+"."+p));
    sourceRows.push({module:d.module,source:d.pin,imports,prints:raw.map(p=>ns+"."+p)});
  }
  ck("prints.total",prints===357);
  for(const r of own){
    const d=sm.get(r.module);
    ck("own.full."+r.qualified_name,d.text.slice(r.char_start,r.char_end)===r.full);
    ck("own.split."+r.qualified_name,r.type+r.separator+r.body===r.full);
    ck("own.pins."+r.qualified_name,eq(H.pin(r.full),r.full_pin)&&eq(H.pin(r.type),r.type_pin)&&eq(H.pin(r.body),r.body_pin));
    ck("own.bytes."+r.qualified_name,H.utf8(d.text.slice(0,r.char_start)).length===r.start_byte&&H.utf8(d.text.slice(0,r.char_end)).length===r.end_byte);
  }
  for(const r of called){
    const d=refs.find(x=>x.pin.git_blob===r.source.git_blob),at=d?.text.indexOf(r.full);
    ck("called.source."+r.qualified_name,!!d&&at>=0&&d.path===r.source_file&&d.module===r.module);
    ck("called.split."+r.qualified_name,r.type+r.separator+r.body===r.full);
    ck("called.pins."+r.qualified_name,eq(H.pin(r.full),r.full_pin)&&eq(H.pin(r.type),r.type_pin)&&eq(H.pin(r.body),r.body_pin));
    ck("called.bytes."+r.qualified_name,H.utf8(d.text.slice(0,at)).length===r.start_byte&&H.utf8(d.text.slice(0,at+r.full.length)).length===r.end_byte);
  }
  for(const [tag,ns]of [["late",lns],["early",ens]]){
    const family=tag==="late"?"dead":"extra";
    const layers=tag==="late"?rendered.layers.late:rendered.layers.early.slice(0,-1);
    for(const layer of layers){
      const s=layer.phase,ar=am.get(ns+"."+family+"At"+s),tr=am.get(ns+"."+family+"Tree"+s),fr=am.get(ns+"."+family+"Forest"+s),mr=am.get(ns+"."+family+"_members"+s);
      const arr=JSON.parse(ar.body),trees=parseTree(tr.body);
      ck("literal.rows."+tag+"/"+s,eq(arr,layer.rows));
      ck("literal.tree."+tag+"/"+s,eq(trees,arr));
      ck("literal.key_order."+tag+"/"+s,arr.every((q,i)=>i===0||key(arr[i-1])<key(q)));
      ck("literal.forest."+tag+"/"+s,fr.body.trim()===".leaf "+family+"Tree"+s);
      ck("literal.members."+tag+"/"+s,mr.body.trim()==="by\n  rfl");
      const data=tag==="late"?late:prior;
      const expected=layer.node_ids.map(id=>data.nodes[id].prefix).sort((a,b)=>key(a)-key(b));
      ck("literal.original_rows."+tag+"/"+s,eq(expected,arr));
      treeRows.push({family:tag,phase:s,nodes:layer.node_ids,rows:arr,definition:ar.full_pin,tree:tr.full_pin,membership:mr.full_pin});
    }
  }
  const obMap=new Map(rendered.obligations.map(o=>[o.family+"/"+o.source+"/"+o.eta,o]));
  let represented=0;
  for(const p of rendered.partitions){
    const tag=p.family==="dead"?"late":"early",ns=tag==="late"?lns:ens,data=tag==="late"?late:prior;
    const layer=rendered.layers[tag].find(l=>l.phase===p.phase),d=am.get(ns+"."+p.definition),t=am.get(ns+"."+p.theorem);
    ck("part.rows."+p.family+"/"+p.phase+"/"+p.index,eq(JSON.parse(d.body),p.rows)&&eq(p.rows,layer.rows.slice(p.start,p.start+16))&&p.rows.length>0&&p.rows.length<=16);
    const expectedType="theorem "+p.theorem+" :\n    forestStepClaim "+p.phase+" "+p.definition+" "+p.target_forest+" "+p.guard+" ";
    ck("part.full_predicate."+p.theorem,t.type===expectedType);
    ck("part.kernel."+p.theorem,t.body===" by\n  unfold forestStepClaim\n  decide +kernel");
    const evidence=[];
    for(const q of p.rows){
      const id=layer.node_ids.find(id=>eq(data.nodes[id].prefix,q));ck("part.node."+p.theorem+"/"+q.join(","),id!==undefined);
      const es=[0,1].map(bit=>obMap.get(tag+"/"+id+"/"+bit));represented+=2;
      ck("part.saved_both_bits."+p.theorem+"/"+id,es.every(Boolean));
      for(const o of es){
        const e=data.edges[o.edge];
        ck("part.original_edge."+tag+"/"+o.edge,eq(o.source_context_ids,e.source_context_ids)&&eq(o.carried_context_ids,e.carried_context_ids)&&o.source===e.source_id&&o.eta===e.eta&&o.target===e.target_id&&o.phase===e.phase);
        if(o.target!==null){
          const target=data.nodes[o.target],dst=tag==="early"&&p.phase===52?rendered.layers.late[0]:rendered.layers[tag].find(l=>l.phase===p.phase+1);
          ck("part.target_literal."+tag+"/"+o.edge,dst.rows.some(r=>eq(r,target.prefix)));
        }
      }
      evidence.push({source:id,edges:es.map(o=>o.edge)});
    }
    partitionRows.push({family:p.family,phase:p.phase,index:p.index,definition:d.full_pin,theorem:t.full_pin,rows:p.rows,target:p.target_forest,guard:p.guard,stored_evidence:evidence});
  }
  ck("obligations.exact_partition",represented===rendered.obligations.length&&represented===9158);
  ck("joins.count",rendered.joins.length===7220);
  for(const o of rendered.obligations)ck("obligation.present_in_source",partitionRows.some(p=>(p.family==="dead"?"late":"early")===o.family&&p.phase===o.phase&&p.stored_evidence.some(e=>e.source===o.source&&e.edges.includes(o.edge))));
  for(const tag of ["late","early"]){
    const family=tag==="late"?"dead":"extra",ns=tag==="late"?lns:ens;
    for(const l of rendered.layers[tag].slice(0,-1)){
      const r=am.get(ns+"."+family+"Step"+l.phase),ps=rendered.partitions.filter(p=>p.family===family&&p.phase===l.phase);
      ck("assembled.step."+tag+"/"+l.phase,r.body.includes("change forestStepClaim "+l.phase+" ")&&ps.every(p=>r.body.includes(p.theorem)));
      ck("assembled.append."+tag+"/"+l.phase,ps.length===1||r.body.includes("PrefixTreeForest.append_sources"));
    }
  }
  const lateActual=sm.get(lmod+"Actual").text,earlyActual=sm.get(emod+"Actual").text,context=sm.get(emod+"Context").text;
  ck("actual.late_calls",(lateActual.match(/LatePrefixTransport\.caps_late_guarded_forward_mem width rows hc b hb/g)||[]).length===12);
  ck("actual.late_guards",(lateActual.match(/LatePrefixTransport\.caps_late_head_guard width rows hc b hb/g)||[]).length===12);
  for(let s=53;s<65;s++){
    const k=13-Math.floor((s-21)/4),nk=13-Math.floor((s+1-21)/4);
    ck("actual.late_stage."+s,lateActual.includes(s+" (by decide) (by decide) "+k+" (by decide) (by omega)")&&lateActual.includes("have h"+(s+1)+" : (rows.getD (b+"+(s+1)+") []).take "+nk+"∈deadAt"+(s+1)));
    transportRows.push({phase:s,source_depth:k,target_depth:nk,guard:"LatePrefixTransport.headGuard "+(s+1),same_actual:"width rows hc b hb",kind:"late"});
  }
  ck("actual.early_calls",(earlyActual.match(/caps_forest_forward_mem width rows hc b hb/g)||[]).length===8);
  for(let s=45;s<53;s++){
    const k=13-Math.floor((s-21)/4),nk=13-Math.floor((s+1-21)/4);
    ck("actual.early_stage."+s,earlyActual.includes("caps_forest_forward_mem width rows hc b hb "+s+" (by decide)")&&earlyActual.includes("(hg "+(s+1)+" (by decide) (by decide)) extraStep"+s));
    transportRows.push({phase:s,source_depth:k,target_depth:nk,guard:"Terminal22Selected16CodeOneThirdResidualThrough53.guard "+(s+1),same_actual:"width rows hc b hb",kind:"early"});
  }
  ck("actual.late_width5",am.get(lns+".caps_dead53_excluded").type.includes("(hw5 : 5≤width)")&&am.get(lns+".caps_phase53_unique").type.includes("(hw5 : 5≤width)"));
  ck("actual.closed_empty65",lateActual.includes("simpa only [dead_empty65,List.not_mem_nil] using h65"));
  ck("actual.early_reuses_late",earlyActual.includes("Terminal22Selected16CodeOneThirdLateThrough69.caps_dead53_excluded width rows hc b hb (by omega) h53"));
  ck("actual.old49_reused",earlyActual.includes("Terminal22Selected16CodeOneThirdResidualThrough53.caps_initial45_cover")&&!earlyActual.includes("deadStep45"));
  ck("actual.context_fresh",context.includes("exact Or.inl hFresh")&&context.includes("Terminal22Selected16Fresh.forcedTree 22 1"));
  ck("actual.context_width15",["caps_residual45_cover","caps_full45_cover","caps_head27_cover","caps_pending_third_one_cover","caps_gate_filtered_code_one_cover"].every(n=>am.get(ens+"."+n).type.includes("(hw15 : 15≤width)")));
  ck("actual.code_same",["highCarry (b+22) (rows.getD (b+22) []) 12","highCarry (b+23) (rows.getD (b+23) []) 12","highCarry (b+24) (rows.getD (b+24) []) 12"].every(x=>context.includes(x)));
  ck("partition.dead161",rendered.layers.late[0].rows.length===161&&rendered.layers.late.at(-1).rows.length===0);
  ck("partition.extra29",rendered.layers.early[0].rows.length===29&&rendered.retained45.length===9);
  const deadSet=new Set(rendered.layers.late[0].rows.map(q=>q.join(",")));
  ck("partition.exact_late",late.root_summaries.every(r=>deadSet.has(r.prefix.join(","))===(r.root!==118)));
  const lateKeep=am.get(lns+".live53");ck("partition.exact_singleton",eq(JSON.parse(lateKeep.body),[12,14,12,6,9]));
  const extraSet=new Set(rendered.layers.early[0].rows.map(q=>q.join(","))),keepSet=new Set(rendered.retained45.map(r=>r.prefix.join(",")));
  ck("partition.exact_oldlive",prior.root_summaries.filter(r=>r.status==="SURVIVES_THROUGH53").every(r=>extraSet.has(r.prefix.join(","))!==keepSet.has(r.prefix.join(","))));
  return {schema:"p196-late162-certificate-author-comparison-v1",status:failed.length?"BLOCKED":"ALL_STATIC_SOURCE_DATA_API_CHECKS_PASS_NATIVE_PENDING",count,failed,source_rows:sourceRows,own_declarations:own.length,called_declarations:called.length,partitions:partitionRows,trees:treeRows,actual_transports:transportRows,stored_obligations:rendered.obligations.length,stored_carried_links:rendered.joins.length,old49_reused:true,qualification:"Only literal copying, source/API reconstruction, saved edge incidence and theorem-application structure were checked. No temporal evaluator, physical/guard predicate, Lean kernel, native or host invocation."};
}