function generateSavedQuery13Coverage(rawInputs,template,hashUtf8) {
  "use strict";
  const PINS=[{"role":"base159","blob":"172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f","sha256":"97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df","bytes":9570},{"role":"savedSix","blob":"642a5de5fa93045b2b7ec841391702f179562c58","sha256":"ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42","bytes":1412837},{"role":"query6","blob":"2b479fb08a7697e187d5b0a71955f0be1bd7ab6e","sha256":"bfa9b0b65af0c054f824f5de7b348bb1f5949059e3c1833719b818191fb4f647","bytes":679615},{"role":"query7","blob":"e995dff877f8c4c6074ba3030758bfd49302cbe0","sha256":"d2620845217ec9111a0fb95ca5fa7759fc15005e88e55f00908764055e392fd1","bytes":384813},{"role":"query8","blob":"749a6f1783e562b0767369e6525e1386cc59146a","sha256":"dccdfb92cd763047e0733fde16ef8caf56e755d185e9eeae5378d9430f8e6920","bytes":480699},{"role":"query9","blob":"9aa2d749216a53908b3b2e452b7b8ebae33adde0","sha256":"203cee02881776001a202135fa23020dfbff754c16134aa84c5a2aa97d0b4eb6","bytes":532624},{"role":"query10","blob":"2f4cc704c7c9cc81e29abc9b5843a05d8aaf7c63","sha256":"7c0cef96e4e99f37129e5cea39028bc174af3f96b2ba932a27a9ef511cb346aa","bytes":619729,"nodes":2946,"edges":5491},{"role":"query11","blob":"516770f523e3cbcaf18b43a600824b3c0092077f","sha256":"74202d160fd69f70d2403a8ff406e706340ad83b4d556b55f604d4fda481a6e8","bytes":1356314,"nodes":2946,"edges":4724},{"role":"query12","blob":"34e51feeb460308d24487d4054d88c1c344cd030","sha256":"37bcc9f0300649e541d84b2d3bb8c0bb4e36c276331588da1dbeaab2b05d3f63","bytes":930382,"nodes":2957,"edges":4743},{"role":"query13","blob":"6ed4540cea8d64ebe398c75e007e1032e61d12d4","sha256":"f895079f7b14c7ce1b6798269b7e464c7a95374bf86b88a72dad7fbe225b3a42","bytes":1006843}];
  const TEMPLATE={"sha256":"76cc1f2ffae0e632605aa25851ddfd3791a001647dd3506aa263e534ea870be6","bytes":56751};
  const LIMIT={input_bytes:8388608,source_bytes:4194304,result_bytes:8388608,elapsed_ms:55000};
  const started=Date.now();
  const need=(p,m)=>{if(!p)throw new Error("Query13 coverage generation: "+m);};
  const tick=()=>need(Date.now()-started<=LIMIT.elapsed_ms,"fixed elapsed budget");
  const nat=(n,b)=>Number.isSafeInteger(n)&&n>=0&&n<b;
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const hash=s=>{
    need(typeof s==="string","text input");
    const h=hashUtf8(s);
    need(h&&/^[0-9a-f]{64}$/.test(h.sha256)&&Number.isSafeInteger(h.bytes)&&h.bytes>=0,"fingerprint result");
    return h;
  };
  need(typeof hashUtf8==="function","fingerprint callback");
  need(Array.isArray(rawInputs)&&rawInputs.length===10,"ten exact immutable texts");
  let totalBytes=0;
  const parsed=rawInputs.map((raw,i)=>{
    tick();
    const h=hash(raw),p=PINS[i];
    need(h.sha256===p.sha256&&h.bytes===p.bytes,"immutable "+p.role);
    totalBytes+=h.bytes;
    need(totalBytes<=LIMIT.input_bytes,"total input budget");
    return JSON.parse(raw);
  });
  const th=hash(template);
  need(th.sha256===TEMPLATE.sha256&&th.bytes===TEMPLATE.bytes,"exact unfilled Lean template");
  const [base,six,q6,q7,q8,q9,q10,q11,q12,q13]=parsed;
  need(base.schema==="p196-saved-scc-history-input-v1"&&base.node_count===159,"original 159 alphabet");
  need(six.schema==="p196-saved-six-row-support-lift-v1"&&six.lifted_five_row_states===2911,"saved five-row ancestry");
  need(Array.isArray(base.rows)&&base.rows.length===159&&Array.isArray(base.original_ids)&&base.original_ids.length===159,"base row counts");
  need(Array.isArray(six.graph?.five_row_nodes)&&six.graph.five_row_nodes.length===2911,"original saved history list");
  const results=[q6,q7,q8,q9,q10,q11,q12,q13];
  const schemas=[
    "p196-saved-fifth-gap-interval-product-v1",
    "p196-saved-sixth-triple-zero-product-v1",
    "p196-saved-seventh-eleven-ninth-product-v1",
    "p196-saved-eighth-eleven-sixteen-filter-v1",
    "p196-saved-ninth-eleven-sixteen-high-tail-product-v1",
    "p196-saved-tenth-linked-six-filter-v1",
    "p196-saved-eleventh-two-eight-words-product-v1",
    "p196-saved-twelfth-ten-row-gap-product-v1"
  ];
  const counts=[2929,2933,2943,2943,2946,2946,2957,2961];
  const fields=[
    ["fifth_parent_id","new_interval_prefix_code"],
    ["sixth_parent_id","triple_zero_prefix_code"],
    ["seventh_parent_id","ninth_prefix_code"],
    ["eighth_parent_id"],
    ["ninth_parent_id","high_tail_prefix_code"],
    ["tenth_parent_id"],
    ["eleventh_parent_id","eight_word_prefix_code"],
    ["twelfth_parent_id","ten_row_gap_prefix_code"]
  ];
  for(let i=0;i<results.length;i++){
    tick();
    const x=results[i],g=x.graph;
    need(x.schema===schemas[i]&&x.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","saved schema "+i);
    need(g&&same(g.node_fields,fields[i])&&Array.isArray(g.nodes)&&g.nodes.length===counts[i],"saved payload shape "+i);
    if(i>0)need(same(g.parent_graph,results[i-1].graph),"entire immutable predecessor graph "+i);
  }
  const pg=q12.graph,g=q13.graph,g6=q6.graph;
  need(q13.parent_nodes===2957&&q13.parent_arrows===4743&&q13.product_nodes===2961&&q13.remaining_product_transitions===4753,"actual fixed graph dimensions");
  need(q12.product_nodes===2957&&q12.remaining_product_transitions===4743,"actual parent dimensions");
  need(same(g6.parent_node_fields,["parent_id","twelve_prefix_code"])&&same(g6.middle_node_fields,["parent_product_id","new_prefix_code"])&&same(g6.ancestor_node_fields,["parent_five_row_id","prefix_code"]),"earlier preserved payload schemas");
  need(g6.parent_node_payloads.length===2921&&g6.middle_node_payloads.length===2915&&g6.ancestor_node_payloads.length===2913,"earlier preserved payload lengths");
  need(q13.parent_input.blob===PINS[8].blob&&q13.parent_input.sha256===PINS[8].sha256&&q13.parent_input.bytes===PINS[8].bytes,"exact parent text binding");
  const rows=base.rows.map((v,i)=>{
    need(v&&nat(v.p,6)&&nat(v.w,19)&&nat(v.z,19)&&nat(v.x,19)&&nat(v.b,2),"bounded original row "+i);
    return [v.p,v.w,v.z,v.x,v.b];
  });
  const ids=base.original_ids.map((n,i)=>{need(nat(n,82308),"original numeric ID "+i);return n;});
  function parentHistoryAt(p) {
    let id=p;
    const lineage=[p];
    for(let k=6;k>=1;k--){
      const node=results[k].graph.nodes[id];
      need(Array.isArray(node)&&node.length===fields[k].length&&nat(node[0],counts[k-1]),"saved predecessor pointer");
      if(k===3||k===5)need(node[0]===id,"saved identity-filter pointer");
      id=node[0];
      lineage.push(id);
    }
    const node=g6.nodes[id];
    need(Array.isArray(node)&&node.length===2&&nat(node[0],2921),"sixth to fifth pointer");
    const fifthId=node[0],fifth=g6.parent_node_payloads[fifthId];
    need(Array.isArray(fifth)&&nat(fifth[0],2915),"fifth to middle pointer");
    const middleId=fifth[0],middle=g6.middle_node_payloads[middleId];
    need(Array.isArray(middle)&&nat(middle[0],2913),"middle to ancestor pointer");
    const ancestorId=middle[0],ancestor=g6.ancestor_node_payloads[ancestorId];
    need(Array.isArray(ancestor)&&nat(ancestor[0],2911),"ancestor to saved history pointer");
    const sixId=ancestor[0],saved=six.graph.five_row_nodes[sixId];
    need(saved&&Array.isArray(saved.path)&&saved.path.length===5&&saved.path.every(n=>nat(n,159)),"exact saved history");
    lineage.push(fifthId,middleId,ancestorId,sixId);
    return {path:saved.path.slice(),lineage};
  }
  const historyRows=[],lineages=[];
  for(let p=0;p<2957;p++){tick();const h=parentHistoryAt(p);historyRows.push(h.path);lineages.push(h.lineage);}
  function copyOutgoing(table,nodes,total,label){
    need(Array.isArray(table)&&table.length===nodes,label+" row count");
    let edges=0;
    const copied=table.map(row=>{
      tick();
      need(Array.isArray(row)&&row.every(v=>nat(v,nodes)),label+" target bounds");
      edges+=row.length;
      need(edges<=total,label+" entry budget");
      return row.slice();
    });
    need(edges===total,label+" exact saved entry count");
    return copied;
  }
  const parentOutgoing=copyOutgoing(pg.adjacency,2957,4743,"parent outgoing");
  const productOutgoing=copyOutgoing(g.adjacency,2961,4753,"product outgoing");
  const payloads=g.nodes.map((n,i)=>{
    need(Array.isArray(n)&&n.length===2&&nat(n[0],2957)&&nat(n[1],2744),"saved product payload "+i);
    return n.slice();
  });
  need(Array.isArray(g.seed_product_ids_in_parent_order)&&g.seed_product_ids_in_parent_order.length===2957,"saved seed array size");
  const seeds=g.seed_product_ids_in_parent_order.map(n=>{need(nat(n,2961),"saved seed ID bounds");return n;});
  const fin=n=>"⟨"+n+",by decide⟩";
  const lines=xs=>"\n  "+xs.join(",\n  ")+"\n";
  const replacements={
    "@@CORE_IDS@@":ids.join(","),
    "@@BOUNDARY_ROWS@@":lines(rows.map(r=>"⟨"+r.map(fin).join(",")+"⟩")),
    "@@PARENT_HISTORIES@@":lines(historyRows.map(r=>"⟨"+r.map(fin).join(",")+"⟩")),
    "@@PARENT_OUTGOING@@":lines(parentOutgoing.map(r=>"["+r.map(fin).join(",")+"]")),
    "@@PRODUCT_PAYLOADS@@":lines(payloads.map(r=>"("+r.map(fin).join(",")+")")),
    "@@PRODUCT_OUTGOING@@":lines(productOutgoing.map(r=>"["+r.map(fin).join(",")+"]")),
    "@@CANONICAL_SEEDS@@":lines(seeds.map(fin))
  };
  let source=template;
  for(const [key,value] of Object.entries(replacements)){
    need(source.split(key).length===2,"unique template field "+key);
    source=source.replace(key,value);
  }
  need(!/@@[A-Z_]+@@/.test(source),"all literal fields filled");
  const sourceIdentity=hash(source);
  need(sourceIdentity.bytes<=LIMIT.source_bytes,"fixed Lean source byte budget");
  const ns="UniformSixRelaxationProbe.SavedQuery13ProductCoverage";
  const names=["data_shape","core_rows_exact","observations_encoded","rows_certified","canonical_seeds","certificate","successor_complete"];
  const audit="import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoverage\n\n"+
    names.map(n=>"#check "+ns+"."+n+"\n#print axioms "+ns+"."+n).join("\n")+"\n";
  const auditIdentity=hash(audit);
  const lookup={
    schema:"p196-query13-concrete-coverage-saved-array-lookup-v1",
    status:"COPIED_ONLY_PENDING_LEAN",
    raw_inputs:PINS,
    source:sourceIdentity,
    inherited_monitor:"arbitrary oldMonitor : Fin 2957 → Fin qCount; never encoded or inferred here",
    parent_lineage_fields:["query12_id","query11_id","query10_id","query9_id","query8_id","query7_id","query6_id","fifth_payload_id","middle_payload_id","ancestor_payload_id","saved_six_history_id"],
    parent_lineages:lineages,
    parent_histories:historyRows,
    base_original_ids:ids,
    original_boundary_rows:rows,
    parent_outgoing:parentOutgoing,
    product_payloads:payloads,
    product_outgoing:productOutgoing,
    canonical_seeds:seeds,
    serialized_saved_data_sha256:{
      parent_graph:hash(JSON.stringify(pg)).sha256,
      parent_histories:hash(JSON.stringify(historyRows)).sha256,
      parent_outgoing:hash(JSON.stringify(parentOutgoing)).sha256,
      product_payloads:hash(JSON.stringify(payloads)).sha256,
      product_outgoing:hash(JSON.stringify(productOutgoing)).sha256,
      canonical_seeds:hash(JSON.stringify(seeds)).sha256
    },
    semantic_rows_or_seed_checks_evaluated:false,
    monitor_calls:0,support_search_calls:0,old_checker_calls:0,graph_or_SCC_calls:0,proof_calls:0,
    physical_Entry_claimed:false,parent_completeness_claimed:false,physical_coverage_claimed:false
  };
  const lookupText=JSON.stringify(lookup,null,2)+"\n";
  const lookupIdentity=hash(lookupText);
  const result={
    schema:"p196-query13-concrete-coverage-generation-v1",
    status:"GENERATED_SOURCE_ONLY_PENDING_LEAN",
    source:{...sourceIdentity,body:source},
    audit:{...auditIdentity,body:audit,endpoints:names.map(n=>ns+"."+n)},
    lookup:{...lookupIdentity,body:lookupText},
    counts:{parent_nodes:2957,product_nodes:2961,parent_arrows:4743,product_arrows:4753,canonical_seeds:2957,core_blocks:10,row_blocks:186,seed_blocks:185,block_width:16},
    operations:{generator_calls:1,monitor_calls:0,support_search_calls:0,old_checker_calls:0,graph_or_SCC_calls:0,proof_calls:0},
    scope:"Exact local row and canonical-seed statements await the new Lean gate; inherited monitor, parent completeness and physical Entry remain parameters.",
    resources:{limits:LIMIT,elapsed_ms:Date.now()-started}
  };
  need(hash(JSON.stringify(result)).bytes<=LIMIT.result_bytes,"fixed generated result byte budget");
  tick();
  return result;
}