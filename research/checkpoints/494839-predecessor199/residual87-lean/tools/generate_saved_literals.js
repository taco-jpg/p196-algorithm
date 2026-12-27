function generateResidual87Through53(data, guardSource) {
  "use strict";
  const need=(b,m)=>{if(!b)throw Error(m);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  need(data.schema==="p196-code1-residual87-phase45-through53-result-v1"&&data.status==="COMPLETE","COMPLETE_ORIGINAL_ONLY");
  need(data.nodes.length===2118&&data.edges.length===3912&&data.root_summaries.length===87&&
    data.witnesses.length===716&&data.counts.carried_edges===3246,"EXACT_ORIGINAL_COUNTS");
  const deadIds=new Set(data.root_summaries.filter(r=>r.status==="DEAD_BY53").map(r=>r.root));
  const liveIds=new Set(data.root_summaries.filter(r=>r.status==="SURVIVES_THROUGH53").map(r=>r.root));
  need(deadIds.size===49&&liveIds.size===38&&[...deadIds].every(x=>!liveIds.has(x)),"ROOT_PARTITION");
  const byId=new Map(data.nodes.map(n=>[n.id,n])),edgeMap=new Map(data.edges.map(e=>[e.id,e]));
  need(byId.size===2118&&edgeMap.size===3912,"UNIQUE_IDENTITIES");
  const outgoing=new Map(),incomingContexts=new Map();
  for(const e of data.edges){
    const n=byId.get(e.source_id);
    need(n&&n.phase===e.phase&&e.phase>=45&&e.phase<53&&(e.eta===0||e.eta===1),"SAVED_SOURCE");
    need(eq(e.source_context_ids,n.context_ids),"SAVED_SOURCE_CONTEXTS");
    const xs=outgoing.get(n.id)||[];xs.push(e);outgoing.set(n.id,xs);
    need((e.target_id!==null)===(e.partial_edge.value&&e.target_guard.value),"SAVED_ACCEPTANCE_FLAGS");
    if(e.target_id!==null){
      const dst=byId.get(e.target_id);
      need(dst&&dst.phase===n.phase+1&&eq(dst.prefix,e.destination),"SAVED_TARGET");
      need(eq(e.carried_context_ids,n.context_ids)&&e.carried_context_ids.every(c=>dst.context_ids.includes(c)),"SAVED_CONTEXT_PROPAGATION");
      const cs=incomingContexts.get(dst.id)||new Set();for(const c of e.carried_context_ids)cs.add(c);incomingContexts.set(dst.id,cs);
    } else need(e.carried_context_ids.length===0,"REJECTED_CONTEXTS");
  }
  const deadNode=n=>n.context_ids.some(c=>deadIds.has(c));
  for(const n of data.nodes){
    need(n.prefix.every(x=>Number.isSafeInteger(x)&&x>=0&&x<19),"SAVED_LITERAL_DOMAIN");
    need(new Set(n.context_ids).size===n.context_ids.length&&n.context_ids.every(c=>Number.isSafeInteger(c)&&c>=0&&c<87),"SAVED_CONTEXT_IDS");
    const edges=outgoing.get(n.id)||[];
    need(n.phase===53?edges.length===0:edges.length===2&&new Set(edges.map(e=>e.eta)).size===2,"BOTH_RECORDED_BITS");
    if(n.phase>45)need(eq([...incomingContexts.get(n.id)].sort((a,b)=>a-b),n.context_ids),"EXACT_CONTEXT_UNION");
    if(deadNode(n))for(const e of edges)if(e.target_id!==null)need(deadNode(byId.get(e.target_id)),"DEAD_CONTEXT_CLOSURE");
  }
  const roots=data.root_summaries;
  for(let i=0;i<87;i++){
    const r=roots[i],n=byId.get(i),ctx=data.context_table[i];
    need(r.root===i&&ctx.id===i&&ctx.root===i&&n.phase===45&&eq(n.prefix,r.prefix)&&
      eq(ctx.prefix,r.prefix)&&eq(n.context_ids,[i])&&ctx.query_index===r.query_index,"INITIAL_CONTEXT_IDENTITY");
    const terminals=data.nodes.filter(n=>n.phase===53&&n.context_ids.includes(i)).map(n=>n.id);
    need(eq(terminals,r.terminal_ids),"EXACT_SAVED_TERMINAL_JOIN");
    need((terminals.length===0)===deadIds.has(i),"REPORTED_ROOT_STATUS");
  }
  const witnessKeys=new Set();
  for(const w of data.witnesses){
    need(w.edge_ids.length===8&&w.context_id===w.root&&liveIds.has(w.root),"SAVED_WITNESS_SCOPE");
    let n=w.root;
    for(let j=0;j<8;j++){
      const e=edgeMap.get(w.edge_ids[j]);
      need(e&&e.phase===45+j&&e.source_id===n&&e.target_id!==null&&e.carried_context_ids.includes(w.context_id),"SAVED_WITNESS_LINK");
      n=e.target_id;
    }
    need(n===w.terminal_id&&eq(byId.get(n).prefix,w.terminal_prefix)&&w.query_index===roots[w.root].query_index,"SAVED_WITNESS_ENDPOINT");
    const key=w.root+"/"+n;need(!witnessKeys.has(key),"UNIQUE_WITNESS_PAIR");witnessKeys.add(key);
  }
  for(const r of roots)for(const id of r.terminal_ids)need(witnessKeys.has(r.root+"/"+id),"ALL_TERMINAL_CONTEXT_WITNESSES");
  const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
  const layers=[];
  for(let s=45;s<=53;s++){
    const layer=data.layers.find(x=>x.phase===s);need(layer,"SAVED_LAYER");
    const ids=layer.node_ids,full=ids.map(id=>byId.get(id)),dead=full.filter(deadNode);
    need(full.length===data.nodes.filter(n=>n.phase===s).length&&new Set(ids).size===ids.length,"EXACT_LAYER_IDENTITY");
    need(full.every(n=>n.phase===s&&n.prefix.length===13-Math.floor((s-21)/4)),"SAVED_DEPTH");
    const fullRows=full.map(n=>n.prefix).slice().sort(cmp),deadRows=dead.map(n=>n.prefix).slice().sort(cmp);
    need(new Set(fullRows.map(q=>q.join(","))).size===fullRows.length,"PHYSICAL_LITERAL_UNIQUENESS");
    layers.push({phase:s,full_node_ids:ids,dead_node_ids:dead.map(n=>n.id),full_rows:fullRows,dead_rows:deadRows});
  }
  need(layers.at(-1).dead_rows.length===0&&layers.at(-1).full_rows.length===162,"TERMINAL_PARTITION");
  const initial=roots.map(r=>r.prefix),live=roots.filter(r=>liveIds.has(r.root)).map(r=>r.prefix);
  const stem="Terminal22Selected16CodeOneThirdResidualThrough53";
  const module="P196.W20ScalarT240."+stem,namespace="W20ScalarT240."+stem;
  const files=[{module:module+"Guards",path:"source/P196/W20ScalarT240/"+stem+"Guards.lean.txt",text:guardSource}];
  const partitions=[],json=xs=>JSON.stringify(xs);
  const tree=xs=>{if(!xs.length)return".empty";const m=Math.floor(xs.length/2);return"(.node "+tree(xs.slice(0,m))+" "+json(xs[m])+" "+tree(xs.slice(m+1))+")";};
  const header=imports=>imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+namespace+
    "\nopen ExceptionalPrefix PrefixTreeMembership PrefixTreeForest\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 100000\n\n";
  const add=(suffix,imports,body)=>files.push({module:module+suffix,path:"source/P196/W20ScalarT240/"+stem+suffix+".lean.txt",
    text:header(imports)+body+"\nend "+namespace+"\n"});
  for(const layer of layers){
    const s=layer.phase;let body="";
    for(const family of ["full","dead"]){
      const rows=layer[family+"_rows"];
      body+="def "+family+"At"+s+" : List (List Nat) := "+json(rows)+"\n\n";
      body+="def "+family+"Tree"+s+" : PrefixTree :=\n  "+tree(rows)+"\n\n";
      body+="def "+family+"Forest"+s+" : Forest := .leaf "+family+"Tree"+s+"\n\n";
      body+="theorem "+family+"_members"+s+" : forestMembers "+family+"Forest"+s+"="+family+"At"+s+" := by\n  rfl\n\n";
    }
    if(s===45)body+="def initial45 : List (List Nat) := "+json(initial)+"\n\ndef live45 : List (List Nat) := "+json(live)+"\n\n";
    body+="#print axioms full_members"+s+"\n#print axioms dead_members"+s+"\n";
    add("Tree"+s,[module+"Guards","P196.W20ScalarT240.PrefixTreeForest"],body);
  }
  function appendExpr(names){return names.length===1?names[0]:"("+names[0]+" ++ "+appendExpr(names.slice(1))+")";}
  function appendProof(s,names,proofs,dst){
    if(names.length===1)return proofs[0];
    return "(PrefixTreeForest.append_sources "+s+" "+names[0]+" "+appendExpr(names.slice(1))+" "+dst+" (guard "+(s+1)+") "+
      proofs[0]+" "+appendProof(s,names.slice(1),proofs.slice(1),dst)+")";
  }
  for(const layer of layers.slice(0,-1)){
    const s=layer.phase;let body="",prints=[];
    for(const family of ["full","dead"]){
      const rows=layer[family+"_rows"],names=[],proofs=[],dst=family+"Forest"+(s+1);
      for(let start=0;start<rows.length;start+=16){
        const i=names.length,name=family+"Part"+s+"_"+String(i).padStart(3,"0"),proof=family+"PartStep"+s+"_"+String(i).padStart(3,"0"),part=rows.slice(start,start+16);
        names.push(name);proofs.push(proof);prints.push(proof);
        partitions.push({phase:s,family,index:i,start,rows:part,definition:name,theorem:proof,maximum_rows:16});
        body+="def "+name+" : List (List Nat) := "+json(part)+"\n\n";
        body+="theorem "+proof+" :\n    forestStepClaim "+s+" "+name+" "+dst+" (guard "+(s+1)+") := by\n  unfold forestStepClaim\n  decide +kernel\n\n";
      }
      const statement="theorem "+family+"Step"+s+" :\n    forestStepClaim "+s+" "+family+"At"+s+" "+dst+" (guard "+(s+1)+") := by\n";
      if(!names.length)body+=statement+"  unfold forestStepClaim\n  intro c\n  rfl\n\n";
      else if(names.length===1)body+=statement+"  exact "+proofs[0]+"\n\n";
      else body+=statement+"  change forestStepClaim "+s+" "+appendExpr(names)+" "+dst+" (guard "+(s+1)+")\n  exact "+appendProof(s,names,proofs,dst)+"\n\n";
      prints.push(family+"Step"+s);
    }
    body+=prints.map(n=>"#print axioms "+n).join("\n")+"\n";
    add("Step"+s,[module+"Tree"+s,module+"Tree"+(s+1)],body);
  }
  const finite=[
    "theorem initial_full_cover :",
    "    initial45.all (fun q => decide (q∈fullAt45))=true := by","  decide +kernel","",
    "theorem initial_partition :",
    "    initial45.all (fun q => decide (q∈deadAt45 ∨ q∈live45))=true := by","  decide +kernel","",
    "theorem root_partition_disjoint :",
    "    deadAt45.all (fun q => decide (q∉live45))=true := by","  decide +kernel","",
    "theorem initial45_count : initial45.length=87 := by decide +kernel",
    "theorem dead45_count : deadAt45.length=49 := by decide +kernel",
    "theorem live45_count : live45.length=38 := by decide +kernel",
    "theorem terminal53_count : fullAt53.length=162 := by decide +kernel",
    "theorem dead_empty53 : deadAt53=[] := by rfl","",
    "#print axioms initial_full_cover","#print axioms initial_partition","#print axioms root_partition_disjoint",
    "#print axioms initial45_count","#print axioms dead45_count","#print axioms live45_count",
    "#print axioms terminal53_count","#print axioms dead_empty53",""
  ].join("\n");
  add("Finite",Array.from({length:8},(_,i)=>module+"Step"+(45+i)),finite);
  return {schema:"p196-residual87-through53-finite-render-v1",status:"SOURCE_ONLY_NATIVE_NOT_INVOKED",
    files,layers,partitions,initial45:initial,live45:live,dead_root_ids:[...deadIds],live_root_ids:[...liveIds],
    original_witnesses:data.witnesses,original_counts:data.counts,
    counts:{files:files.length,partitions:partitions.length,full_rows:layers.reduce((a,l)=>a+l.full_rows.length,0),
      dead_rows:layers.reduce((a,l)=>a+l.dead_rows.length,0),witnesses:data.witnesses.length},
    evidence_policy:"Only saved literal/context/edge/witness joins. No transition or guard predicate is evaluated by this renderer. Lean claims retain full partialEdgeB and actual destination guard premises.",
    forbidden_calls:{evaluator:0,transition:0,guard:0,classifier:0,native:0}};
}
