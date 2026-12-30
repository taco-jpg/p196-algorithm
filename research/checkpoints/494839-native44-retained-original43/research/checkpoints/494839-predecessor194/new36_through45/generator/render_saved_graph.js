function generateCodeOneNew36Through45(data) {
  "use strict";
  const need=(b,m)=>{if(!b)throw Error(m);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  need(data.schema==="p196-code1-new36-phase36-through45-result-v1"&&data.status==="COMPLETE","COMPLETE_ORIGINAL_ONLY");
  need(data.counts.physical_nodes===1221&&data.nodes.length===1221&&data.edges.length===2256&&
    data.root_summaries.length===36&&data.witnesses.length===288,"EXACT_ORIGINAL_COUNTS");
  const deadIds=new Set(data.root_summaries.filter(r=>r.status==="DEAD_BY45").map(r=>r.root));
  const liveIds=new Set(data.root_summaries.filter(r=>r.status==="SURVIVES_THROUGH45").map(r=>r.root));
  need(deadIds.size===22&&liveIds.size===14,"ORIGINAL_ROOT_PARTITION");
  const byId=new Map(data.nodes.map(n=>[n.id,n]));
  need(byId.size===1221,"UNIQUE_NODE_IDENTITIES");
  const edgeMap=new Map(data.edges.map(e=>[e.id,e]));
  need(edgeMap.size===2256,"UNIQUE_EDGE_IDENTITIES");
  const outgoing=new Map();
  for(const e of data.edges){
    const n=byId.get(e.source_id);
    need(n&&n.phase===e.phase&&e.phase>=36&&e.phase<45&&(e.eta===0||e.eta===1),"STORED_SOURCE_LINK");
    need(eq(e.source_context_ids,n.context_ids),"STORED_CONTEXT_LIST");
    const xs=outgoing.get(e.source_id)||[];xs.push(e);outgoing.set(e.source_id,xs);
    need((e.target_id!==null)===(e.partial_edge.value&&e.target_guard.value),"STORED_ACCEPTANCE_FLAGS");
    if(e.target_id!==null){
      const dst=byId.get(e.target_id);
      need(dst&&dst.phase===n.phase+1&&eq(dst.prefix,e.destination),"STORED_DESTINATION_LINK");
      need(eq(e.carried_context_ids,n.context_ids)&&e.carried_context_ids.every(c=>dst.context_ids.includes(c)),"STORED_CONTEXT_PROPAGATION");
    } else need(e.carried_context_ids.length===0,"REJECTED_CONTEXTS");
  }
  const deadNode=n=>n.context_ids.some(c=>deadIds.has(c));
  for(const n of data.nodes){
    const edges=outgoing.get(n.id)||[];
    need(n.phase===45?edges.length===0:edges.length===2&&new Set(edges.map(e=>e.eta)).size===2,"BOTH_STORED_BITS");
    if(deadNode(n))for(const e of edges)if(e.target_id!==null)need(deadNode(byId.get(e.target_id)),"DEAD_CONTEXT_STORED_CLOSURE");
  }
  for(const w of data.witnesses){
    need(w.edge_ids.length===9&&w.context_id===w.root&&liveIds.has(w.root),"ORIGINAL_WITNESS_SCOPE");
    let n=w.root;
    for(let j=0;j<9;j++){
      const e=edgeMap.get(w.edge_ids[j]);
      need(e&&e.phase===36+j&&e.source_id===n&&e.target_id!==null&&e.carried_context_ids.includes(w.context_id),"ORIGINAL_WITNESS_LINK");
      n=e.target_id;
    }
    need(n===w.terminal_id&&eq(byId.get(n).prefix,w.terminal_prefix),"ORIGINAL_WITNESS_TERMINAL");
  }
  const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
  const layers=[];
  for(let s=36;s<=45;s++){
    const ids=data.layers.find(x=>x.phase===s).node_ids,full=ids.map(id=>byId.get(id));
    need(full.length===data.nodes.filter(n=>n.phase===s).length&&new Set(ids).size===ids.length,"EXACT_LAYER_JOIN");
    need(full.every(n=>n.phase===s&&n.prefix.length===13-Math.floor((s-21)/4)),"EXACT_RETAINED_DEPTH");
    const dead=full.filter(deadNode);
    const fullRows=full.map(n=>n.prefix).slice().sort(cmp),deadRows=dead.map(n=>n.prefix).slice().sort(cmp);
    need(new Set(fullRows.map(q=>q.join(","))).size===fullRows.length,"PHYSICAL_LITERAL_UNIQUENESS");
    layers.push({phase:s,full_node_ids:ids,dead_node_ids:dead.map(n=>n.id),full_rows:fullRows,dead_rows:deadRows});
  }
  need(layers.at(-1).dead_rows.length===0&&layers.at(-1).full_rows.length===93,"EXACT_TERMINAL_PARTITION");
  const initial=data.root_summaries.map(r=>r.prefix);
  const live=data.root_summaries.filter(r=>liveIds.has(r.root)).map(r=>r.prefix);
  const prefix="P196.W20ScalarT240.Terminal22Selected16CodeOneThirdThrough45";
  const namespace="W20ScalarT240.Terminal22Selected16CodeOneThirdThrough45";
  const files=[],partitions=[];
  const json=xs=>JSON.stringify(xs);
  const tree=xs=>{if(!xs.length)return".empty";const m=Math.floor(xs.length/2);return"(.node "+tree(xs.slice(0,m))+" "+json(xs[m])+" "+tree(xs.slice(m+1))+")";};
  const header=imports=>imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+namespace+
    "\nopen ExceptionalPrefix PrefixTreeMembership PrefixTreeForest\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 100000\n\n";
  const add=(suffix,imports,body)=>{
    files.push({module:prefix+suffix,path:"source/P196/W20ScalarT240/Terminal22Selected16CodeOneThirdThrough45"+suffix+".lean.txt",
      text:header(imports)+body+"\nend "+namespace+"\n"});
  };
  add("Guards",["P196.W20ScalarT240.Terminal22Selected16ResidualThrough45Guards","P196.W20ScalarT240.PrefixTreeForest"],
    "abbrev guard := Terminal22Selected16ResidualThrough45.lateOneGuard\n");
  for(const layer of layers){
    const s=layer.phase;let body="";
    for(const family of ["full","dead"]){
      const rows=layer[family+"_rows"];
      body+="def "+family+"At"+s+" : List (List Nat) := "+json(rows)+"\n\n";
      body+="def "+family+"Tree"+s+" : PrefixTree :=\n  "+tree(rows)+"\n\n";
      body+="def "+family+"Forest"+s+" : Forest := .leaf "+family+"Tree"+s+"\n\n";
      body+="theorem "+family+"_members"+s+" : forestMembers "+family+"Forest"+s+"="+family+"At"+s+" := by\n  rfl\n\n";
    }
    if(s===36)body+="def initial36 : List (List Nat) := "+json(initial)+"\n\ndef live36 : List (List Nat) := "+json(live)+"\n\n";
    body+="#print axioms full_members"+s+"\n#print axioms dead_members"+s+"\n";
    add("Tree"+s,[prefix+"Guards"],body);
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
    add("Step"+s,[prefix+"Tree"+s,prefix+"Tree"+(s+1)],body);
  }
  const finite=[
    "theorem initial_full_cover :",
    "    initial36.all (fun q => decide (q∈fullAt36))=true := by",
    "  decide +kernel","",
    "theorem initial_partition :",
    "    initial36.all (fun q => decide (q∈deadAt36 ∨ q∈live36))=true := by",
    "  decide +kernel","",
    "theorem initial36_count : initial36.length=36 := by decide +kernel",
    "theorem dead36_count : deadAt36.length=22 := by decide +kernel",
    "theorem live36_count : live36.length=14 := by decide +kernel",
    "theorem terminal45_count : fullAt45.length=93 := by decide +kernel",
    "theorem dead_empty45 : deadAt45=[] := by rfl","",
    "#print axioms initial_full_cover","#print axioms initial_partition",
    "#print axioms initial36_count","#print axioms dead36_count",
    "#print axioms live36_count","#print axioms terminal45_count",
    "#print axioms dead_empty45",""
  ].join("\n");
  add("Finite",Array.from({length:9},(_,i)=>prefix+"Step"+(36+i)),finite);
  return {schema:"p196-code1-new36-through45-finite-render-v1",status:"SOURCE_ONLY_NATIVE_NOT_INVOKED",
    files,layers,partitions,initial36:initial,live36:live,dead_root_ids:[...deadIds],live_root_ids:[...liveIds],
    original_witnesses:data.witnesses,original_counts:data.counts,
    metadata_checks:"Stored node/edge/context/witness joins only; no arithmetic predicate or transition function evaluated.",
    counts:{files:files.length,partitions:partitions.length,full_rows:layers.reduce((a,l)=>a+l.full_rows.length,0),
      dead_rows:layers.reduce((a,l)=>a+l.dead_rows.length,0),witnesses:data.witnesses.length},
    forbidden_calls:{evaluator:0,transition:0,classifier:0,native:0}};
}
