function emitRemaining97Lean(payload, H, retain) {
  "use strict";
  const started = Date.now();
  const budget = {
    wall_ms: 60000, max_result_bytes: 134217728, max_files: 8192,
    max_file_bytes: 262144, max_total_bytes: 67108864,
    tree_rows: 16, tree_parts_per_module: 32,
    window_rows: 2, proof_parts_per_module: 32
  };
  const fixed = {
    input: {git_blob:"f090fabd808aa29397242c6299141840469b6357",bytes:564523,sha256:"6b87851b40bb48a1dddc3ab33ca9b2fd3962330e01a1b29f86fdde7e3c94df18"},
    program:"26a3eeb5a7023959dede252cb0c1f63bcc50aaa4",
    driver:"3cb15369a790ac5f391b7131b2cd06489de61ec3",
    boundary:"5f85e7fed24b4df333e25e0c876ac545a61cf3dd",
    defs:"9b066470aec655cc5fa2bed22ec2287a9f692633",
    consumer:"8621505b6493bf6cb368a0afb31cfeaf03518a75",
    support:{git_blob:"ad5d2367f99a7f5088b8e3fe7dfde854a5cdcf2a",bytes:1892,sha256:"3dabbdbf7a6c264091c65946360efc3320a9599bdd12bd25daa6974c17120b84"},
    retained_data:{git_blob:"b9cec3d32cbc90df810739f1ba371b8db809aa49",bytes:2211,sha256:"10c390ea871300bf7c6c27a97841802c003eb523932dbc021169b37879996dc1"},
    attempt:"remaining97-phase53-through69-01"
  };
  const files = [], paths = new Set(), declarations = [], projectionChecks = [];
  let totalBytes = 0, inputPin = null, resultPin = null, releasePin = null, executionPin = null, emitterPin = null;
  const NS = "W20ScalarT240.Terminal22Selected16Remaining97LateConcrete";
  const STEM = "P196.W20ScalarT240.Terminal22Selected16Remaining97Late";
  const BASE = "W20ScalarT240.Terminal22Selected16Remaining97Late";
  const assert = (v,m) => { if (!v) throw new Error(m); };
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const pinEq = (a,b) => !!a && !!b && a.git_blob === b.git_blob &&
    a.bytes === b.bytes && a.sha256 === b.sha256;
  const checkTime = () => assert(Date.now()-started <= budget.wall_ms,"EMITTER_WALL_LIMIT");
  const nat = x => Number.isSafeInteger(x) && x >= 0;
  const natRow = (q,n) => Array.isArray(q) && q.length === n &&
    q.every(x => nat(x) && x <= 18);
  const sortedIds = (xs,upper) => Array.isArray(xs) && xs.every((x,i) =>
    nat(x) && x < upper && (i === 0 || xs[i-1] < x));
  const depth = s => 13-Math.floor((s-21)/4);
  const key = q => q.join(",");
  const pkey = (s,q,c) => s+"|"+key(q)+"|"+c;
  const skey = n => n.phase+"|"+key(n.prefix)+"|"+
    (n.history === null ? "-" : n.history.z+","+n.history.u);
  const rowCompare = (a,b) => {
    for(let i=0;i<a.length;i++) if(a[i] !== b[i]) return a[i]-b[i];
    return 0;
  };
  const fmtRow = q => "["+q.join(",")+"]";
  const pad = n => String(n).padStart(4,"0");
  const split = (xs,size) => {
    const out=[];for(let i=0;i<xs.length;i+=size)out.push(xs.slice(i,i+size));return out;
  };
  const check = (label,v) => {
    assert(v,label);projectionChecks.push({label,pass:true});
  };
  function addFile(path,text,kind,module=null) {
    checkTime();
    assert(typeof text==="string" && text.endsWith("\n"),"FINAL_LF_REQUIRED");
    assert(!paths.has(path) && files.length<budget.max_files,"FILE_IDENTITY_OR_COUNT");
    const pin=H.pin(text);
    assert(pin.bytes<=budget.max_file_bytes,"EMITTED_FILE_LIMIT:"+path);
    assert(totalBytes+pin.bytes<=budget.max_total_bytes,"EMITTED_TOTAL_LIMIT");
    const item={path,kind,module,text,pin,status:"SOURCE_ONLY_NATIVE_PENDING"};
    files.push(item);paths.add(path);totalBytes+=pin.bytes;
    retain({stage:"EMITTED_FILE_RETAINED",item});
    return item;
  }
  function moduleText(module,imports,body,prints,opens) {
    return imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+NS+"\n"+
      "open "+opens+"\n"+
      "set_option autoImplicit false\nset_option Elab.async false\n"+
      "set_option maxHeartbeats 8000000\nset_option maxRecDepth 100000\n\n"+
      body.join("\n\n")+"\n\n"+
      prints.map(x=>"#print axioms "+x).join("\n")+
      (prints.length?"\n":"")+"end "+NS+"\n";
  }
  function addModule(suffix,imports,body,prints=[],opens="PrefixTreeMembership PrefixTreeForest") {
    const module=STEM+suffix;
    return addFile("source/"+module.replaceAll(".","/")+".lean.txt",
      moduleText(module,imports,body,prints,opens),"lean_source",module);
  }
  function decl(body,name,text,type,role) {
    body.push(text);
    declarations.push({qualified_name:NS+"."+name,name,type,role,full:text});
    return name;
  }
  function shape(xs) {
    if(xs.length===0)return {kind:"empty"};
    if(xs.length===1)return {kind:"leaf",value:xs[0]};
    const m=Math.floor(xs.length/2);
    return {kind:"join",left:shape(xs.slice(0,m)),right:shape(xs.slice(m))};
  }
  function appendExpr(t,leaf,empty="[]") {
    if(t.kind==="empty")return empty;
    if(t.kind==="leaf")return leaf(t.value);
    return "("+appendExpr(t.left,leaf,empty)+" ++ "+appendExpr(t.right,leaf,empty)+")";
  }
  function combineProof(t,leaf,join,empty) {
    if(t.kind==="empty")return empty;
    if(t.kind==="leaf")return leaf(t.value);
    return "("+join+" "+combineProof(t.left,leaf,join,empty)+" "+
      combineProof(t.right,leaf,join,empty)+")";
  }
  function treeTerm(rows) {
    if(rows.length===0)return ".empty";
    const m=Math.floor(rows.length/2);
    return "(.node "+treeTerm(rows.slice(0,m))+" "+fmtRow(rows[m])+" "+
      treeTerm(rows.slice(m+1))+")";
  }
  function forestTerm(t) {
    if(t.kind==="empty")return "(.leaf .empty)";
    if(t.kind==="leaf")return t.value.forest;
    return "(.join "+forestTerm(t.left)+" "+forestTerm(t.right)+")";
  }
  function boundedForest(body,tree,stem) {
    let serial=0;
    function weight(t) {
      return t.kind==="join" ? 1+weight(t.left)+weight(t.right) : 1;
    }
    function render(t) {
      if(weight(t)<=31)return forestTerm(t);
      const a=render(t.left),b=render(t.right),name=stem+"_"+pad(serial++);
      body.push("private def "+name+" : Forest := .join "+a+" "+b);
      return name;
    }
    return render(tree);
  }
  function addJson(path,value) {
    return addFile(path,JSON.stringify(value,null,2)+"\n","projection_metadata");
  }
  try {
    assert(typeof retain==="function" && H && typeof H.pin==="function","RETENTION_AND_PIN_API");
    assert(payload && typeof payload.input_text==="string" &&
      typeof payload.result_text==="string" && typeof payload.release_text==="string" &&
      typeof payload.execution_text==="string" && typeof payload.support_text==="string" &&
      typeof payload.retained_data_text==="string" && typeof payload.emitter_text==="string",
      "EXACT_TEXT_INPUTS_REQUIRED");
    assert(payload.result_text.length<=budget.max_result_bytes,"RAW_RESULT_CHARACTER_LIMIT");
    inputPin=H.pin(payload.input_text);resultPin=H.pin(payload.result_text);
    releasePin=H.pin(payload.release_text);executionPin=H.pin(payload.execution_text);
    emitterPin=H.pin(payload.emitter_text);
    check("fixed_input",pinEq(inputPin,fixed.input));
    check("bound_result",pinEq(resultPin,payload.result_pin) &&
      resultPin.bytes<=budget.max_result_bytes);
    check("bound_release",pinEq(releasePin,payload.release_pin));
    check("fixed_support",pinEq(H.pin(payload.support_text),fixed.support));
    check("fixed_retained_data",pinEq(H.pin(payload.retained_data_text),fixed.retained_data));
    const release=JSON.parse(payload.release_text);
    check("source_projection_release",
      release.schema==="p196-remaining97-saved-result-source-release-v1" &&
      release.status==="RELEASED_SOURCE_PROJECTION_ONLY" &&
      release.attempt===fixed.attempt && release.program===fixed.program &&
      release.driver===fixed.driver && release.boundary===fixed.boundary &&
      pinEq(release.input,inputPin) && pinEq(release.result,resultPin) &&
      pinEq(release.execution,executionPin) && pinEq(release.emitter,emitterPin) &&
      release.original_calls===1 && release.retries===0 &&
      release.adoptable===true && release.post_retention_checked===true);
    const input=JSON.parse(payload.input_text),r=JSON.parse(payload.result_text);
    check("complete_original_only",
      input.schema==="p196-late97-phase53-through69-input-v1" &&
      r.schema==="p196-late97-phase53-through69-result-v1" && r.status==="COMPLETE" &&
      r.progress.failure===null && r.progress.pending_physical_record===null &&
      r.progress.last_complete_phase===69 && eq(r.progress.pending_layer,[]));
    check("exact_scope",r.scope.source_phase===53 && r.scope.terminal_phase===69 &&
      r.scope.roots===97 && r.scope.linked_parent_incidences===1029 &&
      eq(r.scope.inlets,[0,1]) && eq(r.scope.history_sources,[53,55,56]) &&
      r.scope.history_forgotten_at===57 && eq(r.scope.limits,input.limits));
    check("unchanged_original_contexts",
      eq(r.root_context_groups,input.roots) && eq(r.context_table,input.context_table) &&
      eq(r.provenance,input.provenance));
    const retainedMatch=payload.retained_data_text.match(
      /def retained53 : List \(List Nat\) := (\[[^\n]+\])\n/);
    assert(retainedMatch,"EXACT_RETAINED_LITERAL_DECLARATION");
    check("canonical_initial_list",
      eq(JSON.parse(retainedMatch[1]),input.roots.map(x=>x.prefix)));
    check("complete_array_bounds",Array.isArray(r.nodes) && r.nodes.length<=30000 &&
      Array.isArray(r.edges) && r.edges.length<=60000 &&
      Array.isArray(r.physical_records) && r.physical_records.length<=60000 &&
      Array.isArray(r.layers) && r.layers.length===17 &&
      Array.isArray(r.root_summaries) && r.root_summaries.length===97 &&
      Array.isArray(r.witnesses) && r.witnesses.length<=97);
    const nodeKeys=new Set(),layerIds=new Map(),incomingRoots=r.nodes.map(()=>new Set()),
      incomingEdges=r.nodes.map(()=>[]),outgoing=r.nodes.map(()=>new Map());
    for(const [i,n] of r.nodes.entries()) {
      checkTime();
      assert(n.id===i && nat(n.phase) && 53<=n.phase && n.phase<=69 &&
        natRow(n.prefix,depth(n.phase)) && sortedIds(n.root_ids,97) &&
        n.root_ids.length>0,"NODE_SHAPE:"+i);
      if(54<=n.phase && n.phase<=56) {
        assert(n.history && [4,5,7].includes(n.history.z) &&
          (n.history.u===0||n.history.u===1),"EARLY_HISTORY:"+i);
      } else assert(n.history===null,"HISTORY_SCOPE:"+i);
      assert(!nodeKeys.has(skey(n)),"DUPLICATE_CONTEXTUAL_NODE:"+i);
      nodeKeys.add(skey(n));
      if(!layerIds.has(n.phase))layerIds.set(n.phase,[]);
      layerIds.get(n.phase).push(i);
    }
    for(let s=53;s<=69;s++)check("exact_layer_"+s,
      r.layers[s-53].phase===s && eq(r.layers[s-53].node_ids,layerIds.get(s)||[]));
    check("initial_nodes",r.nodes.length>=97 && input.roots.every((root,i)=>
      root.id===i && r.nodes[i].phase===53 && eq(r.nodes[i].prefix,root.prefix) &&
      eq(r.nodes[i].root_ids,[i])) && (layerIds.get(53)||[]).length===97);
    input.roots.forEach(x=>incomingRoots[x.id].add(x.id));
    const physicalKeys=new Set(),usedPhysical=new Set();
    let oldPhysical=0,newPhysical=0;
    for(const [i,p] of r.physical_records.entries()) {
      checkTime();
      assert(p.id===i && nat(p.phase) && 53<=p.phase && p.phase<=68 &&
        (p.eta===0||p.eta===1) && natRow(p.source_prefix,depth(p.phase)) &&
        natRow(p.raw,depth(p.phase)) && natRow(p.destination,depth(p.phase+1)) &&
        p.key===pkey(p.phase,p.source_prefix,p.eta) && !physicalKeys.has(p.key),
        "PHYSICAL_IDENTITY:"+i);
      assert(p.partial_edge && typeof p.partial_edge.value==="boolean" &&
        p.target_guard && typeof p.target_guard.value==="boolean",
        "SAVED_PHYSICAL_FLAGS:"+i);
      physicalKeys.add(p.key);
      if(p.origin?.kind==="SAVED_OLD162") {
        assert(p.origin.result===input.provenance.prior_result &&
          nat(p.origin.record_id)&&p.origin.record_id<7454 &&
          p.origin.edge_id===p.origin.record_id,"OLD_PHYSICAL_LOCATOR:"+i);
        oldPhysical++;
      } else {
        assert(p.origin?.kind==="NEW_PHYSICAL_EVALUATION","PHYSICAL_ORIGIN:"+i);
        newPhysical++;
      }
    }
    for(const [i,e] of r.edges.entries()) {
      checkTime();
      assert(e.id===i && nat(e.source_id) && e.source_id<r.nodes.length &&
        (e.eta===0||e.eta===1) && nat(e.physical_record_id) &&
        e.physical_record_id<r.physical_records.length,"EDGE_IDENTITY:"+i);
      const n=r.nodes[e.source_id],p=r.physical_records[e.physical_record_id],g=e.source_guard;
      assert(n.phase<69 && e.phase===n.phase && p.phase===n.phase &&
        p.eta===e.eta && eq(p.source_prefix,n.prefix) && !outgoing[n.id].has(e.eta),
        "SAVED_EDGE_SOURCE:"+i);
      assert(g && typeof g.value==="boolean","SAVED_SOURCE_FLAG:"+i);
      if(n.phase===53)assert(g.kind==="SOURCE53" && g.z===n.prefix[2] &&
        (g.u===0||g.u===1),"SOURCE53_CONTEXT:"+i);
      else if(n.phase===54)assert(g.kind==="UNRESTRICTED54" && g.value===true &&
        g.z===n.history.z && g.u===n.history.u,"SOURCE54_CONTEXT:"+i);
      else if(n.phase===55)assert(g.kind==="HISTORY55" &&
        g.z===n.history.z && g.u===n.history.u && (g.v===0||g.v===1),
        "SOURCE55_CONTEXT:"+i);
      else if(n.phase===56)assert(g.kind==="HISTORY56" &&
        g.z===n.history.z && g.u===n.history.u && (g.w===0||g.w===1),
        "SOURCE56_CONTEXT:"+i);
      else assert(g.kind==="AFTER_WINDOW" && g.value===true,"POST_WINDOW_CONTEXT:"+i);
      const carried=p.partial_edge.value && p.target_guard.value && g.value;
      assert(e.carried_all_source_roots===carried &&
        (carried ? nat(e.target_id)&&e.target_id<r.nodes.length : e.target_id===null),
        "SAVED_FLAG_JOIN:"+i);
      outgoing[n.id].set(e.eta,e);usedPhysical.add(p.id);
      if(carried) {
        const t=r.nodes[e.target_id];
        const h=n.phase===53?{z:g.z,u:g.u}:n.phase<56?n.history:null;
        assert(t.phase===n.phase+1 && eq(t.prefix,p.destination) && eq(t.history,h),
          "SAVED_EDGE_TARGET:"+i);
        for(const root of n.root_ids)incomingRoots[t.id].add(root);
        incomingEdges[t.id].push(i);
      }
    }
    check("both_bits_complete",r.nodes.every(n=>n.phase===69 ?
      outgoing[n.id].size===0 : outgoing[n.id].size===2 &&
      outgoing[n.id].has(0) && outgoing[n.id].has(1)));
    check("every_physical_record_used",usedPhysical.size===r.physical_records.length);
    check("same_root_propagation",r.nodes.every(n=>
      eq(n.root_ids,[...incomingRoots[n.id]].sort((a,b)=>a-b))));
    const terminal=r.nodes.filter(n=>n.phase===69),deadIds=[],liveIds=[];
    for(const [i,x] of r.root_summaries.entries()) {
      const root=input.roots[i],termIds=terminal.filter(n=>n.root_ids.includes(i)).map(n=>n.id);
      const last=r.nodes.reduce((a,n)=>n.root_ids.includes(i)?Math.max(a,n.phase):a,53);
      assert(x.root===i && x.source_terminal53_node_id===root.source_terminal53_node_id &&
        eq(x.prefix,root.prefix) && eq(x.parent_incidence_ids,root.context_ids) &&
        eq(x.terminal_ids,termIds) && x.last_reachable_phase===last &&
        x.status===(termIds.length?"SURVIVES_THROUGH69":"DEAD_BY69"),
        "SAVED_ROOT_SUMMARY:"+i);
      (termIds.length?liveIds:deadIds).push(i);
    }
    const witnessed=new Set();let parentWitnesses=0;
    for(const [i,w] of r.witnesses.entries()) {
      assert(w.id===i && nat(w.root)&&w.root<97 && nat(w.terminal_id) &&
        w.terminal_id<r.nodes.length && r.nodes[w.terminal_id].phase===69 &&
        eq(w.terminal_prefix,r.nodes[w.terminal_id].prefix) &&
        Array.isArray(w.edge_ids)&&w.edge_ids.length===16 &&
        eq(w.parent_incidence_ids,input.roots[w.root].context_ids) &&
        w.source_terminal53_node_id===input.roots[w.root].source_terminal53_node_id,
        "SAVED_WITNESS_IDENTITY:"+i);
      let at=w.root;
      for(let j=0;j<16;j++) {
        const id=w.edge_ids[j],e=r.edges[id];
        assert(nat(id)&&e&&e.source_id===at&&e.phase===53+j &&
          e.carried_all_source_roots===true && e.target_id!==null &&
          r.nodes[at].root_ids.includes(w.root),"SAVED_WITNESS_EDGE:"+i+":"+j);
        at=e.target_id;
      }
      assert(at===w.terminal_id && r.nodes[at].root_ids.includes(w.root),
        "SAVED_WITNESS_TERMINAL:"+i);
      const pair=w.root+"|"+w.terminal_id;
      assert(!witnessed.has(pair),"DUPLICATE_SAVED_WITNESS:"+i);
      witnessed.add(pair);parentWitnesses+=w.parent_incidence_ids.length;
    }
    check("complete_saved_witness_pairs",terminal.every(n=>n.root_ids.every(root=>
      witnessed.has(root+"|"+n.id))) &&
      witnessed.size===terminal.reduce((a,n)=>a+n.root_ids.length,0));
    check("saved_counts",r.counts.contextual_nodes===r.nodes.length &&
      r.counts.bit_obligations_attempted===r.edges.length &&
      r.counts.bit_obligations_completed===r.edges.length &&
      r.counts.unique_physical_records===r.physical_records.length &&
      r.counts.new_physical_evaluations===newPhysical &&
      r.counts.saved_old162_records===oldPhysical &&
      r.counts.repeated_physical_context_uses===r.edges.length-r.physical_records.length &&
      r.counts.carried_edges===r.edges.filter(e=>e.target_id!==null).length &&
      r.counts.terminal_nodes===terminal.length && r.counts.surviving_roots===liveIds.length &&
      r.counts.dead_roots===deadIds.length && r.counts.terminal_root_witnesses===r.witnesses.length &&
      r.counts.terminal_parent_incidence_witnesses===parentWitnesses);
    const deadSet=new Set(deadIds),phasePools=[];
    for(let s=57;s<=69;s++) {
      const m=new Map();
      for(const id of layerIds.get(s)||[]) {
        const n=r.nodes[id],k=key(n.prefix);
        if(!m.has(k))m.set(k,{phase:s,prefix:n.prefix,node_ids:[],root_ids:new Set(),dead:false});
        const a=m.get(k);a.node_ids.push(id);
        for(const root of n.root_ids)a.root_ids.add(root);
        if(n.root_ids.some(root=>deadSet.has(root)))a.dead=true;
      }
      const rows=[...m.values()].sort((a,b)=>rowCompare(a.prefix,b.prefix)).map(a=>({
        phase:a.phase,prefix:a.prefix,node_ids:a.node_ids,
        root_ids:[...a.root_ids].sort((x,y)=>x-y),dead:a.dead}));
      phasePools.push({phase:s,dead:rows.filter(a=>a.dead),extra:rows.filter(a=>!a.dead)});
    }
    check("dead69_empty",phasePools[12].dead.length===0);
    retain({stage:"SAVED_RESULT_BINDING_COMPLETE",input:inputPin,result:resultPin,
      release:releasePin,execution:executionPin,checks:projectionChecks.length,
      predicate_evaluations:0,query_calls:0,native_calls:0});
    addFile("source/"+(STEM+"FiniteSupport").replaceAll(".","/")+".lean.txt",
      payload.support_text,"lean_source",STEM+"FiniteSupport");
    const sourceBody=[],sourcePrints=[],sourcePlans={dead:[],live:[]};
    for(const root of input.roots)sourceBody.push(
      "private def sourceRow"+pad(root.id)+" : List Nat := "+fmtRow(root.prefix));
    decl(sourceBody,"srcs53","def srcs53 : List (List Nat) := ["+
      input.roots.map(x=>"sourceRow"+pad(x.id)).join(",")+"]",
      "List (List Nat)","exact_original_source_order");
    for(const [tag,ids] of [["dead",deadIds],["live",liveIds]]) {
      for(const [i,group] of split(ids,budget.window_rows).entries()) {
        const name=tag+"SourcePart"+pad(i);
        decl(sourceBody,name,"def "+name+" : List (List Nat) := ["+
          group.map(id=>"sourceRow"+pad(id)).join(",")+"]","List (List Nat)","window_source_part");
        sourcePlans[tag].push({name,root_ids:group});
      }
      const name=tag==="dead"?"dead53":"surviving53";
      decl(sourceBody,name,"def "+name+" : List (List Nat) := "+
        appendExpr(shape(sourcePlans[tag]),v=>v.name),"List (List Nat)","saved_root_partition");
    }
    decl(sourceBody,"srcs53_eq_retained53",
      "theorem srcs53_eq_retained53 :\n    srcs53 = Terminal22Selected16Phase53FourGuard.retained53 := by\n  rfl",
      "srcs53 = Terminal22Selected16Phase53FourGuard.retained53","canonical_input_identity");
    decl(sourceBody,"source_partition_checked",
      "theorem source_partition_checked :\n    srcs53.all (fun q => decide (q ∈ dead53 ∨ q ∈ surviving53)) = true := by\n  decide +kernel",
      "srcs53.all (fun q => decide (q ∈ dead53 ∨ q ∈ surviving53)) = true","finite_source_membership_partition");
    sourcePrints.push("srcs53_eq_retained53","source_partition_checked");
    addModule("Source",["P196.W20ScalarT240.PrefixTreeForest",
      "P196.W20ScalarT240.Terminal22Selected16Phase53FourGuardData"],
      sourceBody,sourcePrints);
    const partPlans=[],literalModules=[],poolBindings=[];
    for(const pool of phasePools)for(const tag of ["dead","extra"]) {
      for(const [i,rows] of split(pool[tag],budget.tree_rows).entries()) {
        const stem=tag+"Part"+pool.phase+"_"+pad(i),tree=stem+"Tree";
        const forest=stem+"Forest";
        partPlans.push({phase:pool.phase,tag,name:stem,tree,forest,rows,
          theorem:tag+"StepPart"+pool.phase+"_"+pad(i)});
      }
    }
    for(const [groupIndex,group] of split(partPlans,budget.tree_parts_per_module).entries()) {
      const body=[];
      for(const part of group) {
        body.push("private def "+part.tree+" : PrefixTree := "+treeTerm(part.rows.map(x=>x.prefix)));
        decl(body,part.forest,"def "+part.forest+" : Forest := .leaf "+part.tree,
          "Forest","shared_physical_literal_tree");
        decl(body,part.name,"def "+part.name+" : List (List Nat) := forestMembers "+part.forest,
          "List (List Nat)","physical_source_part");
        for(const row of part.rows)poolBindings.push({...row,part:part.name,forest:part.forest});
      }
      const suffix="Literals"+pad(groupIndex);
      literalModules.push(STEM+suffix);
      addModule(suffix,["P196.W20ScalarT240.PrefixTreeForest"],body);
    }
    const dataBody=[],phaseShapes={};
    for(let s=57;s<=69;s++) {
      phaseShapes[s]={};
      for(const tag of ["dead","extra"]) {
        const parts=partPlans.filter(x=>x.phase===s && x.tag===tag),t=shape(parts);
        phaseShapes[s][tag]=t;
        const forest=tag+"Forest"+s,at=tag+"At"+s;
        decl(dataBody,forest,"def "+forest+" : Forest := "+
          boundedForest(dataBody,t,forest+"Chunk"),"Forest","phase_physical_forest");
        decl(dataBody,at,"def "+at+" : List (List Nat) := forestMembers "+forest,
          "List (List Nat)","phase_physical_members");
      }
      decl(dataBody,"fullForest"+s,
        "def fullForest"+s+" : Forest := .join deadForest"+s+" extraForest"+s,
        "Forest","shared_dead_and_extra_union");
      decl(dataBody,"fullAt"+s,
        "def fullAt"+s+" : List (List Nat) := forestMembers fullForest"+s,
        "List (List Nat)","full_phase_members");
    }
    addModule("Data",[STEM+"Source",...literalModules],dataBody);
    const proofModules=[],windowProofs={dead:[],live:[]};
    for(const tag of ["dead","live"]) {
      const target=tag==="dead"?"deadForest57":"fullForest57";
      const groups=split(sourcePlans[tag],budget.proof_parts_per_module);
      for(const [gi,group] of groups.entries()) {
        const body=[],prints=[];
        for(const part of group) {
          const name=part.name+"Window";
          decl(body,name,"theorem "+name+" :\n    windowClaim "+part.name+" "+target+
            " := by\n  unfold windowClaim\n  decide +kernel",
            "windowClaim "+part.name+" "+target,"four_actual_inlets_finite_implication");
          prints.push(name);windowProofs[tag].push({...part,theorem:name});
        }
        const suffix="Window"+(tag==="dead"?"Dead":"Live")+"Parts"+pad(gi);
        proofModules.push(STEM+suffix);
        addModule(suffix,[STEM+"Data",STEM+"FiniteSupport"],body,prints,
          "PrefixTreeMembership PrefixTreeForest Terminal22Selected16Remaining97Late");
      }
    }
    const wb=[],wp=[];
    for(const tag of ["dead","live"]) {
      const name=tag==="dead"?"windowDead":"windowLive",
        src=tag==="dead"?"dead53":"surviving53",
        dst=tag==="dead"?"deadForest57":"fullForest57",
        t=shape(windowProofs[tag]);
      const proof=t.kind==="empty"?"by\n  unfold windowClaim\n  intro c53 c54 c55 c56\n  rfl":
        combineProof(t,v=>v.theorem,
          "Terminal22Selected16Remaining97LateFiniteSupport.window_append_sources _ _ _",
          "(by unfold windowClaim; intro c53 c54 c55 c56; rfl)");
      decl(wb,name,"theorem "+name+" : windowClaim "+src+" "+dst+" := "+proof,
        "windowClaim "+src+" "+dst,"window_part_assembly");
      wp.push(name);
    }
    decl(wb,"windowFull",
      "theorem windowFull : windowClaim srcs53 fullForest57 := by\n"+
      "  exact Terminal22Selected16Remaining97LateFiniteSupport.window_of_cover\n"+
      "    srcs53 dead53 surviving53 fullForest57 source_partition_checked\n"+
      "    (Terminal22Selected16Remaining97LateFiniteSupport.window_extend_right\n"+
      "      dead53 deadForest57 extraForest57 windowDead) windowLive",
      "windowClaim srcs53 fullForest57","original_order_window_cover");
    wp.push("windowFull");
    addModule("Window",[STEM+"Data",STEM+"FiniteSupport",...proofModules],wb,wp,
      "PrefixTreeMembership PrefixTreeForest Terminal22Selected16Remaining97Late");
    const stepModules=[],stepPartBinding=[];
    for(let s=57;s<=68;s++) {
      const allParts=partPlans.filter(x=>x.phase===s),groupModules=[];
      for(const [gi,group] of split(allParts,budget.proof_parts_per_module).entries()) {
        const body=[],prints=[];
        for(const part of group) {
          const dst=(part.tag==="dead"?"deadForest":"fullForest")+(s+1);
          const type="forestStepClaim "+s+" "+part.name+" "+dst+
            " (LatePrefixTransport.headGuard "+(s+1)+")";
          decl(body,part.theorem,"theorem "+part.theorem+" :\n    "+type+
            " := by\n  unfold forestStepClaim\n  decide +kernel",type,
            "both_actual_inlets_full_partial_edge_and_head_guard");
          prints.push(part.theorem);
          stepPartBinding.push({phase:s,source_part:part.name,theorem:part.theorem,
            destination:dst,node_ids:part.rows.flatMap(x=>x.node_ids)});
        }
        const suffix="Step"+s+"Parts"+pad(gi);groupModules.push(STEM+suffix);
        addModule(suffix,[STEM+"Data","P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards"],
          body,prints);
      }
      const body=[],prints=[];
      for(const tag of ["dead","extra"]) {
        const dst=(tag==="dead"?"deadForest":"fullForest")+(s+1),
          name="step"+(tag==="dead"?"Dead":"Extra")+s,
          type="forestStepClaim "+s+" "+tag+"At"+s+" "+dst+
            " (LatePrefixTransport.headGuard "+(s+1)+")";
        const t=phaseShapes[s][tag];
        const proof=t.kind==="empty"?"by\n  unfold forestStepClaim\n  intro c\n  rfl":
          combineProof(t,v=>v.theorem,
            "PrefixTreeForest.append_sources "+s+" _ _ "+dst+
              " (LatePrefixTransport.headGuard "+(s+1)+")",
            "(by unfold forestStepClaim; intro c; rfl)");
        decl(body,name,"theorem "+name+" :\n    "+type+" := "+proof,type,"step_part_assembly");
        prints.push(name);
      }
      const type="forestStepClaim "+s+" fullAt"+s+" fullForest"+(s+1)+
        " (LatePrefixTransport.headGuard "+(s+1)+")";
      decl(body,"stepFull"+s,"theorem stepFull"+s+" :\n    "+type+" := by\n"+
        "  exact PrefixTreeForest.append_sources "+s+" deadAt"+s+" extraAt"+s+
        " fullForest"+(s+1)+" (LatePrefixTransport.headGuard "+(s+1)+")\n"+
        "    (PrefixTreeForest.extend_right "+s+" deadAt"+s+" deadForest"+(s+1)+
        " extraForest"+(s+1)+"\n"+
        "      (LatePrefixTransport.headGuard "+(s+1)+") stepDead"+s+") stepExtra"+s,
        type,"reuse_dead_step_in_full_forest");
      prints.push("stepFull"+s);
      const suffix="Step"+s;stepModules.push(STEM+suffix);
      addModule(suffix,[STEM+"Data","P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards",...groupModules],body,prints);
    }
    const fb=[],fp=[];
    for(const tag of ["dead","full"]) {
      const name=tag+"Forests";
      decl(fb,name,"def "+name+" : Nat → Forest\n"+
        Array.from({length:13},(_,i)=>"  | "+(57+i)+" => "+tag+"Forest"+(57+i)).join("\n")+
        "\n  | _ => .leaf .empty","Nat → Forest","closed_phase_dispatch");
      const theorem=tag+"NextSteps",type="∀ s : Nat, 57 ≤ s → s ≤ 68 →\n"+
        "    forestStepClaim s (forestMembers ("+name+" s)) ("+name+" (s+1))\n"+
        "      (LatePrefixTransport.headGuard (s+1))";
      decl(fb,theorem,"theorem "+theorem+" : "+type+" := by\n"+
        "  intro s hs0 hs1\n  have hs : "+
        Array.from({length:12},(_,i)=>"s = "+(57+i)).join(" ∨ ")+" := by omega\n"+
        "  rcases hs with "+Array.from({length:12},()=> "rfl").join(" | ")+"\n"+
        Array.from({length:12},(_,i)=>"  · exact step"+(tag==="dead"?"Dead":"Full")+(57+i)).join("\n"),
        type,"twelve_complete_step_dispatch");
      fp.push(theorem);
      const cert=tag+"Certificate",src=tag==="dead"?"dead53":"srcs53";
      decl(fb,cert,"def "+cert+" : Certificate "+src+" where\n"+
        "  forests := "+name+"\n  firstWindow := "+(tag==="dead"?"windowDead":"windowFull")+
        "\n  nextSteps := "+theorem,"Certificate "+src,"concrete_finite_certificate");
    }
    decl(fb,"dead69_empty","theorem dead69_empty :\n    forestMembers (deadCertificate.forests 69) = [] := by\n  rfl",
      "forestMembers (deadCertificate.forests 69) = []","literal_negative_terminal_emptiness");
    fp.push("dead69_empty");
    addModule("Finite",[STEM+"Consumer",STEM+"Window",...stepModules],fb,fp,
      "PrefixTreeMembership PrefixTreeForest Terminal22Selected16Remaining97Late");
    const ab=[],ap=[];
    const common="    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)\n"+
      "    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw5 : 5 ≤ width)\n";
    function actual(name,type,proof,role) {
      decl(ab,name,"theorem "+name+"\n"+type+" := by\n"+proof,type,role);ap.push(name);
    }
    actual("caps_full_endpoint69",common+
      "    (hentry : (rows.getD (b+53) []).take 5 ∈ srcs53) :\n"+
      "    (rows.getD (b+69) []).take 1 ∈ fullAt69",
      "  exact "+BASE+".caps_endpoint69 srcs53 fullCertificate width rows hc b hb hw5 hentry",
      "same_actual_full_endpoint");
    actual("caps_dead53_excluded",common+
      "    (hentry : (rows.getD (b+53) []).take 5 ∈ dead53) : False",
      "  exact "+BASE+".caps_empty69_excluded dead53 deadCertificate dead69_empty\n"+
      "    width rows hc b hb hw5 hentry","same_actual_negative_source_exclusion");
    actual("caps_surviving53_cover",common+
      "    (hentry : (rows.getD (b+53) []).take 5 ∈ srcs53) :\n"+
      "    (rows.getD (b+53) []).take 5 ∈ surviving53",
      "  have hp := of_decide_eq_true (List.all_eq_true.mp source_partition_checked _ hentry)\n"+
      "  rcases hp with hd | hl\n"+
      "  · exact False.elim (caps_dead53_excluded width rows hc b hb hw5 hd)\n"+
      "  · exact hl","explicit_unresolved_source_cover");
    actual("caps_retained_endpoint69",common+
      "    (hentry : (rows.getD (b+53) []).take 5 ∈\n"+
      "      Terminal22Selected16Phase53FourGuard.retained53) :\n"+
      "    (rows.getD (b+69) []).take 1 ∈ fullAt69",
      "  apply caps_full_endpoint69 width rows hc b hb hw5\n"+
      "  simpa only [srcs53_eq_retained53] using hentry","canonical_same_actual_endpoint");
    actual("caps_retained_surviving53_cover",common+
      "    (hentry : (rows.getD (b+53) []).take 5 ∈\n"+
      "      Terminal22Selected16Phase53FourGuard.retained53) :\n"+
      "    (rows.getD (b+53) []).take 5 ∈ surviving53",
      "  apply caps_surviving53_cover width rows hc b hb hw5\n"+
      "  simpa only [srcs53_eq_retained53] using hentry","canonical_unresolved_source_cover");
    if(liveIds.length===0) {
      decl(ab,"surviving53_empty","theorem surviving53_empty : surviving53 = [] := by\n  rfl",
        "surviving53 = []","conditional_on_saved_empty_terminal_partition");ap.push("surviving53_empty");
      actual("caps_retained53_excluded",common+
        "    (hentry : (rows.getD (b+53) []).take 5 ∈\n"+
        "      Terminal22Selected16Phase53FourGuard.retained53) : False",
        "  have hm := caps_retained_surviving53_cover width rows hc b hb hw5 hentry\n"+
        "  rw [surviving53_empty] at hm\n  simp at hm","only_emitted_for_empty_survivor_literal_list");
    }
    addModule("Actual",[STEM+"Finite"],ab,ap,
      "ExceptionalPrefix PrefixTreeMembership PrefixTreeForest Terminal22Selected16Remaining97Late");
    const fileIndex=files.map(({text,...x})=>x);
    const sourceBindings={
      schema:"p196-remaining97-emitted-source-bindings-v1",input:inputPin,result:resultPin,
      release:releasePin,execution:executionPin,
      initial:{original_order:input.roots.map(x=>x.id),dead_root_ids:deadIds,
        surviving_root_ids:liveIds,parts:sourcePlans,root_context_groups:input.roots,
        context_table:input.context_table},
      early_window:{source_phases:[53,54,55,56],history_forgotten_at:57,
        nodes:r.nodes.filter(n=>n.phase<=56),
        edges:r.edges.filter(e=>e.phase<=56).map(e=>({
          edge_id:e.id,source_id:e.source_id,eta:e.eta,source_guard:e.source_guard,
          physical_record_id:e.physical_record_id,target_id:e.target_id})),
        proof_scope:"Every Fin2^4 implication is retained in Lean; no saved branch absence is assumed."},
      phases:phasePools.map(p=>({phase:p.phase,dead_rows:p.dead.length,extra_rows:p.extra.length})),
      physical_literal_bindings:poolBindings,step_parts:stepPartBinding,
      complete_saved_witnesses:r.witnesses,
      remaining69:terminal.map(n=>({node_id:n.id,prefix:n.prefix,root_ids:n.root_ids})),
      source_qualification:"SOURCE_ONLY_NATIVE_PENDING",
      survivor_qualification:"Every saved phase69 survivor remains unresolved beyond69.",
      predicates_evaluated:0,queries_invoked:0,native_invocations:0
    };
    const bindingText=JSON.stringify(sourceBindings)+"\n",bindingPin=H.pin(bindingText);
    const bindingParts=[];
    for(let i=0;i<bindingText.length;i+=200000) {
      const part=addFile("bindings/part_"+pad(bindingParts.length)+".txt",
        bindingText.slice(i,Math.min(i+200000,bindingText.length))+
          (Math.min(i+200000,bindingText.length)===bindingText.length?"":"\n"),
        "lossless_binding_text_part");
      bindingParts.push({index:bindingParts.length,path:part.path,...part.pin,
        source_char_start:i,source_char_end:Math.min(i+200000,bindingText.length),
        remove_one_transport_lf:Math.min(i+200000,bindingText.length)!==bindingText.length});
    }
    addJson("BINDINGS_TRANSPORT.json",{schema:"p196-exact-text-slices-v1",
      logical:bindingPin,encoding:"UTF-8",parts:bindingParts,
      reconstruction:"For each ordered part, remove exactly one final LF iff remove_one_transport_lf, then concatenate."});
    addJson("SOURCE_INDEX.json",{schema:"p196-remaining97-emitted-source-index-v1",
      source_status:"NOT_INVOKED",input:inputPin,result:resultPin,files:fileIndex,
      logical_binding:bindingPin,source_modules:fileIndex.filter(x=>x.kind==="lean_source").length,
      public_semantic_records:declarations.length,private_tree_rows_max:16,
      physical_rows_deduplicated_after:57,
      zero_evaluation:{query:0,physical:0,temporal_guard:0,lean:0}});
    const generatedOwn=[];
    for(const f of files.filter(x=>x.kind==="lean_source")) {
      const matches=[...f.text.matchAll(/^(private )?(def|theorem|abbrev|structure) ([A-Za-z0-9_]+)/gm)];
      for(let i=0;i<matches.length;i++) {
        const m=matches[i],start=m.index;
        let end=i+1<matches.length?matches[i+1].index:f.text.length;
        const tail=f.text.slice(start,end),stop=tail.search(/^#print axioms |^end /m);
        if(stop>=0)end=start+stop;
        while(end>start&&/\s/.test(f.text[end-1]))end--;
        const full=f.text.slice(start,end),candidates=[];
        const assign=full.indexOf(":=");
        if(assign>=0)candidates.push({at:assign,sep:":="});
        const where=full.search(/\bwhere\n/);
        if(where>=0)candidates.push({at:where,sep:"where"});
        const equations=full.search(/\n  \|/);
        if(equations>=0)candidates.push({at:equations,sep:"\n"});
        assert(candidates.length>0,"GENERATED_DECLARATION_SEPARATOR:"+m[3]);
        candidates.sort((a,b)=>a.at-b.at);
        const c=candidates[0],type=full.slice(0,c.at),body=full.slice(c.at+c.sep.length);
        assert(type+c.sep+body===full,"GENERATED_DECLARATION_RECONSTRUCTION");
        const namespace=f.module===STEM+"FiniteSupport"?
          "W20ScalarT240.Terminal22Selected16Remaining97LateFiniteSupport":NS;
        generatedOwn.push({name:m[3],qualified_name:namespace+"."+m[3],
          kind:m[2],visibility:m[1]?"private":"public",source_file:f.path,
          module:f.module,source:f.pin,
          span:{start_byte:H.utf8(f.text.slice(0,start)).length,
            end_byte:H.utf8(f.text.slice(0,end)).length},
          full,type,separator:c.sep,body,
          full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)});
      }
    }
    const declText=JSON.stringify({schema:"p196-remaining97-generated-declarations-v1",
      records:generatedOwn,public_semantic_mapping:declarations,
      qualification:"Complete private and public source declarations; private qualified names are source spellings, not mangled kernel identities; no Lean invocation."})+"\n";
    const declPin=H.pin(declText),declParts=[];
    for(let i=0;i<declText.length;i+=200000) {
      const end=Math.min(i+200000,declText.length);
      const part=addFile("api/part_"+pad(declParts.length)+".txt",
        declText.slice(i,end)+(end===declText.length?"":"\n"),"complete_declaration_text_part");
      declParts.push({index:declParts.length,path:part.path,...part.pin,
        source_char_start:i,source_char_end:end,remove_one_transport_lf:end!==declText.length});
    }
    addJson("GENERATED_API_TRANSPORT.json",{schema:"p196-exact-text-slices-v1",
      logical:declPin,encoding:"UTF-8",parts:declParts,
      reconstruction:"For each ordered part, remove exactly one final LF iff remove_one_transport_lf, then concatenate.",
      qualification:"Complete generated private and public declarations, exact source intervals, type/body reconstruction and pins."});
    addJson("PROJECTION_CHECKS.json",{schema:"p196-remaining97-saved-projection-checks-v1",
      checks:projectionChecks,counts:{checks:projectionChecks.length,
        contextual_nodes:r.nodes.length,edges:r.edges.length,physical_records:r.physical_records.length,
        initial_roots:97,parent_incidences:1029,dead_roots:deadIds.length,
        surviving_roots:liveIds.length,terminal_nodes:terminal.length,
        saved_witnesses:r.witnesses.length,expanded_parent_witnesses:parentWitnesses},
      scope:"Stored identities, booleans, edges, ancestry, literal partition and source projection only.",
      physical_evaluations:0,guard_evaluations:0,query_calls:0,native_calls:0});
    checkTime();
    const outcome={schema:"p196-remaining97-lean-emission-outcome-v1",
      status:"SOURCE_ONLY_EMITTED_NATIVE_PENDING",input:inputPin,result:resultPin,
      release:releasePin,execution:executionPin,files,total_utf8_bytes:totalBytes,
      generated_semantic_records:declarations.length,generated_all_declarations:generatedOwn.length,
      emitter:emitterPin,original_adoption:"Attested by the exact parent release; no process authentication or replay in this emitter.",
      raw_result_untouched:true,dead_roots:deadIds.length,surviving_roots:liveIds.length,
      terminal_rows:terminal.length,predicate_evaluations:0,query_calls:0,native_calls:0,
      elapsed_ms:Date.now()-started};
    retain({stage:"EMISSION_PROVISIONAL_BEFORE_FINAL_RETENTION",
      post_retention_checked:false,outcome});
    assert(Date.now()-started<=budget.wall_ms,"EMITTER_POST_RETENTION_WALL_LIMIT");
    return {...outcome,post_retention_checked:true,elapsed_ms:Date.now()-started};
  } catch(error) {
    const outcome={schema:"p196-remaining97-lean-emission-outcome-v1",
      status:"EMISSION_FAILED_PARTIAL_SOURCES_RETAINED",input:inputPin,result:resultPin,
      release:releasePin,execution:executionPin,files,total_utf8_bytes:totalBytes,
      failure:String(error?.message||error),elapsed_ms:Date.now()-started,
      predicate_evaluations:0,query_calls:0,native_calls:0};
    try { retain({stage:"EMISSION_FAILURE_RETAINED",outcome}); }
    catch(retentionError) { outcome.retention_failure=String(retentionError?.message||retentionError); }
    return outcome;
  }
}
