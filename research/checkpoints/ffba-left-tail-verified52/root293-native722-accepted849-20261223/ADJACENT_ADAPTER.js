function buildAdjacentOneThreeOriginMatrix(input, hash) {
  "use strict";
  const GRAPH = {git_blob:"a50bba1cafdbda80422e7e3fa462730ea1e62128",bytes:4976322,sha256:"351e68ef8b14fc08389eb169ab68e4ec5b344774859f515a2871a3af8ee94a0d"};
  const ORIGINAL = {git_blob:"f7cfb5c0ebb068c1f184187fe02ab12659c104a9",bytes:6247286,sha256:"ebbdc48d3eb6cdfe4fc6354a5d787eba1f5bae66d95f3f6ec851fbf497031ae7"};
  const MASK = {git_blob:"b13a08b927816d512bda85f2f0b173a4a4d10e8f",bytes:1494724,sha256:"3fc1b5f350a48db81a19bb2c14fcc6023da07527a7fb14af1398c98274728816"};
  const PREDICATE = {git_blob:"40ba6680db858ad8e000a4bcd8f17a8fc1c1dd41",bytes:13339,sha256:"7507b4d49130ef83b20951e530c0ebbdeb90c7cc6762bf4a1c9c9db0acf4e38a"};
  const CUT = 10;
  const ensure = (ok,message) => { if (!ok) throw Error(message); };
  const nat = x => Number.isSafeInteger(x) && x >= 0;
  const bit = x => x === 0 || x === 1;
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const wordKey = x => JSON.stringify(x);
  const sameId = (a,b) => !!a && !!b && a.git_blob===b.git_blob && a.bytes===b.bytes && a.sha256===b.sha256;
  ensure(input && hash && typeof hash.id==="function", "Input and pinned hash.id required");
  ensure(typeof input.graph_text==="string" && typeof input.predicate_source_text==="string", "Exact graph and predicate source text required");
  ensure(sameId(hash.id(input.graph_text),GRAPH), "Graph identity mismatch");
  ensure(sameId(hash.id(input.predicate_source_text),PREDICATE), "Predicate source identity mismatch");
  const graph = JSON.parse(input.graph_text);
  ensure(graph.schema==="p196-q1-endpoint-origin-upward-filter/v1", "Expected the once-filtered graph schema");
  ensure(graph.status==="COMPUTATIONAL_ONLY_NECESSARY_SAME_WORD_GRAPH", "Graph scope mismatch");
  ensure(sameId(graph.source_graph,ORIGINAL), "Original sparse graph identity mismatch");
  ensure(sameId(graph.input_identities.mask,MASK), "Preceding complete-origin mask identity mismatch");
  function word(w,label) {
    ensure(Array.isArray(w) && w.length===CUT && w.every(x=>nat(x)&&x<=18), label+" must be a bounded ten-cell word");
  }
  function positions(a,n,label) {
    ensure(Array.isArray(a) && a.length===n && a.every(nat), label+" position coverage");
    for (let i=1;i<a.length;i++) ensure(a[i-1]<a[i], label+" must preserve distinct ordered original positions");
  }
  function records(rows,label) {
    ensure(Array.isArray(rows), label+" table");
    const result = new Map();
    for (const q of rows) {
      ensure(q && nat(q.index) && !result.has(q.index), label+" sparse unique query ID");
      ensure(Array.isArray(q.kept_endpoints) && q.kept_endpoints.length>0 && Array.isArray(q.kept_words), label+" nonempty retained endpoint table");
      ensure(q.origin_filter && typeof q.origin_filter==="object", label+" original-position map");
      positions(q.origin_filter.retained_endpoint_positions,q.kept_endpoints.length,label+" endpoints");
      positions(q.origin_filter.retained_word_positions,q.kept_words.length,label+" words");
      const words = new Set(), projection = new Set();
      for (const w of q.kept_words) {
        word(w,label+" projection");
        const k=wordKey(w);
        ensure(!words.has(k), label+" distinct projected words");
        words.add(k);
      }
      for (const row of q.kept_endpoints) {
        ensure(Array.isArray(row) && row.length===3 && bit(row[1]) && bit(row[2]), label+" separate source/image endpoint bits");
        word(row[0],label+" endpoint");
        const k=wordKey(row[0]);
        ensure(words.has(k), label+" endpoint belongs to its projection");
        projection.add(k);
      }
      ensure(projection.size===words.size, label+" complete word projection");
      result.set(q.index,q);
    }
    return result;
  }
  const Q1=records(graph.q1_queries,"Q1"), Q3=records(graph.q3_queries,"Q3");
  const linksByQ3 = new Map(), referencedQ1 = new Set();
  let expectedPairs=0, expectedQ3Origins=0, expectedQ1Origins=0, expectedLinks=0;
  for (const q of graph.q1_queries) {
    word(q.Q3,"Q1 query target");
    expectedQ1Origins += q.kept_endpoints.length;
  }
  for (const q of graph.q3_queries) {
    ensure(Array.isArray(q.Q1_links) && same(q.kept_words,q.Q1_links.map(l=>l.Q3)), "Q3 ordered SAME-word link projection");
    positions(q.origin_filter.retained_Q1_link_positions,q.Q1_links.length,"Q3 links");
    ensure(Array.isArray(q.retained_endpoint_indices) && q.retained_endpoint_indices.length===q.kept_endpoints.length &&
      q.retained_endpoint_indices.every(nat), "Q3 historical census endpoint indices");
    const links = new Map();
    q.Q1_links.forEach((link,currentLinkPosition)=>{
      ensure(link && nat(link.q1_query), "Sparse child query ID");
      const child=Q1.get(link.q1_query), key=wordKey(link.Q3);
      ensure(child && same(child.Q3,link.Q3) && !links.has(key), "Exact child query and SAME Q3 word");
      ensure(link.Q1_count===child.kept_words.length && link.Q1_endpoint_count===child.kept_endpoints.length, "Current child counts");
      links.set(key,{link,child,currentLinkPosition,originalLinkPosition:q.origin_filter.retained_Q1_link_positions[currentLinkPosition]});
      referencedQ1.add(child.index);
      expectedLinks++;
    });
    for (const row of q.kept_endpoints) {
      const item=links.get(wordKey(row[0]));
      ensure(item, "Every Q3 endpoint has its exact saved Q1 query");
      ensure(same(item.child.Q3,row[0]), "SAME target at the common ten-cell cut");
      expectedPairs += item.child.kept_endpoints.length;
      ensure(Number.isSafeInteger(expectedPairs), "Pair count overflow");
    }
    expectedQ3Origins += q.kept_endpoints.length;
    linksByQ3.set(q.index,links);
  }
  ensure(referencedQ1.size===Q1.size && [...Q1.keys()].every(id=>referencedQ1.has(id)), "All retained Q1 queries must have saved Q3 parents");
  ensure(graph.after && graph.after.Q1_queries===Q1.size && graph.after.Q3_queries===Q3.size &&
    graph.after.Q1_endpoint_occurrences===expectedQ1Origins && graph.after.Q3_endpoint_occurrences===expectedQ3Origins,
    "Current graph endpoint inventory");
  // The following scalar loops implement the literal accepted digits/exitCarry definitions.
  // They do not evaluate an inverse, a terminal checker, or a census.
  function digits(xs,c) {
    const out=[];
    for (const a of xs) { out.push((a+c)%10); c=Math.floor((a+c)/10); }
    return out;
  }
  function exitCarry(xs,c) {
    for (const a of xs) c=Math.floor((a+c)/10);
    return c;
  }
  function aligned(xs,l,h) {
    const left=digits(xs,l), right=digits(xs.slice().reverse(),h).reverse();
    return left.map((a,i)=>a+right[i]);
  }
  function prefixSeamPad(xs,r,p) {
    const reverse=new Array(xs.length+1);
    reverse[xs.length]=r;
    for(let i=xs.length-1;i>=0;i--) reverse[i]=Math.floor((xs[i]+reverse[i+1])/10);
    for(let i=0;i<xs.length;i++) p=(xs[i]+reverse[i+1])%10;
    return p;
  }
  const q1Origins=[], q3Origins=[], seamByQuery=new Map();
  // Cache by the exact original origin, never by word alone.
  for(const q of graph.q1_queries) {
    const seams=[];
    q.kept_endpoints.forEach((row,currentPosition)=>{
      const image=aligned(row[0],1,row[1]), inlet=exitCarry(image,0), pad=prefixSeamPad(image,row[2],4);
      ensure(image.length===CUT && image.every(x=>nat(x)&&x<=18) && bit(inlet) && nat(pad) && pad<=9, "Exact reconstructed image and seam range");
      const record={
        key:[q.index,q.origin_filter.retained_endpoint_positions[currentPosition]],
        current_position:currentPosition,
        row,
        target_word:q.Q3,
        seam:{image_prefix:image,inlet,pad,image_endpoint:row[2],pad_plus_inlet:pad+inlet,
          requires_target_source_zero:pad+inlet<row[2],
          requires_target_source_one:row[2]+10<=pad+inlet}
      };
      q1Origins.push(record);seams.push(record);
    });
    seamByQuery.set(q.index,seams);
  }
  const pairDecisions=[], q3EndpointSupport=[], q3QuerySupport=[], linkSupport=[];
  let allowedPairs=0,rejectedPairs=0,supportedQ3Origins=0;
  for(const q of graph.q3_queries) {
    const links=linksByQ3.get(q.index), supportedByLink=new Map();
    for(const item of links.values()) supportedByLink.set(item.originalLinkPosition,[]);
    let querySupported=false;
    q.kept_endpoints.forEach((row,currentPosition)=>{
      const originalPosition=q.origin_filter.retained_endpoint_positions[currentPosition];
      const item=links.get(wordKey(row[0])), seams=seamByQuery.get(item.child.index);
      const originKey=[q.index,originalPosition], supportedChildren=[];
      q3Origins.push({
        key:originKey,current_position:currentPosition,row,
        historical_census_endpoint_index:q.retained_endpoint_indices[currentPosition],
        q1_query:item.child.index,
        q1_link:{current_position:item.currentLinkPosition,original_position:item.originalLinkPosition}
      });
      for(const one of seams) {
        // Only Q3's source endpoint is constrained. Its image endpoint is retained unchanged.
        const allow=(!one.seam.requires_target_source_zero || row[1]===0) &&
          (!one.seam.requires_target_source_one || row[1]===1);
        pairDecisions.push([q.index,originalPosition,one.key[0],one.key[1],allow]);
        if(allow) {allowedPairs++;supportedChildren.push(one.key[1]);} else rejectedPairs++;
      }
      const allow=supportedChildren.length>0;
      q3EndpointSupport.push({
        key:originKey,q1_query:item.child.index,allow,
        compatible_q1_original_positions:supportedChildren
      });
      if(allow) {
        supportedQ3Origins++;querySupported=true;
        supportedByLink.get(item.originalLinkPosition).push(originalPosition);
      }
    });
    for(const item of links.values()) {
      const endpointPositions=supportedByLink.get(item.originalLinkPosition);
      linkSupport.push({
        key:[q.index,item.originalLinkPosition],q1_query:item.child.index,Q3:item.link.Q3,
        allow:endpointPositions.length>0,
        supported_q3_original_positions:endpointPositions
      });
    }
    q3QuerySupport.push([q.index,querySupported]);
  }
  ensure(q1Origins.length===expectedQ1Origins && q3Origins.length===expectedQ3Origins, "Complete origin coverage");
  ensure(pairDecisions.length===expectedPairs && allowedPairs+rejectedPairs===expectedPairs, "Complete path-pair coverage");
  ensure(q3EndpointSupport.length===expectedQ3Origins && linkSupport.length===expectedLinks && q3QuerySupport.length===Q3.size,
    "Complete endpoint/link/query support coverage");
  return {
    schema:"p196-q1-q3-adjacent-origin-matrix/v1",
    status:"COMPUTATIONAL_NECESSARY_PATH_FILTER_FORMAL_SUPPLIER_NATIVE_PENDING",
    input_graph:GRAPH,original_origin_graph:ORIGINAL,preceding_origin_mask:MASK,predicate_source:PREDICATE,
    common_cut:CUT,
    endpoint_semantics:{
      q1_source:"exitCarry ((Q 1).drop 10).reverse 0",
      q1_image:"exitCarry ((aligned (Q 1) 1 0).drop 10).reverse 0",
      q3_source:"exitCarry ((Q 3).drop 10).reverse 1",
      q3_image:"exitCarry ((aligned (Q 3) 1 1).drop 10).reverse 1"
    },
    pair_key_columns:["q3_original_query","q3_original_endpoint_position","q1_original_query","q1_original_endpoint_position","allow"],
    q1_origins:q1Origins,q3_origins:q3Origins,pair_decisions:pairDecisions,
    q3_endpoint_support:q3EndpointSupport,q3_link_support:linkSupport,q3_query_support:q3QuerySupport,
    counts:{q1_queries:Q1.size,q3_queries:Q3.size,q1_origins:expectedQ1Origins,q3_origins:expectedQ3Origins,
      pairs:expectedPairs,allowed_pairs:allowedPairs,rejected_pairs:rejectedPairs,
      supported_q3_origins:supportedQ3Origins,rejected_q3_origins:expectedQ3Origins-supportedQ3Origins},
    checks:{exact_input_hashes:true,exact_original_position_maps:true,complete_path_pair_coverage:true,
      inherited_endpoint_triples_and_multiplicity:true,sparse_query_IDs:true,same_word_same_cut_links:true,
      q1_global_mask_produced:false,graph_mutated:false,cross_level_endpoint_equality_used:false},
    actions:{adapter_invocations:1,inverse_queries:0,terminal_checker_evaluations:0,historical_propagation_runs:0,
      census_queries:0,lean_invocations:0,native_actions:0,original_endpoint_calls:0,intake_invocations:0,ref_mutations:0},
    formal_necessity:{
      module:"P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeEndpointCompatibility",
      predicate:"PhaseOneThreeEndpointCompatibility.phaseOneThreeEndpointPossible",
      theorem:"PhaseOneThreeEndpointCompatibility.closing_phase1_phase3_endpoint_compatibility",
      premise:"The same ClosingOpeningWholeState Q B n with common cut k=10 and k <= (Q 1).length.",
      qualification:"The Lean supplier is source-only pending. This computational matrix is not a Lean finite-coverage certificate or a physical realization."
    },
    support_rule:"A Q3 endpoint survives exactly when some compatible retained Q1 origin in its exact saved q1_query survives. Another query or another Q3 endpoint does not substitute for that support. A pair rejection does not globally reject its Q1 origin.",
    upward_use:"Keep path-pair associations when propagating Q3 endpoint availability. A Q3 word/link survives when at least one of its own Q3 endpoints survives; a Q3 query survives when one endpoint survives. This function does not run that upward propagation or remove any Q1 record."
  };
}
