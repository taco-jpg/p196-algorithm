function filterSavedUpperOrigins(input, hash) {
  "use strict";
  const SOURCE = {bytes:6247286,sha256:"ebbdc48d3eb6cdfe4fc6354a5d787eba1f5bae66d95f3f6ec851fbf497031ae7",git_blob:"f7cfb5c0ebb068c1f184187fe02ab12659c104a9"};
  const PACKED = {bytes:3296826,sha256:"cf3283be80608b4b81d71797df332843cedff8ddcbafc6137b62fa23673c76a0",git_blob:"5aa4d146f65d4a5e1c2d54469e0c50c1d25353dd"};
  const CODEC = {bytes:3949,sha256:"5956ce6f7d00ebed13fb124dd0aa7320ced6ab7fd9b129441b6cb0a3aca7c2a2",git_blob:"f292006b903e8a101d52cd739a20a899baefa118"};
  const PARENTS = {bytes:203859,sha256:"2031a079ef6654601ec460dd58144f95d5283f8054bd3963c203f5e58801d3b1",git_blob:"c75cd43247c05cac63e51c3efcf6463d33c531ab"};
  const ensure = (ok,message) => { if (!ok) throw Error(message); };
  const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const wordKey = w => JSON.stringify(w);
  const rowKey = row => JSON.stringify(row);
  const nat = x => Number.isSafeInteger(x) && x >= 0;
  const sameId = (a,b) => !!a && !!b && a.bytes === b.bytes && a.sha256 === b.sha256 && a.git_blob === b.git_blob;
  ensure(input && hash && typeof hash.id === "function", "Input and pinned hash.id are required");
  function pinned(name,expected) {
    ensure(typeof input[name] === "string", "Missing exact text " + name);
    const actual = hash.id(input[name]);
    ensure(sameId(actual,expected), "Identity mismatch for " + name);
    return actual;
  }
  const inputIds = {
    packed_graph: pinned("packed_graph_text",PACKED),
    codec: pinned("codec_text",CODEC),
    parent_index: pinned("parent_index_text",PARENTS)
  };
  ensure(typeof input.mask_text === "string" && input.mask_identity, "Exact mask text and identity are required");
  inputIds.mask = hash.id(input.mask_text);
  ensure(sameId(inputIds.mask,input.mask_identity), "Mask text identity mismatch");
  const packed = JSON.parse(input.packed_graph_text);
  const parents = JSON.parse(input.parent_index_text);
  const mask = JSON.parse(input.mask_text);
  ensure(sameId(packed.source,SOURCE) && sameId(parents.source,SOURCE), "Source graph identity mismatch");
  ensure(parents.schema === "p196-saved-upper-graph-parent-index/v1", "Parent index schema");
  ensure(mask.schema === "p196-complete-q1-endpoint-origin-mask/v1", "Mask schema");
  ensure(sameId(mask.source_graph,SOURCE) && mask.complete === true, "A complete mask for the exact source graph is required");
  ensure(Array.isArray(mask.decisions), "Mask decisions must be an array");
  // Only the exact pinned, already-reviewed lossless decoder is evaluated.
  const codec = eval("(" + input.codec_text + ")")();
  const graph = codec.access(packed).unpack();
  ensure(graph.schema === "p196-q1-upstream-saved-word-propagation/v1", "Decoded graph schema");
  function indexed(rows,label,primary) {
    ensure(Array.isArray(rows), label + " table");
    const map = new Map();
    rows.forEach((q,position) => {
      ensure(q && nat(q.index) && !map.has(q.index), label + " unique original index");
      if (primary) ensure(q.index === position, label + " original primary slot");
      ensure(!Object.prototype.hasOwnProperty.call(q,"origin_filter"), label + " is already transformed");
      map.set(q.index,q);
    });
    return map;
  }
  const B = indexed(graph.queries,"B",true);
  const Q9 = indexed(graph.q9_outputs,"Q9",true);
  const Q7 = indexed(graph.q7_outputs,"Q7",true);
  const Q5 = indexed(graph.q5_outputs,"Q5",true);
  const Q3 = indexed(graph.q3_queries,"Q3",false);
  const Q1 = indexed(graph.q1_queries,"Q1",false);
  ensure(Array.isArray(graph.extended), "S/E/B roots");
  function validateEndpointRecord(q,label) {
    ensure(Array.isArray(q.kept_words) && Array.isArray(q.kept_endpoints), label + " saved row arrays");
    const words = new Set(q.kept_words.map(wordKey));
    ensure(words.size === q.kept_words.length, label + " unique saved word projection");
    const projected = new Set();
    for (const row of q.kept_endpoints) {
      ensure(Array.isArray(row) && row.length === 3 && Array.isArray(row[0]), label + " endpoint triple");
      ensure((row[1] === 0 || row[1] === 1) && (row[2] === 0 || row[2] === 1), label + " distinct endpoint bits");
      const key = wordKey(row[0]);
      ensure(words.has(key), label + " endpoint word belongs to saved projection");
      projected.add(key);
    }
    ensure(projected.size === words.size, label + " complete saved endpoint projection");
  }
  for (const q of graph.q1_queries) validateEndpointRecord(q,"Q1:" + q.index);
  for (const q of graph.q3_queries) {
    validateEndpointRecord(q,"Q3:" + q.index);
    ensure(equal(q.kept_words,q.Q1_links.map(l => l.Q3)), "Q3 ordered word/link projection");
    ensure(Array.isArray(q.retained_endpoint_indices) && q.retained_endpoint_indices.length === q.kept_endpoints.length, "Q3 historical endpoint indices");
    ensure(Array.isArray(q.retained_word_indices) && q.retained_word_indices.length === q.kept_words.length, "Q3 historical word indices");
  }
  for (const q of graph.q5_outputs) ensure(equal(q.Q5,q.Q5_links.map(l => l.Q5)), "Q5 ordered word/link projection");
  for (const q of graph.q7_outputs) ensure(equal(q.V,q.V_links.map(l => l.V)), "V ordered word/link projection");
  // Verify that the supplied reverse index is complete and addresses the fixed graph.
  const specs = {
    Q1: {children:Q1,arity:2,count:graph.q3_queries.reduce((n,q)=>n+q.Q1_links.length,0),
      get:a=>Q3.get(a[0])?.Q1_links[a[1]]?.q1_query},
    Q3: {children:Q3,arity:2,count:graph.q5_outputs.reduce((n,q)=>n+q.Q5_links.length,0),
      get:a=>Q5.get(a[0])?.Q5_links[a[1]]?.q3_query},
    Q5: {children:Q5,arity:2,count:graph.q7_outputs.reduce((n,q)=>n+q.V_links.length,0),
      get:a=>Q7.get(a[0])?.V_links[a[1]]?.q5_query},
    Q7: {children:Q7,arity:2,count:graph.q9_outputs.reduce((n,q)=>n+q.Z.length,0),
      get:a=>Q9.get(a[0])?.Z[a[1]]?.q7_query},
    Q9: {children:Q9,arity:3,count:graph.queries.reduce((n,q)=>n+q.C.reduce((m,c)=>m+c.D.length,0),0),
      get:a=>B.get(a[0])?.C[a[1]]?.D[a[2]]?.q9_query},
    B: {children:B,arity:3,count:graph.extended.reduce((n,s)=>n+s.choices.reduce((m,e)=>m+e.B.length,0),0),
      get:a=>graph.extended[a[0]]?.choices[a[1]]?.B[a[2]]?.query_index}
  };
  const parentMaps = {}, indexChecks = {};
  for (const [kind,spec] of Object.entries(specs)) {
    const entries = parents.parent_index[kind];
    ensure(Array.isArray(entries), "Parent index family " + kind);
    const map = new Map(), addresses = new Set();
    let edgeCount = 0;
    for (const entry of entries) {
      ensure(Array.isArray(entry) && entry.length === 2, "Parent index entry");
      const [child,links] = entry;
      ensure(nat(child) && spec.children.has(child) && !map.has(child) && Array.isArray(links), "Parent child key " + kind);
      for (const address of links) {
        ensure(Array.isArray(address) && address.length === spec.arity && address.every(nat), "Parent address " + kind);
        const key = JSON.stringify(address);
        ensure(!addresses.has(key) && spec.get(address) === child, "Parent address association " + kind);
        addresses.add(key); edgeCount++;
      }
      map.set(child,links);
    }
    ensure(edgeCount === spec.count, "Complete parent edge coverage " + kind);
    parentMaps[kind] = map;
    indexChecks[kind] = {keys:map.size,edges:edgeCount};
  }
  for (const q of graph.queries) for (const c of q.C) for (const d of c.D) {
    const canonical = Q9.get(d.q9_query);
    ensure(canonical && equal(d.D,canonical.D) && equal(d.Z,canonical.Z), "Canonical/cached Q9 association");
  }
  // Complete origin coverage is validated before any filtered graph is constructed.
  const flags = new Map(), sourceOriginCounts = [];
  let totalOrigins = 0;
  for (const q of graph.q1_queries) {
    flags.set(q.index,Array(q.kept_endpoints.length).fill(null));
    sourceOriginCounts.push([q.index,totalOrigins,q.kept_endpoints.length]);
    totalOrigins += q.kept_endpoints.length;
  }
  ensure(equal(sourceOriginCounts,parents.endpoint_origins) && parents.endpoint_total === totalOrigins, "Exact parent-index origin offsets");
  ensure(totalOrigins === 32633 && graph.q1_queries.length === 3082, "Fixed source origin inventory");
  ensure(mask.decisions.length === totalOrigins, "Mask cardinality must equal the complete origin inventory");
  let allowedOrigins = 0, rejectedOrigins = 0;
  for (const decision of mask.decisions) {
    ensure(Array.isArray(decision) && decision.length === 3, "Decision must be [query,position,allow]");
    const [query,position,allow] = decision, row = flags.get(query);
    ensure(nat(query) && nat(position) && row && position < row.length, "Unknown origin key");
    ensure(typeof allow === "boolean", "An explicit Boolean decision is required");
    ensure(row[position] === null, "Duplicate origin key");
    row[position] = allow;
    if (allow) allowedOrigins++; else rejectedOrigins++;
  }
  for (const row of flags.values()) ensure(row.every(x => typeof x === "boolean"), "Missing origin decision");
  const output1 = new Map();
  for (const q of graph.q1_queries) {
    const decisions = flags.get(q.index), ep = [], wp = [], words = new Set();
    q.kept_endpoints.forEach((row,i) => { if (decisions[i]) { ep.push(i); words.add(wordKey(row[0])); } });
    q.kept_words.forEach((word,i) => { if (words.has(wordKey(word))) wp.push(i); });
    output1.set(q.index,{...q,kept_endpoints:ep.map(i=>q.kept_endpoints[i]),kept_words:wp.map(i=>q.kept_words[i]),
      origin_filter:{retained_endpoint_positions:ep,retained_word_positions:wp}});
  }
  const live1 = new Set([...output1].filter(([,q])=>q.kept_endpoints.length>0).map(([id])=>id));
  function lift(kind,children) {
    const result = new Set();
    for (const child of children) {
      const links = parentMaps[kind].get(child);
      ensure(links && links.length > 0, "A live child lacks its saved parent " + kind);
      for (const address of links) result.add(address[0]);
    }
    return result;
  }
  const live3 = lift("Q1",live1), live5 = lift("Q3",live3), live7 = lift("Q5",live5);
  const live9 = lift("Q7",live7), liveB = lift("Q9",live9), liveS = lift("B",liveB);
  // Query support is existential inside the exact query, not a global word test.
  const output3 = new Map();
  for (const q of graph.q3_queries) {
    const lp = [], wp = [], ep = [], supported = new Set();
    q.Q1_links.forEach((link,i) => {
      const child = output1.get(link.q1_query);
      ensure(child && equal(child.Q3,link.Q3), "SAME Q3 to Q1 input");
      if (live1.has(link.q1_query)) { lp.push(i); supported.add(wordKey(link.Q3)); }
    });
    q.kept_words.forEach((word,i)=>{if(supported.has(wordKey(word)))wp.push(i);});
    q.kept_endpoints.forEach((row,i)=>{if(supported.has(wordKey(row[0])))ep.push(i);});
    const links = lp.map(i => {const old=q.Q1_links[i], child=output1.get(old.q1_query);
      return {...old,Q1_count:child.kept_words.length,Q1_endpoint_count:child.kept_endpoints.length};});
    const next = {...q,kept_endpoints:ep.map(i=>q.kept_endpoints[i]),kept_words:wp.map(i=>q.kept_words[i]),Q1_links:links,
      retained_endpoint_indices:ep.map(i=>q.retained_endpoint_indices[i]),
      retained_word_indices:wp.map(i=>q.retained_word_indices[i]),
      origin_filter:{retained_endpoint_positions:ep,retained_word_positions:wp,retained_Q1_link_positions:lp}};
    ensure(equal(next.kept_words,links.map(l=>l.Q3)), "New Q3 word/link projection");
    ensure((next.kept_endpoints.length>0)===live3.has(q.index), "Q3 liveness");
    output3.set(q.index,next);
  }
  const output5 = new Map();
  for (const q of graph.q5_outputs) {
    const positions = [];
    q.Q5_links.forEach((l,i)=>{if(live3.has(l.q3_query))positions.push(i);});
    const links = positions.map(i => {const l=q.Q5_links[i], child=output3.get(l.q3_query);
      ensure(child && equal(child.Q5,l.Q5), "SAME Q5 to Q3 input");
      return {...l,Q3_count:child.kept_words.length,Q3_endpoint_count:child.kept_endpoints.length};});
    ensure((links.length>0)===live5.has(q.index), "Q5 liveness");
    output5.set(q.index,{...q,Q5:links.map(l=>l.Q5),Q5_links:links,
      origin_filter:{retained_Q5_link_positions:positions}});
  }
  const output7 = new Map();
  for (const q of graph.q7_outputs) {
    const positions = [];
    q.V_links.forEach((l,i)=>{if(live5.has(l.q5_query))positions.push(i);});
    const links = positions.map(i => {const l=q.V_links[i], child=output5.get(l.q5_query);
      ensure(child && equal(child.Q7,l.Q7), "SAME Q7 to Q5 input");
      return {...l,Q5_count:child.Q5.length};});
    ensure((links.length>0)===live7.has(q.index), "Q7 liveness");
    output7.set(q.index,{...q,V:links.map(l=>l.V),V_links:links,
      origin_filter:{retained_V_link_positions:positions}});
  }
  const output9 = new Map();
  for (const q of graph.q9_outputs) {
    const positions = [];
    q.Z.forEach((l,i)=>{if(live7.has(l.q7_query))positions.push(i);});
    const links = positions.map(i => {const l=q.Z[i], child=output7.get(l.q7_query);
      ensure(child && equal(child.Z,l.Z), "SAME Z to Q7 input");
      return {...l,V_count:child.V.length};});
    ensure((links.length>0)===live9.has(q.index), "Q9 liveness");
    output9.set(q.index,{...q,Z:links,origin_filter:{retained_Z_positions:positions}});
  }
  const outputB = new Map();
  for (const q of graph.queries) {
    const cp = [], cs = [];
    q.C.forEach((c,ci) => {
      const dp = [], ds = [];
      c.D.forEach((d,di) => {
        if (!live9.has(d.q9_query)) return;
        const child = output9.get(d.q9_query);
        ensure(child && equal(child.D,d.D), "SAME D to Q9 input");
        dp.push(di); ds.push({...d,Z:child.Z,Z_count:child.Z.length});
      });
      if (ds.length) {cp.push(ci);cs.push({...c,D:ds,origin_filter:{retained_D_positions:dp}});}
    });
    ensure((cs.length>0)===liveB.has(q.index), "B liveness");
    outputB.set(q.index,{...q,C:cs,origin_filter:{retained_C_positions:cp}});
  }
  const extended = [];
  graph.extended.forEach((s,si) => {
    const ep = [], choices = [];
    s.choices.forEach((e,ei) => {
      const bp = [], bs = [];
      e.B.forEach((b,bi) => {
        if (!liveB.has(b.query_index)) return;
        const child = outputB.get(b.query_index);
        ensure(child && equal(child.B,b.B), "SAME B root association");
        bp.push(bi);bs.push({...b,C_count:child.C.length});
      });
      if (bs.length) {ep.push(ei);choices.push({...e,B:bs,origin_filter:{retained_B_positions:bp}});}
    });
    ensure((choices.length>0)===liveS.has(si), "S liveness");
    if (choices.length) extended.push({...s,choices,
      origin_filter:{source_extended_position:si,retained_choice_positions:ep}});
  });
  const tables = {
    queries:graph.queries.map(q=>outputB.get(q.index)),extended,
    q9_outputs:graph.q9_outputs.map(q=>output9.get(q.index)),
    q7_outputs:graph.q7_outputs.map(q=>output7.get(q.index)),
    q5_outputs:graph.q5_outputs.map(q=>output5.get(q.index)),
    q3_queries:graph.q3_queries.filter(q=>live3.has(q.index)).map(q=>output3.get(q.index)),
    q1_queries:graph.q1_queries.filter(q=>live1.has(q.index)).map(q=>output1.get(q.index))
  };
  // This validates the new result's connectivity; the historical producer is never run.
  const reachable = {B:new Set(),Q9:new Set(),Q7:new Set(),Q5:new Set(),Q3:new Set(),Q1:new Set()};
  for(const s of extended)for(const e of s.choices)for(const b of e.B)reachable.B.add(b.query_index);
  for(const id of reachable.B)for(const c of outputB.get(id).C)for(const d of c.D)reachable.Q9.add(d.q9_query);
  for(const id of reachable.Q9)for(const z of output9.get(id).Z)reachable.Q7.add(z.q7_query);
  for(const id of reachable.Q7)for(const v of output7.get(id).V_links)reachable.Q5.add(v.q5_query);
  for(const id of reachable.Q5)for(const w of output5.get(id).Q5_links)reachable.Q3.add(w.q3_query);
  for(const id of reachable.Q3)for(const w of output3.get(id).Q1_links)reachable.Q1.add(w.q1_query);
  const live = {B:liveB,Q9:live9,Q7:live7,Q5:live5,Q3:live3,Q1:live1};
  for(const kind of Object.keys(live))ensure(reachable[kind].size===live[kind].size && [...live[kind]].every(x=>reachable[kind].has(x)), "Exact new root connectivity " + kind);
  let retainedOrigins = 0, retainedQ3Endpoints = 0;
  for (const q of tables.q1_queries) {
    const old = Q1.get(q.index), positions=q.origin_filter.retained_endpoint_positions;
    q.kept_endpoints.forEach((row,i)=>{
      const position=positions[i];
      ensure(flags.get(q.index)[position]===true && equal(row,old.kept_endpoints[position]), "Literal retained Q1 origin");
    });
    retainedOrigins += q.kept_endpoints.length;
  }
  for(const q of tables.q3_queries){
    const old=Q3.get(q.index),positions=q.origin_filter.retained_endpoint_positions;
    q.kept_endpoints.forEach((row,i)=>ensure(equal(row,old.kept_endpoints[positions[i]]),"Literal retained Q3 endpoint"));
    retainedQ3Endpoints += q.kept_endpoints.length;
  }
  ensure(retainedOrigins===allowedOrigins, "Every allowed origin remains root-reachable");
  for(const q of tables.queries)for(const c of q.C)for(const d of c.D)
    ensure(d.Z===output9.get(d.q9_query).Z && d.Z_count===d.Z.length,"Synchronized cached Z lists");
  const sets={E:new Set(),C:new Set(),D:new Set(),V:new Set(),Q5:new Set(),Q3:new Set(),Q1:new Set(),EP1:new Set()};
  const fourth=Object.fromEntries(Object.keys(graph.after.S_by_fourth).map(k=>[k,0]));
  const edgeCounts={S_E:0,S_E_B:0,B_C:0,C_D:0,D_Z_in_B_context:0,Z_V:0,Q7_Q5:0};
  for(const s of extended){fourth[s.S[3]]=(fourth[s.S[3]]||0)+1;
    for(const e of s.choices){sets.E.add(wordKey(e.E));edgeCounts.S_E++;edgeCounts.S_E_B+=e.B.length;}}
  for(const q of tables.queries)for(const c of q.C){sets.C.add(wordKey(c.C));edgeCounts.B_C++;edgeCounts.C_D+=c.D.length;
    for(const d of c.D){sets.D.add(wordKey(d.D));edgeCounts.D_Z_in_B_context+=d.Z.length;}}
  for(const q of tables.q7_outputs){edgeCounts.Z_V+=q.V_links.length;for(const l of q.V_links)sets.V.add(wordKey(l.V));}
  for(const q of tables.q5_outputs){edgeCounts.Q7_Q5+=q.Q5_links.length;for(const l of q.Q5_links)sets.Q5.add(wordKey(l.Q5));}
  for(const q of tables.q3_queries)for(const w of q.kept_words)sets.Q3.add(wordKey(w));
  for(const q of tables.q1_queries){for(const w of q.kept_words)sets.Q1.add(wordKey(w));for(const row of q.kept_endpoints)sets.EP1.add(rowKey(row));}
  function frontier(name,set,endpoint) {
    const rows=graph[name].filter(row=>set.has(endpoint?rowKey(row):wordKey(row)));
    ensure(rows.length===set.size, "Exact ordered frontier subset " + name);
    return rows;
  }
  const frontiers={
    unique_V:frontier("unique_V",sets.V,false),unique_Q5:frontier("unique_Q5",sets.Q5,false),
    unique_Q3:frontier("unique_Q3",sets.Q3,false),unique_Q1:frontier("unique_Q1",sets.Q1,false),
    unique_Q1_endpoint_rows:frontier("unique_Q1_endpoint_rows",sets.EP1,true)
  };
  const after={
    S:extended.length,S_by_fourth:fourth,E:sets.E.size,B:liveB.size,C:sets.C.size,D:sets.D.size,Z:live7.size,V:sets.V.size,
    Q5:sets.Q5.size,Q3:sets.Q3.size,Q1:sets.Q1.size,Q5_queries:live5.size,Q3_queries:live3.size,Q1_queries:live1.size,
    Q1_nonempty_queries:live1.size,
    Q3_word_occurrences:tables.q3_queries.reduce((n,q)=>n+q.kept_words.length,0),Q3_endpoint_occurrences:retainedQ3Endpoints,
    Q1_word_occurrences:tables.q1_queries.reduce((n,q)=>n+q.kept_words.length,0),Q1_endpoint_occurrences:retainedOrigins,
    unique_Q1_endpoint_rows:sets.EP1.size,retained_association_edges:edgeCounts
  };
  const delta={};
  for(const [key,before] of Object.entries(graph.after))if(typeof before==="number"){
    ensure(typeof after[key]==="number" && after[key]<=before,"Monotone count " + key);
    delta[key]={before,after:after[key],removed:before-after[key]};
  }
  for(const [key,value]of Object.entries(after.S_by_fourth))ensure(value<=(graph.after.S_by_fourth[key]||0),"Monotone S class");
  for(const [key,value]of Object.entries(edgeCounts))ensure(value<=graph.after.retained_association_edges[key],"Monotone edge count");
  return {
    schema:"p196-q1-endpoint-origin-upward-filter/v1",
    status:"COMPUTATIONAL_ONLY_NECESSARY_SAME_WORD_GRAPH",
    source_graph:SOURCE,input_identities:inputIds,
    mask_coverage:{complete:true,total:totalOrigins,allowed:allowedOrigins,rejected:rejectedOrigins,query_count:Q1.size},
    before:graph.after,after,delta,...tables,...frontiers,
    index_layout:{
      primary_query_arrays:"Original B/Q9/Q7/Q5 indices and slots retained; unsupported child arrays are empty.",
      q3_queries:"Sparse retained original query IDs; historical retained_*_indices are composed as ordered subsequences.",
      q1_queries:"Sparse retained original query IDs. origin_filter.retained_endpoint_positions maps every row to its exact source-graph endpoint origin.",
      positions:"Inherited original_*_position fields remain unchanged. New origin_filter position arrays address source_graph.",
      raw_counts:"raw_count, unique_count, epoch and roots remain historical census metadata; after contains current retained counts.",
      frontiers:"Ordered subsequences of the exact saved unique frontiers."
    },
    inherited_authorities:{source_graph_identity:SOURCE,source_identities:graph.identities,source_input_statistics:graph.input_statistics,source_graph_authorities:graph.inherited_graph_authorities},
    checks:{complete_origin_mask:true,parent_index_complete:true,parent_index_families:indexChecks,
      literal_Q1_endpoint_subsequences:true,literal_Q3_endpoint_subsequences:true,every_allowed_origin_root_reachable:true,
      sparse_original_IDs_preserved:true,primary_slots_preserved:true,canonical_cached_Z_synchronized:true,counts_monotone:true,
      unrelated_cross_level_endpoint_equalities_added:false},
    actions:{new_origin_filter_runs:1,historical_propagation_runs:0,inverse_queries:0,checker_calls:0,census_queries:0,
      lean:0,native:0,original_endpoint:0,intake:0,ref_mutations:0},
    qualification:"Only Root-supplied complete endpoint-origin decisions and existing SAME-word availability links are propagated. A query survives when any endpoint in that exact query survives. A matching word in another query does not substitute for that support. Q3 endpoint carries are never compared with Q1 endpoint carries. No global compatible carry witness, physical realization, Lean finite coverage or P196 conclusion is claimed."
  };
}
