function projectSavedAdjacentQ3Origins(input, hash) {
  "use strict";
  const GRAPH={git_blob:"a50bba1cafdbda80422e7e3fa462730ea1e62128",bytes:4976322,sha256:"351e68ef8b14fc08389eb169ab68e4ec5b344774859f515a2871a3af8ee94a0d"};
  const MATRIX={git_blob:"e07d64a18466629e001bacd9f2c553e9c4aa1724",bytes:7615372,sha256:"17a393e4002048fef89d2f123c9584fe0282e06876b84bd9c7f5aef9b66f9168"};
  const TRANSPORT={git_blob:"58025221295836d77377027a917a07ab74639561",bytes:1475,sha256:"a291e30e2b7128bc0dd85d4aa696c7d07665300c0029f71189bb8eeb2d4ebc3d"};
  const ORIGINAL={git_blob:"f7cfb5c0ebb068c1f184187fe02ab12659c104a9",bytes:6247286,sha256:"ebbdc48d3eb6cdfe4fc6354a5d787eba1f5bae66d95f3f6ec851fbf497031ae7"};
  const MASK={git_blob:"b13a08b927816d512bda85f2f0b173a4a4d10e8f",bytes:1494724,sha256:"3fc1b5f350a48db81a19bb2c14fcc6023da07527a7fb14af1398c98274728816"};
  const PREDICATE={git_blob:"40ba6680db858ad8e000a4bcd8f17a8fc1c1dd41",bytes:13339,sha256:"7507b4d49130ef83b20951e530c0ebbdeb90c7cc6762bf4a1c9c9db0acf4e38a"};
  const ensure=(ok,message)=>{if(!ok)throw Error(message);};
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  const bit=x=>x===0||x===1;
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const key=x=>JSON.stringify(x);
  const sameId=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  ensure(input&&hash&&typeof hash.id==="function","Exact input texts and pinned hash.id required");
  const inputIds={};
  for(const [name,expected] of [["graph",GRAPH],["matrix",MATRIX],["matrix_transport",TRANSPORT]]) {
    ensure(typeof input[name+"_text"]==="string","Missing exact text "+name);
    inputIds[name]=hash.id(input[name+"_text"]);
    ensure(sameId(inputIds[name],expected),"Exact input identity mismatch "+name);
  }
  const graph=JSON.parse(input.graph_text),matrix=JSON.parse(input.matrix_text);
  const transport=JSON.parse(input.matrix_transport_text);
  ensure(graph.schema==="p196-q1-endpoint-origin-upward-filter/v1"&&graph.status==="COMPUTATIONAL_ONLY_NECESSARY_SAME_WORD_GRAPH","Fixed predecessor graph schema/scope");
  ensure(sameId(graph.source_graph,ORIGINAL)&&sameId(graph.input_identities.mask,MASK),"Original coordinate graph and mask");
  ensure(matrix.schema==="p196-q1-q3-adjacent-origin-matrix/v1"&&matrix.common_cut===10,"Complete adjacent matrix schema/cut");
  ensure(sameId(matrix.input_graph,GRAPH)&&sameId(matrix.original_origin_graph,ORIGINAL)&&
    sameId(matrix.preceding_origin_mask,MASK)&&sameId(matrix.predicate_source,PREDICATE),"Matrix input/source bindings");
  ensure(transport.schema==="p196-adjacent-result-lossless-transport/v1"&&transport.complete_blob_created===true&&sameId(transport.complete,MATRIX),"Complete companion matrix transport");
  ensure(Array.isArray(transport.ordered_parts),"Ordered companion transport parts");
  let partEnd=0;
  transport.ordered_parts.forEach((p,i)=>{
    ensure(p.index===i&&p.start===partEnd&&nat(p.bytes)&&p.end===p.start+p.bytes&&
      typeof p.git_blob==="string"&&typeof p.sha256==="string","Contiguous matrix transport identity");
    partEnd=p.end;
  });
  ensure(partEnd===MATRIX.bytes,"Complete matrix transport coverage");
  ensure(same(matrix.pair_key_columns,["q3_original_query","q3_original_endpoint_position","q1_original_query","q1_original_endpoint_position","allow"]),"Original-coordinate pair key schema");
  for(const name of ["q1_origins","q3_origins","pair_decisions","q3_endpoint_support","q3_link_support","q3_query_support"])
    ensure(Array.isArray(matrix[name]),"Complete matrix array "+name);
  function word(w,label){ensure(Array.isArray(w)&&w.length===10&&w.every(x=>nat(x)&&x<=18),label+" bounded ten-cell word");}
  function positions(a,n,label){
    ensure(Array.isArray(a)&&a.length===n&&a.every(nat),label+" position coverage");
    for(let i=1;i<a.length;i++)ensure(a[i-1]<a[i],label+" strictly ordered original positions");
  }
  function indexed(rows,label,primary){
    ensure(Array.isArray(rows),label+" table");const result=new Map();
    rows.forEach((q,i)=>{
      ensure(q&&nat(q.index)&&!result.has(q.index),label+" unique sparse ID");
      if(primary)ensure(q.index===i,label+" original primary slot");
      ensure(q.origin_filter&&typeof q.origin_filter==="object"&&!Object.prototype.hasOwnProperty.call(q,"adjacent_projection"),label+" predecessor position map");
      result.set(q.index,q);
    });return result;
  }
  function endpoints(q,label){
    ensure(Array.isArray(q.kept_words)&&Array.isArray(q.kept_endpoints)&&q.kept_endpoints.length>0,label+" nonempty original endpoint table");
    positions(q.origin_filter.retained_endpoint_positions,q.kept_endpoints.length,label+" endpoints");
    positions(q.origin_filter.retained_word_positions,q.kept_words.length,label+" words");
    const words=new Set(),projected=new Set();
    for(const w of q.kept_words){word(w,label);ensure(!words.has(key(w)),label+" unique word projection");words.add(key(w));}
    for(const row of q.kept_endpoints){
      ensure(Array.isArray(row)&&row.length===3&&bit(row[1])&&bit(row[2]),label+" distinct endpoint coordinates");
      word(row[0],label);ensure(words.has(key(row[0])),label+" endpoint word projection");projected.add(key(row[0]));
    }
    ensure(projected.size===words.size,label+" complete endpoint projection");
  }
  const B=indexed(graph.queries,"B",true),Q9=indexed(graph.q9_outputs,"Q9",true);
  const Q7=indexed(graph.q7_outputs,"Q7",true),Q5=indexed(graph.q5_outputs,"Q5",true);
  const Q3=indexed(graph.q3_queries,"Q3",false),Q1=indexed(graph.q1_queries,"Q1",false);
  ensure(Array.isArray(graph.extended)&&graph.after,"Root records and predecessor counts");
  for(const q of graph.q1_queries){endpoints(q,"Q1:"+q.index);word(q.Q3,"Q1 target");}
  for(const q of graph.q3_queries){
    endpoints(q,"Q3:"+q.index);
    ensure(Array.isArray(q.Q1_links)&&same(q.kept_words,q.Q1_links.map(l=>l.Q3)),"Q3 ordered word/link projection");
    positions(q.origin_filter.retained_Q1_link_positions,q.Q1_links.length,"Q3 links");
    ensure(Array.isArray(q.retained_endpoint_indices)&&q.retained_endpoint_indices.length===q.kept_endpoints.length&&q.retained_endpoint_indices.every(nat),"Q3 historical census endpoint indices");
    ensure(Array.isArray(q.retained_word_indices)&&q.retained_word_indices.length===q.kept_words.length&&q.retained_word_indices.every(nat),"Q3 historical census word indices");
  }
  // Read saved origin records and Boolean decisions only. No scalar predicate or checker is evaluated.
  let oneCursor=0,threeCursor=0,pairCursor=0,endpointCursor=0,linkCursor=0,queryCursor=0;
  let allowedPairs=0,rejectedPairs=0,supportedOrigins=0;
  const inputReferencedQ1=new Set(),retainedQ1=new Set(),output3=new Map();
  const removed={q3_endpoints:[],q3_word_links:[],q3_queries:[],q1_orphan_queries:[],upper_empty_child_edges:[]};
  for(const q of graph.q1_queries)q.kept_endpoints.forEach((row,i)=>{
    const o=matrix.q1_origins[oneCursor++];
    ensure(o&&same(o.key,[q.index,q.origin_filter.retained_endpoint_positions[i]])&&o.current_position===i&&same(o.row,row)&&same(o.target_word,q.Q3),"Exact Q1 matrix origin");
    // Its saved seam remains in the complete companion; neither change nor recompute it.
  });
  for(const q of graph.q3_queries){
    const byWord=new Map();
    q.Q1_links.forEach((l,i)=>{
      const child=Q1.get(l.q1_query),w=key(l.Q3);
      ensure(child&&same(child.Q3,l.Q3)&&!byWord.has(w),"Exact Q3 word and child query");
      ensure(l.Q1_count===child.kept_words.length&&l.Q1_endpoint_count===child.kept_endpoints.length,"Predecessor Q1 child counts");
      byWord.set(w,{link:l,child,current:i,original:q.origin_filter.retained_Q1_link_positions[i],supported:[]});
      inputReferencedQ1.add(l.q1_query);
    });
    const ep=[],supportedWords=new Set();
    q.kept_endpoints.forEach((row,i)=>{
      const original=q.origin_filter.retained_endpoint_positions[i],origin=[q.index,original];
      const link=byWord.get(key(row[0]));ensure(link&&same(link.child.Q3,row[0]),"Q3 endpoint SAME-word child");
      const o=matrix.q3_origins[threeCursor++];
      ensure(o&&same(o.key,origin)&&o.current_position===i&&same(o.row,row)&&o.historical_census_endpoint_index===q.retained_endpoint_indices[i]&&o.q1_query===link.child.index&&
        o.q1_link.current_position===link.current&&o.q1_link.original_position===link.original,"Exact Q3 matrix origin and history");
      const compatible=[];
      link.child.kept_endpoints.forEach((unused,j)=>{
        const childOriginal=link.child.origin_filter.retained_endpoint_positions[j],d=matrix.pair_decisions[pairCursor++];
        ensure(Array.isArray(d)&&d.length===5&&d[0]===q.index&&d[1]===original&&d[2]===link.child.index&&d[3]===childOriginal&&typeof d[4]==="boolean","Complete ordered SAME-child pair decisions");
        if(d[4]){allowedPairs++;compatible.push(childOriginal);}else rejectedPairs++;
      });
      const supported=compatible.length>0,s=matrix.q3_endpoint_support[endpointCursor++];
      ensure(s&&same(s.key,origin)&&s.q1_query===link.child.index&&s.allow===supported&&same(s.compatible_q1_original_positions,compatible),"Saved endpoint support equals saved-pair existential");
      if(supported){ep.push(i);supportedOrigins++;supportedWords.add(key(row[0]));link.supported.push(original);}
      else removed.q3_endpoints.push({key:origin,current_position:i,historical_census_endpoint_index:q.retained_endpoint_indices[i],row,q1_query:link.child.index,reason:"NO_ALLOWED_Q1_ORIGIN_IN_THIS_EXACT_CHILD_QUERY"});
    });
    const wp=[],lp=[];
    q.kept_words.forEach((w,i)=>{if(supportedWords.has(key(w)))wp.push(i);});
    q.Q1_links.forEach((l,i)=>{
      const item=byWord.get(key(l.Q3)),supported=item.supported.length>0,s=matrix.q3_link_support[linkCursor++];
      ensure(s&&same(s.key,[q.index,item.original])&&s.q1_query===item.child.index&&same(s.Q3,l.Q3)&&s.allow===supported&&same(s.supported_q3_original_positions,item.supported),"Saved link support equals its own endpoint support");
      if(supported){lp.push(i);retainedQ1.add(l.q1_query);}
      else removed.q3_word_links.push({q3_query:q.index,current_link_position:i,original_link_position:item.original,current_word_position:i,
        original_word_position:q.origin_filter.retained_word_positions[i],historical_census_word_index:q.retained_word_indices[i],
        Q3:l.Q3,q1_query:l.q1_query,reason:"NO_SUPPORTED_Q3_ORIGIN_FOR_THIS_SAME_WORD"});
    });
    const supported=ep.length>0;
    ensure(same(matrix.q3_query_support[queryCursor++],[q.index,supported]),"Saved query support");
    if(!supported)removed.q3_queries.push({query:q.index,reason:"NO_SUPPORTED_Q3_ENDPOINT"});
    const next={...q,kept_endpoints:ep.map(i=>q.kept_endpoints[i]),kept_words:wp.map(i=>q.kept_words[i]),Q1_links:lp.map(i=>q.Q1_links[i]),
      retained_endpoint_indices:ep.map(i=>q.retained_endpoint_indices[i]),retained_word_indices:wp.map(i=>q.retained_word_indices[i]),
      origin_filter:{...q.origin_filter,retained_endpoint_positions:ep.map(i=>q.origin_filter.retained_endpoint_positions[i]),
        retained_word_positions:wp.map(i=>q.origin_filter.retained_word_positions[i]),retained_Q1_link_positions:lp.map(i=>q.origin_filter.retained_Q1_link_positions[i])},
      adjacent_projection:{retained_endpoint_positions:ep,retained_word_positions:wp,retained_Q1_link_positions:lp}};
    ensure(same(next.kept_words,next.Q1_links.map(l=>l.Q3))&&same(wp,lp),"Projected Q3 word/link order and positions");
    output3.set(q.index,next);
  }
  ensure(oneCursor===matrix.q1_origins.length&&threeCursor===matrix.q3_origins.length&&pairCursor===matrix.pair_decisions.length&&
    endpointCursor===matrix.q3_endpoint_support.length&&linkCursor===matrix.q3_link_support.length&&queryCursor===matrix.q3_query_support.length,"All complete matrix entries consumed exactly");
  ensure(inputReferencedQ1.size===Q1.size&&[...Q1.keys()].every(id=>inputReferencedQ1.has(id)),"No pre-existing orphan Q1 query");
  const matrixCounts={q1_queries:Q1.size,q3_queries:Q3.size,q1_origins:oneCursor,q3_origins:threeCursor,pairs:pairCursor,
    allowed_pairs:allowedPairs,rejected_pairs:rejectedPairs,supported_q3_origins:supportedOrigins,rejected_q3_origins:threeCursor-supportedOrigins};
  for(const [name,value]of Object.entries(matrixCounts))ensure(matrix.counts[name]===value&&nat(value),"Exact matrix count "+name);
  ensure(removed.q3_endpoints.length===25&&removed.q3_word_links.length===14&&removed.q3_queries.length===0,"Fixed matrix: 25 origins, 14 links, 0 queries removed");
  const output1=new Map();
  graph.q1_queries.forEach((q,i)=>{
    if(retainedQ1.has(q.index))output1.set(q.index,q);
    else removed.q1_orphan_queries.push({query:q.index,input_query_position:i,target_word:q.Q3,
      original_endpoint_positions:q.origin_filter.retained_endpoint_positions,original_word_positions:q.origin_filter.retained_word_positions,
      endpoint_count:q.kept_endpoints.length,word_count:q.kept_words.length,reason:"ORPHAN_NO_RETAINED_Q3_LINK",global_impossibility_claimed:false});
  });
  const live3=new Set([...output3].filter(([,q])=>q.kept_endpoints.length>0).map(([id])=>id));
  function projectedMap(old,field,arrayField,selected){
    positions(old.origin_filter[field],old[arrayField].length,field);
    return {...old.origin_filter,[field]:selected.map(i=>old.origin_filter[field][i])};
  }
  const output5=new Map(),live5=new Set();
  for(const q of graph.q5_outputs){
    ensure(Array.isArray(q.Q5_links)&&same(q.Q5,q.Q5_links.map(l=>l.Q5)),"Input Q5 ordered word/link projection");
    const pos=[],links=[];
    q.Q5_links.forEach((l,i)=>{
      const old=Q3.get(l.q3_query),child=output3.get(l.q3_query);
      ensure(old&&child&&same(old.Q5,l.Q5)&&l.Q3_count===old.kept_words.length&&l.Q3_endpoint_count===old.kept_endpoints.length,"SAME Q5 and exact Q3 child counts");
      if(live3.has(l.q3_query)){pos.push(i);links.push({...l,Q3_count:child.kept_words.length,Q3_endpoint_count:child.kept_endpoints.length});}
      else removed.upper_empty_child_edges.push({kind:"Q5_Q3",parent:q.index,current_position:i,child:l.q3_query});
    });
    if(links.length)live5.add(q.index);
    output5.set(q.index,{...q,Q5:links.map(l=>l.Q5),Q5_links:links,origin_filter:projectedMap(q,"retained_Q5_link_positions","Q5_links",pos),adjacent_projection:{retained_Q5_link_positions:pos}});
  }
  const output7=new Map(),live7=new Set();
  for(const q of graph.q7_outputs){
    ensure(Array.isArray(q.V_links)&&same(q.V,q.V_links.map(l=>l.V)),"Input Q7 ordered V projection");
    const pos=[],links=[];
    q.V_links.forEach((l,i)=>{
      const old=Q5.get(l.q5_query),child=output5.get(l.q5_query);
      ensure(old&&child&&same(old.Q7,l.Q7)&&l.Q5_count===old.Q5.length,"SAME Q7 and exact Q5 child count");
      if(live5.has(l.q5_query)){pos.push(i);links.push({...l,Q5_count:child.Q5.length});}
      else removed.upper_empty_child_edges.push({kind:"Q7_Q5",parent:q.index,current_position:i,child:l.q5_query});
    });
    if(links.length)live7.add(q.index);
    output7.set(q.index,{...q,V:links.map(l=>l.V),V_links:links,origin_filter:projectedMap(q,"retained_V_link_positions","V_links",pos),adjacent_projection:{retained_V_link_positions:pos}});
  }
  const output9=new Map(),live9=new Set();
  for(const q of graph.q9_outputs){
    ensure(Array.isArray(q.Z),"Q9 Z edges");const pos=[],links=[];
    q.Z.forEach((l,i)=>{
      const old=Q7.get(l.q7_query),child=output7.get(l.q7_query);
      ensure(old&&child&&same(old.Z,l.Z)&&l.V_count===old.V.length,"SAME Z and exact V count");
      if(live7.has(l.q7_query)){pos.push(i);links.push({...l,V_count:child.V.length});}
      else removed.upper_empty_child_edges.push({kind:"Q9_Q7",parent:q.index,current_position:i,child:l.q7_query});
    });
    if(links.length)live9.add(q.index);
    output9.set(q.index,{...q,Z:links,origin_filter:projectedMap(q,"retained_Z_positions","Z",pos),adjacent_projection:{retained_Z_positions:pos}});
  }
  const outputB=new Map(),liveB=new Set();
  for(const q of graph.queries){
    ensure(Array.isArray(q.C),"B C edges");const cp=[],cs=[];
    q.C.forEach((c,ci)=>{
      ensure(Array.isArray(c.D),"C D edges");const dp=[],ds=[];
      c.D.forEach((d,di)=>{
        const old=Q9.get(d.q9_query),child=output9.get(d.q9_query);
        ensure(old&&child&&same(old.D,d.D)&&same(old.Z,d.Z)&&d.Z_count===old.Z.length,"Canonical input D/Z cache");
        if(live9.has(d.q9_query)){dp.push(di);ds.push({...d,Z:child.Z,Z_count:child.Z.length});}
        else removed.upper_empty_child_edges.push({kind:"B_Q9",parent:q.index,current_c_position:ci,current_d_position:di,child:d.q9_query});
      });
      if(ds.length){cp.push(ci);cs.push({...c,D:ds,origin_filter:projectedMap(c,"retained_D_positions","D",dp),adjacent_projection:{retained_D_positions:dp}});}
    });
    if(cs.length)liveB.add(q.index);
    outputB.set(q.index,{...q,C:cs,origin_filter:projectedMap(q,"retained_C_positions","C",cp),adjacent_projection:{retained_C_positions:cp}});
  }
  const extended=[];
  graph.extended.forEach((s,si)=>{
    ensure(Array.isArray(s.choices)&&s.origin_filter&&nat(s.origin_filter.source_extended_position),"Original extended root coordinate");
    const ep=[],choices=[];
    s.choices.forEach((e,ei)=>{
      ensure(Array.isArray(e.B),"E B edges");const bp=[],bs=[];
      e.B.forEach((b,bi)=>{
        const old=B.get(b.query_index),child=outputB.get(b.query_index);
        ensure(old&&child&&same(old.B,b.B)&&b.C_count===old.C.length,"SAME root B and exact C count");
        if(liveB.has(b.query_index)){bp.push(bi);bs.push({...b,C_count:child.C.length});}
        else removed.upper_empty_child_edges.push({kind:"ROOT_B",current_s_position:si,current_e_position:ei,current_b_position:bi,child:b.query_index});
      });
      if(bs.length){ep.push(ei);choices.push({...e,B:bs,origin_filter:projectedMap(e,"retained_B_positions","B",bp),adjacent_projection:{retained_B_positions:bp}});}
    });
    if(choices.length)extended.push({...s,choices,origin_filter:projectedMap(s,"retained_choice_positions","choices",ep),
      adjacent_projection:{input_extended_position:si,retained_choice_positions:ep}});
  });
  ensure(removed.upper_empty_child_edges.length===0,"The fixed matrix removes no Q3 query, so no upper edge may disappear");
  const tables={queries:graph.queries.map(q=>outputB.get(q.index)),extended,
    q9_outputs:graph.q9_outputs.map(q=>output9.get(q.index)),q7_outputs:graph.q7_outputs.map(q=>output7.get(q.index)),
    q5_outputs:graph.q5_outputs.map(q=>output5.get(q.index)),q3_queries:graph.q3_queries.filter(q=>live3.has(q.index)).map(q=>output3.get(q.index)),
    q1_queries:graph.q1_queries.filter(q=>output1.has(q.index)).map(q=>output1.get(q.index))};
  const reachable={B:new Set(),Q9:new Set(),Q7:new Set(),Q5:new Set(),Q3:new Set(),Q1:new Set()};
  for(const s of extended)for(const e of s.choices)for(const b of e.B)reachable.B.add(b.query_index);
  for(const id of reachable.B)for(const c of outputB.get(id).C)for(const d of c.D)reachable.Q9.add(d.q9_query);
  for(const id of reachable.Q9)for(const z of output9.get(id).Z)reachable.Q7.add(z.q7_query);
  for(const id of reachable.Q7)for(const v of output7.get(id).V_links)reachable.Q5.add(v.q5_query);
  for(const id of reachable.Q5)for(const w of output5.get(id).Q5_links)reachable.Q3.add(w.q3_query);
  for(const id of reachable.Q3)for(const w of output3.get(id).Q1_links)reachable.Q1.add(w.q1_query);
  const live={B:liveB,Q9:live9,Q7:live7,Q5:live5,Q3:live3,Q1:retainedQ1};
  for(const kind of Object.keys(live))ensure(reachable[kind].size===live[kind].size&&[...live[kind]].every(x=>reachable[kind].has(x)),"Exact root reachability "+kind);
  for(const q of tables.q1_queries)ensure(q===Q1.get(q.index),"No endpoint or field inside a retained Q1 query is changed");
  for(const q of tables.q3_queries){
    const old=Q3.get(q.index),p=q.adjacent_projection;
    q.kept_endpoints.forEach((row,i)=>ensure(row===old.kept_endpoints[p.retained_endpoint_positions[i]]&&
      q.origin_filter.retained_endpoint_positions[i]===old.origin_filter.retained_endpoint_positions[p.retained_endpoint_positions[i]]&&
      q.retained_endpoint_indices[i]===old.retained_endpoint_indices[p.retained_endpoint_positions[i]],"Literal Q3 row, original coordinate, census history"));
    q.kept_words.forEach((w,i)=>ensure(w===old.kept_words[p.retained_word_positions[i]]&&
      q.origin_filter.retained_word_positions[i]===old.origin_filter.retained_word_positions[p.retained_word_positions[i]]&&
      q.retained_word_indices[i]===old.retained_word_indices[p.retained_word_positions[i]],"Literal Q3 word and both position domains"));
    q.Q1_links.forEach((l,i)=>ensure(l===old.Q1_links[p.retained_Q1_link_positions[i]]&&
      q.origin_filter.retained_Q1_link_positions[i]===old.origin_filter.retained_Q1_link_positions[p.retained_Q1_link_positions[i]],"Literal Q1 link and composed original position"));
  }
  for(const q of tables.queries)for(const c of q.C)for(const d of c.D)
    ensure(d.Z===output9.get(d.q9_query).Z&&d.Z_count===d.Z.length,"Synchronized canonical cached Z");
  const sets={E:new Set(),C:new Set(),D:new Set(),V:new Set(),Q5:new Set(),Q3:new Set(),Q1:new Set(),EP1:new Set()};
  const fourth=Object.fromEntries(Object.keys(graph.after.S_by_fourth).map(k=>[k,0]));
  const edges={S_E:0,S_E_B:0,B_C:0,C_D:0,D_Z_in_B_context:0,Z_V:0,Q7_Q5:0};
  for(const s of extended){fourth[s.S[3]]=(fourth[s.S[3]]||0)+1;
    for(const e of s.choices){sets.E.add(key(e.E));edges.S_E++;edges.S_E_B+=e.B.length;}}
  for(const q of tables.queries)for(const c of q.C){sets.C.add(key(c.C));edges.B_C++;edges.C_D+=c.D.length;
    for(const d of c.D){sets.D.add(key(d.D));edges.D_Z_in_B_context+=d.Z.length;}}
  for(const q of tables.q7_outputs){edges.Z_V+=q.V_links.length;for(const l of q.V_links)sets.V.add(key(l.V));}
  for(const q of tables.q5_outputs){edges.Q7_Q5+=q.Q5_links.length;for(const l of q.Q5_links)sets.Q5.add(key(l.Q5));}
  for(const q of tables.q3_queries)for(const w of q.kept_words)sets.Q3.add(key(w));
  for(const q of tables.q1_queries){for(const w of q.kept_words)sets.Q1.add(key(w));for(const row of q.kept_endpoints)sets.EP1.add(key(row));}
  function frontier(name,set){
    ensure(Array.isArray(graph[name]),"Saved frontier "+name);
    const rows=graph[name].filter(x=>set.has(key(x)));
    ensure(rows.length===set.size,"Exact ordered frontier projection "+name);return rows;
  }
  const frontiers={unique_V:frontier("unique_V",sets.V),unique_Q5:frontier("unique_Q5",sets.Q5),
    unique_Q3:frontier("unique_Q3",sets.Q3),unique_Q1:frontier("unique_Q1",sets.Q1),unique_Q1_endpoint_rows:frontier("unique_Q1_endpoint_rows",sets.EP1)};
  const after={S:extended.length,S_by_fourth:fourth,E:sets.E.size,B:liveB.size,C:sets.C.size,D:sets.D.size,Z:live7.size,V:sets.V.size,
    Q5:sets.Q5.size,Q3:sets.Q3.size,Q1:sets.Q1.size,Q5_queries:live5.size,Q3_queries:live3.size,Q1_queries:retainedQ1.size,Q1_nonempty_queries:retainedQ1.size,
    Q3_word_occurrences:tables.q3_queries.reduce((n,q)=>n+q.kept_words.length,0),Q3_endpoint_occurrences:tables.q3_queries.reduce((n,q)=>n+q.kept_endpoints.length,0),
    Q1_word_occurrences:tables.q1_queries.reduce((n,q)=>n+q.kept_words.length,0),Q1_endpoint_occurrences:tables.q1_queries.reduce((n,q)=>n+q.kept_endpoints.length,0),
    unique_Q1_endpoint_rows:sets.EP1.size,retained_association_edges:edges};
  ensure(graph.after.Q3_endpoint_occurrences===threeCursor&&graph.after.Q1_endpoint_occurrences===oneCursor&&
    graph.after.Q3_queries===Q3.size&&graph.after.Q1_queries===Q1.size,"Exact predecessor endpoint counts");
  const delta={};
  for(const [name,before]of Object.entries(graph.after))if(typeof before==="number"){
    ensure(nat(before)&&nat(after[name])&&after[name]<=before,"Monotone retained count "+name);
    delta[name]={before,after:after[name],removed:before-after[name]};
  }
  ensure(delta.Q3_endpoint_occurrences.removed===25&&delta.Q3_word_occurrences.removed===14&&delta.Q3_queries.removed===0,"Exact Q3 projection delta");
  ensure(delta.Q1_queries.removed===removed.q1_orphan_queries.length&&
    delta.Q1_endpoint_occurrences.removed===removed.q1_orphan_queries.reduce((n,q)=>n+q.endpoint_count,0),"Every removed Q1 origin belongs to an explicitly orphaned whole query");
  for(const name of ["S","E","B","C","D","Z","V","Q5","Q5_queries"])ensure(after[name]===graph.after[name],"No upper query/word disappearance "+name);
  const sameCounts=(a,b)=>Object.keys(a).length===Object.keys(b).length&&Object.entries(a).every(([k,v])=>Object.prototype.hasOwnProperty.call(b,k)&&v===b[k]);
  ensure(sameCounts(after.S_by_fourth,graph.after.S_by_fourth)&&sameCounts(edges,graph.after.retained_association_edges),"Unchanged upper root classes and edge counts");
  for(const name of ["queries","q9_outputs","q7_outputs","q5_outputs"])
    ensure(tables[name].length===graph[name].length&&tables[name].every((q,i)=>q.index===graph[name][i].index),"Original primary slots "+name);
  const positionMaps={q3_queries:[],q1_queries:[],extended:[]};
  graph.q3_queries.forEach((q,i)=>{if(live3.has(q.index))positionMaps.q3_queries.push({query:q.index,input_query_position:i,output_query_position:positionMaps.q3_queries.length});});
  graph.q1_queries.forEach((q,i)=>{if(retainedQ1.has(q.index))positionMaps.q1_queries.push({query:q.index,input_query_position:i,output_query_position:positionMaps.q1_queries.length,endpoint_positions_unchanged:true});});
  extended.forEach((s,i)=>positionMaps.extended.push({input_position:s.adjacent_projection.input_extended_position,output_position:i,original_position:s.origin_filter.source_extended_position}));
  const dataFields=new Set([...Object.keys(tables),...Object.keys(frontiers)]),predecessorMetadata={};
  for(const [name,value]of Object.entries(graph))if(!dataFields.has(name))predecessorMetadata[name]=value;
  return {
    schema:"p196-q3-adjacent-origin-graph-projection/v1",
    status:"COMPUTATIONAL_NECESSARY_GRAPH_WITH_REQUIRED_PAIR_MATRIX",
    source_graph:GRAPH,origin_coordinate_graph:ORIGINAL,input_identities:inputIds,
    pair_constraint_companion:{identity:MATRIX,transport_identity:TRANSPORT,transport,complete_matrix_retained:true,
      embedding:"The immutable complete matrix is a required separate companion, not duplicated here.",
      pair_key_columns:matrix.pair_key_columns,
      application:"A retained Q3/Q1 path additionally requires its exact original-coordinate pair_decisions entry to be true.",
      retained_Q1_row_does_not_allow_every_pair:true,global_Q1_mask_produced:false},
    predecessor_metadata:predecessorMetadata,before:graph.after,after,delta,...tables,...frontiers,
    matrix_coverage:matrixCounts,removed,position_maps:positionMaps,
    index_layout:{primary_query_arrays:"Original B/Q9/Q7/Q5 slots and IDs remain fixed.",
      sparse_query_arrays:"Q3/Q1 IDs are never renumbered; position_maps records immediate input/output array positions.",
      original_origin_positions:"Every origin_filter map remains composed back to origin_coordinate_graph f7cf.",
      immediate_positions:"Each adjacent_projection position array addresses the corresponding immediate source_graph a50b record.",
      historical_census_positions:"Q3 retained_endpoint_indices and retained_word_indices remain literal historical census coordinates.",
      Q1:"Retained query objects, endpoint triples, ordering, multiplicity, image ports and original maps are unchanged.",
      upper_fields:"Historical raw counts, roots, epochs and unrelated record fields stay literal; after holds current retained counts.",
      companion:"The complete e07d matrix retains all original-coordinate pairs, including rejected and projected-away origins."},
    checks:{exact_input_identities:true,complete_matrix_origin_pair_support_coverage:true,
      expected_25_origins_14_links_0_queries:true,all_original_position_maps_composed:true,historical_Q3_indices_preserved:true,
      literal_retained_Q1_queries:true,orphan_removal_separate_from_impossibility:true,
      upper_edges_removed_only_for_empty_child_queries:true,no_upper_query_disappearance:true,root_reachability_exact:true,
      canonical_cached_Z_synchronized:true,full_matrix_required_for_pair_admissibility:true,cross_level_endpoint_equality_added:false},
    actions:{new_projection_invocations:1,saved_boolean_pair_reads:pairCursor,old_transform_invocations:0,
      scalar_predicate_evaluations:0,inverse_queries:0,terminal_checker_evaluations:0,census_queries:0,lean_invocations:0,
      native_actions:0,original_endpoint_calls:0,intake_invocations:0,ref_mutations:0},
    qualification:"This is a lossless ordered projection of saved necessary associations, with the exact source graph and complete pair matrix retained as authorities. Removing a Q1 query means only that it has no retained Q3 parent link. Rows in other queries cannot substitute for exact-query support. Surviving graph rows alone do not establish an allowed pair, a globally compatible carry witness, a physical realization, or a Lean finite-coverage certificate."
  };
}
