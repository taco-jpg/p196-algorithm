function buildJointThreeFiveOneOriginFactors(input, hash) {
  "use strict";
  const GRAPH={git_blob:"a50bba1cafdbda80422e7e3fa462730ea1e62128",bytes:4976322,sha256:"351e68ef8b14fc08389eb169ab68e4ec5b344774859f515a2871a3af8ee94a0d"};
  const MATRIX13={git_blob:"e07d64a18466629e001bacd9f2c553e9c4aa1724",bytes:7615372,sha256:"17a393e4002048fef89d2f123c9584fe0282e06876b84bd9c7f5aef9b66f9168"};
  const ANNOTATIONS={git_blob:"d022e10deb1ed6e7ab00fa29111429f82e5dde5f",bytes:485205,sha256:"e410744ebaf6df4773864611557e3bb60c9549d06c9254f62ba90aa43678bf5f"};
  const PREDICATE35={git_blob:"420df1a8baa38017737cf0c743314df24bf3fe4b",bytes:15812,sha256:"1729493e8efe418e8b2e8c30a949e0450e4ab0fd3edcaeea1bc2997139392c9d"};
  const PREDICATE13={git_blob:"40ba6680db858ad8e000a4bcd8f17a8fc1c1dd41",bytes:13339,sha256:"7507b4d49130ef83b20951e530c0ebbdeb90c7cc6762bf4a1c9c9db0acf4e38a"};
  const ORIGINAL={git_blob:"f7cfb5c0ebb068c1f184187fe02ab12659c104a9",bytes:6247286,sha256:"ebbdc48d3eb6cdfe4fc6354a5d787eba1f5bae66d95f3f6ec851fbf497031ae7"};
  const MASK={git_blob:"b13a08b927816d512bda85f2f0b173a4a4d10e8f",bytes:1494724,sha256:"3fc1b5f350a48db81a19bb2c14fcc6023da07527a7fb14af1398c98274728816"};
  const CONTRACT="0213f1723643658cbab7506385ef0c49363210a1";
  const JOINT_SOURCE="e68fb2ec0a1c169864207309fa7b6d8dcb9bb85d";
  const CUT=10;
  const ensure=(ok,message)=>{if(!ok)throw Error(message);};
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  const bit=x=>x===0||x===1;
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const key=x=>JSON.stringify(x);
  const sameId=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  ensure(input&&hash&&typeof hash.id==="function","Exact input texts and pinned hash.id required");
  for(const [field,id] of [["graph_text",GRAPH],["matrix13_text",MATRIX13],["q5_annotations_text",ANNOTATIONS],["predicate35_source_text",PREDICATE35]]) {
    ensure(typeof input[field]==="string"&&sameId(hash.id(input[field]),id),"Exact input identity: "+field);
  }
  const graph=JSON.parse(input.graph_text),matrix=JSON.parse(input.matrix13_text),annotations=JSON.parse(input.q5_annotations_text);
  ensure(graph.schema==="p196-q1-endpoint-origin-upward-filter/v1"&&graph.status==="COMPUTATIONAL_ONLY_NECESSARY_SAME_WORD_GRAPH","Base graph scope");
  ensure(sameId(graph.source_graph,ORIGINAL)&&sameId(graph.input_identities.mask,MASK),"Inherited graph and mask");
  ensure(matrix.schema==="p196-q1-q3-adjacent-origin-matrix/v1"&&matrix.common_cut===CUT,"Existing pair-matrix scope");
  ensure(sameId(matrix.input_graph,GRAPH)&&sameId(matrix.original_origin_graph,ORIGINAL)&&sameId(matrix.preceding_origin_mask,MASK)&&sameId(matrix.predicate_source,PREDICATE13),"Existing matrix provenance");
  ensure(same(matrix.pair_key_columns,["q3_original_query","q3_original_endpoint_position","q1_original_query","q1_original_endpoint_position","allow"]),"Existing matrix coordinate columns");
  ensure(annotations.schema==="p196-recovered-original-q5-endpoint-annotations/v1"&&annotations.origin_key.namespace==="original-q5-census-kept-endpoint/v1","Recovered Q5 origin namespace");
  ensure(annotations.exact_semantics.cut===CUT&&annotations.exact_semantics.source_state===1&&same(annotations.exact_semantics.full_cut_ports,[1,0]),"Recovered Q5 semantics");
  function word(w,label) {
    ensure(Array.isArray(w)&&w.length===CUT&&w.every(x=>nat(x)&&x<=18),label+" bounded ten-cell word");
  }
  function row(r,label) {
    ensure(Array.isArray(r)&&r.length===3&&bit(r[1])&&bit(r[2]),label+" distinct source/image bits");
    word(r[0],label);
  }
  function positions(xs,n,label) {
    ensure(Array.isArray(xs)&&xs.length===n&&xs.every(nat),label+" position coverage");
    for(let i=1;i<xs.length;i++)ensure(xs[i-1]<xs[i],label+" strict original-position order");
  }
  function records(qs,label) {
    ensure(Array.isArray(qs),label+" records");
    const out=new Map();
    for(const q of qs) {
      ensure(q&&nat(q.index)&&!out.has(q.index),label+" sparse query ID");
      ensure(Array.isArray(q.kept_endpoints)&&q.kept_endpoints.length>0&&Array.isArray(q.kept_words)&&q.origin_filter,label+" retained rows");
      positions(q.origin_filter.retained_endpoint_positions,q.kept_endpoints.length,label+" endpoint");
      positions(q.origin_filter.retained_word_positions,q.kept_words.length,label+" word");
      const projected=new Set(),declared=new Set();
      for(const w of q.kept_words){word(w,label);ensure(!declared.has(key(w)),label+" duplicate projected word");declared.add(key(w));}
      for(const r of q.kept_endpoints){row(r,label);ensure(declared.has(key(r[0])),label+" endpoint word absent");projected.add(key(r[0]));}
      ensure(projected.size===declared.size,label+" complete word projection");
      out.set(q.index,q);
    }
    return out;
  }
  const Q1=records(graph.q1_queries,"Q1"),Q3=records(graph.q3_queries,"Q3");
  const oneOrigins=new Map(),threeOrigins=new Map(),threeByQuery=new Map();
  let expected13Pairs=0;
  for(const q of graph.q1_queries) {
    word(q.Q3,"Q1 target");
    q.kept_endpoints.forEach((r,p)=>{
      const origin=[q.index,q.origin_filter.retained_endpoint_positions[p]];
      ensure(!oneOrigins.has(key(origin)),"Duplicate inherited Q1 origin");
      oneOrigins.set(key(origin),{key:origin,row:r,current_position:p,target_word:q.Q3});
    });
  }
  const referencedQ1=new Set();
  for(const q of graph.q3_queries) {
    word(q.Q5,"Q3 target");
    ensure(Array.isArray(q.Q1_links)&&same(q.kept_words,q.Q1_links.map(l=>l.Q3)),"Ordered Q3-to-Q1 links");
    positions(q.origin_filter.retained_Q1_link_positions,q.Q1_links.length,"Q3 child link");
    ensure(Array.isArray(q.retained_endpoint_indices)&&q.retained_endpoint_indices.length===q.kept_endpoints.length&&q.retained_endpoint_indices.every(nat),"Separate historical Q3 census coordinates");
    const links=new Map();
    q.Q1_links.forEach((l,p)=>{
      ensure(l&&nat(l.q1_query),"Q1 child ID");
      const child=Q1.get(l.q1_query),wk=key(l.Q3);
      ensure(child&&same(child.Q3,l.Q3)&&!links.has(wk),"Exact Q1 child and input");
      ensure(l.Q1_count===child.kept_words.length&&l.Q1_endpoint_count===child.kept_endpoints.length,"Q1 current child counts");
      links.set(wk,{child,current_position:p,position_in_f7cf:q.origin_filter.retained_Q1_link_positions[p]});
      referencedQ1.add(child.index);
    });
    const origins=[];
    q.kept_endpoints.forEach((r,p)=>{
      const link=links.get(key(r[0]));
      ensure(link&&same(link.child.Q3,r[0]),"SAME Q3 endpoint and Q1 input");
      const origin=[q.index,q.origin_filter.retained_endpoint_positions[p]];
      ensure(!threeOrigins.has(key(origin)),"Duplicate inherited Q3 origin");
      const item={key:origin,row:r,current_position:p,historical_census_endpoint_index:q.retained_endpoint_indices[p],q1_query:link.child.index,q1_link:{current_position:link.current_position,original_position:link.position_in_f7cf}};
      threeOrigins.set(key(origin),item);origins.push(item);
      expected13Pairs+=link.child.kept_endpoints.length;
      ensure(nat(expected13Pairs),"Existing pair count overflow");
    });
    threeByQuery.set(q.index,origins);
  }
  ensure(referencedQ1.size===Q1.size&&[...Q1.keys()].every(q=>referencedQ1.has(q)),"Existing Q1 reachability");
  ensure(Array.isArray(matrix.q1_origins)&&matrix.q1_origins.length===oneOrigins.size&&Array.isArray(matrix.q3_origins)&&matrix.q3_origins.length===threeOrigins.size,"Existing matrix origin coverage");
  const seenOne=new Set(),seenThree=new Set();
  for(const x of matrix.q1_origins) {
    const k=key(x.key),r=oneOrigins.get(k);
    ensure(r&&!seenOne.has(k)&&same(x.row,r.row)&&x.current_position===r.current_position&&same(x.target_word,r.target_word),"Literal matrix Q1 origin");
    seenOne.add(k);
  }
  for(const x of matrix.q3_origins) {
    const k=key(x.key),r=threeOrigins.get(k);
    ensure(r&&!seenThree.has(k)&&same(x.row,r.row)&&x.current_position===r.current_position&&x.historical_census_endpoint_index===r.historical_census_endpoint_index&&x.q1_query===r.q1_query&&same(x.q1_link,r.q1_link),"Literal matrix Q3 origin and child");
    seenThree.add(k);
  }
  // Validate saved Boolean decisions; do not recompute the Q1/Q3 predicate.
  ensure(Array.isArray(matrix.pair_decisions)&&matrix.pair_decisions.length===expected13Pairs,"Complete existing pair inventory");
  const oldDecisions=new Map();
  for(const p of matrix.pair_decisions) {
    ensure(Array.isArray(p)&&p.length===5&&p.slice(0,4).every(nat)&&typeof p[4]==="boolean","Existing pair shape");
    const tk=key([p[0],p[1]]),ok=key([p[2],p[3]]),t=threeOrigins.get(tk),o=oneOrigins.get(ok),pk=key(p.slice(0,4));
    ensure(t&&o&&t.q1_query===p[2]&&same(o.target_word,t.row[0])&&!oldDecisions.has(pk),"Exact existing pair path");
    oldDecisions.set(pk,p[4]);
  }
  ensure(Array.isArray(matrix.q3_endpoint_support)&&matrix.q3_endpoint_support.length===threeOrigins.size,"Existing child-support coverage");
  const inheritedChildren=new Map();
  for(const s of matrix.q3_endpoint_support) {
    const tk=key(s.key),t=threeOrigins.get(tk);
    ensure(t&&!inheritedChildren.has(tk)&&s.q1_query===t.q1_query&&typeof s.allow==="boolean","Saved child-support key");
    const child=Q1.get(t.q1_query),expected=[];
    child.kept_endpoints.forEach((r,p)=>{
      const originalPosition=child.origin_filter.retained_endpoint_positions[p],pk=key([t.key[0],t.key[1],child.index,originalPosition]);
      ensure(oldDecisions.has(pk),"Missing inherited pair decision");
      if(oldDecisions.get(pk))expected.push(originalPosition);
    });
    ensure(same(s.compatible_q1_original_positions,expected)&&s.allow===(expected.length>0),"Exact inherited compatible Q1 children");
    inheritedChildren.set(tk,{q1_query:s.q1_query,positions:s.compatible_q1_original_positions.slice()});
  }
  ensure(graph.after&&graph.after.Q1_queries===Q1.size&&graph.after.Q3_queries===Q3.size&&graph.after.Q1_endpoint_occurrences===oneOrigins.size&&graph.after.Q3_endpoint_occurrences===threeOrigins.size,"Base graph inventory");
  ensure(matrix.counts&&matrix.counts.q1_origins===oneOrigins.size&&matrix.counts.q3_origins===threeOrigins.size&&matrix.counts.pairs===expected13Pairs,"Existing matrix counts");
  ensure(Array.isArray(annotations.queries)&&annotations.queries.length===1038&&Array.isArray(graph.q5_outputs)&&graph.q5_outputs.length===annotations.queries.length,"Original Q5 slots");
  const fiveSaved=new Map(),fiveRowsByQuery=new Map();
  let originalFiveEndpoints=0,originalFiveWords=0,originalFiveNonempty=0;
  annotations.queries.forEach((q,i)=>{
    ensure(q&&q.index===i&&Array.isArray(q.kept_endpoints)&&Array.isArray(q.kept_words),"Original Q5 query index");
    word(q.Q7,"Original Q7 input");
    const byWord=new Map(),projection=new Map();
    q.kept_endpoints.forEach((r,p)=>{
      row(r,"Original Q5 endpoint");
      const wk=key(r[0]);
      if(!byWord.has(wk))byWord.set(wk,[]);
      byWord.get(wk).push({key:[q.index,p],row:r});
      projection.set(wk,r[0]);
    });
    ensure(same([...projection.values()],q.kept_words),"Original Q5 word projection");
    fiveSaved.set(q.index,q);fiveRowsByQuery.set(q.index,byWord);
    originalFiveEndpoints+=q.kept_endpoints.length;originalFiveWords+=q.kept_words.length;
    if(q.kept_endpoints.length)originalFiveNonempty++;
  });
  ensure(originalFiveEndpoints===7172&&originalFiveWords===3843&&originalFiveNonempty===707,"Sealed original Q5 inventory");
  ensure(annotations.counts.queries===1038&&annotations.counts.endpoint_occurrences===originalFiveEndpoints&&annotations.counts.word_occurrences===originalFiveWords,"Annotation count binding");
  const contexts=[],contextByQuery=new Map(),selectedFiveKeys=new Set(),referencedQ3=new Set();
  let expected35Pairs=0,expectedContexts=0;
  graph.q5_outputs.forEach((q,i)=>{
    const original=fiveSaved.get(q.index);
    ensure(q.index===i&&original&&same(q.Q7,original.Q7)&&Array.isArray(q.Q5)&&Array.isArray(q.Q5_links)&&same(q.Q5,q.Q5_links.map(l=>l.Q5)),"Literal Q5 slots and links");
    ensure(q.origin_filter,"Q5 inherited link-position map");
    positions(q.origin_filter.retained_Q5_link_positions,q.Q5_links.length,"Q5 graph link");
    const seenWords=new Set(),local=[];
    q.Q5_links.forEach((l,p)=>{
      word(l.Q5,"Q5 link input");
      ensure(nat(l.q3_query)&&nat(l.original_link_position),"Q5 inherited child and link coordinates");
      const child=Q3.get(l.q3_query),wk=key(l.Q5),fives=fiveRowsByQuery.get(q.index).get(wk);
      ensure(child&&same(child.Q5,l.Q5)&&!seenWords.has(wk)&&fives&&fives.length>0,"Exact Q5 word and original endpoint coverage");
      ensure(l.Q3_count===child.kept_words.length&&l.Q3_endpoint_count===child.kept_endpoints.length,"Current Q3 child counts");
      seenWords.add(wk);referencedQ3.add(child.index);
      const ctx={q5_query:q.index,current_link_position:p,link_position_in_f7cf:q.origin_filter.retained_Q5_link_positions[p],inherited_original_link_position:l.original_link_position,Q5:l.Q5,q3_query:child.index,fives,threes:threeByQuery.get(child.index)};
      contexts.push(ctx);local.push(ctx);
      for(const f of fives){ensure(!selectedFiveKeys.has(key(f.key)),"Q5 occurrence assigned to multiple word links");selectedFiveKeys.add(key(f.key));}
      expected35Pairs+=fives.length*ctx.threes.length;
      expectedContexts+=ctx.threes.length;
      ensure(nat(expected35Pairs)&&nat(expectedContexts),"New factor inventory overflow");
    });
    contextByQuery.set(q.index,local);
  });
  ensure(referencedQ3.size===Q3.size&&[...Q3.keys()].every(q=>referencedQ3.has(q)),"Current Q3 incoming-link coverage");
  // The four scalar helpers below are literal copies of the independently reviewed690a source.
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
  const threeFactors=[],threeFactorByKey=new Map();
  for(const q of graph.q3_queries)for(const t of threeByQuery.get(q.index)) {
    const image=aligned(t.row[0],1,t.row[1]);
    const inlet=exitCarry(image,0),initialPad=1+exitCarry(image.slice().reverse(),t.row[2]);
    const pad=prefixSeamPad(image,t.row[2],initialPad),children=inheritedChildren.get(key(t.key));
    ensure(image.length===CUT&&image.every(x=>nat(x)&&x<=18)&&bit(inlet)&&initialPad>=1&&initialPad<=2&&nat(pad)&&pad<=9,"Q3 exact reconstructed image and variable pad");
    const factor={key:t.key,row:t.row,current_position:t.current_position,historical_census_endpoint_index:t.historical_census_endpoint_index,q1_query:t.q1_query,q1_link:t.q1_link,
      compatible_q1_original_positions:children.positions,
      seam:{image_prefix:image,inlet,initial_pad:initialPad,pad,image_endpoint:t.row[2],pad_plus_inlet:pad+inlet,
        requires_five_source_zero:pad+inlet<t.row[2],
        requires_five_source_one:t.row[2]+10<=pad+inlet}};
    threeFactors.push(factor);threeFactorByKey.set(key(t.key),factor);
  }
  const fiveOrigins=[],pairDecisions=[],fiveEndpointSupport=[],fiveLinkSupport=[],fiveQuerySupport=[],contextualThreeSupport=[];
  const seenNewPairs=new Set();
  let allowed35=0,rejected35=0,jointSupported35=0,factoredJointPathCount=0,supportedFiveOrigins=0,supportedFiveLinks=0;
  for(const q of graph.q5_outputs) {
    let querySupported=false;
    for(const ctx of contextByQuery.get(q.index)) {
      const supportedFivePositions=[],byThree=new Map();
      for(const t of ctx.threes)byThree.set(key(t.key),{allowed:[],supported:[]});
      for(const f of ctx.fives) {
        const allowedThree=[],supportedThree=[];
        fiveOrigins.push({key:f.key,row:f.row,q7_input:q.Q7,q3_query:ctx.q3_query,q5_link:{current_position:ctx.current_link_position,position_in_f7cf:ctx.link_position_in_f7cf,inherited_original_link_position:ctx.inherited_original_link_position}});
        for(const t of ctx.threes) {
          const factor=threeFactorByKey.get(key(t.key)),seam=factor.seam;
          // Q5's source endpoint is constrained. Its image endpoint remains part of the literal row.
          const allow=(!seam.requires_five_source_zero||f.row[1]===0)&&(!seam.requires_five_source_one||f.row[1]===1);
          const pk=[f.key[0],f.key[1],t.key[0],t.key[1]];
          ensure(!seenNewPairs.has(key(pk)),"Duplicate new pair key");seenNewPairs.add(key(pk));
          pairDecisions.push([...pk,allow]);
          if(allow) {
            allowed35++;allowedThree.push(t.key[1]);byThree.get(key(t.key)).allowed.push(f.key[1]);
            if(factor.compatible_q1_original_positions.length>0) {
              jointSupported35++;supportedThree.push(t.key[1]);byThree.get(key(t.key)).supported.push(f.key[1]);
              factoredJointPathCount+=factor.compatible_q1_original_positions.length;
              ensure(nat(factoredJointPathCount),"Factored path count overflow");
            }
          } else rejected35++;
        }
        const allow=supportedThree.length>0;
        fiveEndpointSupport.push({key:f.key,q3_query:ctx.q3_query,allow,
          allowed_q3_original_positions:allowedThree,joint_supported_q3_original_positions:supportedThree});
        if(allow){supportedFiveOrigins++;supportedFivePositions.push(f.key[1]);querySupported=true;}
      }
      const linkAllow=supportedFivePositions.length>0;
      if(linkAllow)supportedFiveLinks++;
      fiveLinkSupport.push({key:[q.index,ctx.link_position_in_f7cf],current_position:ctx.current_link_position,inherited_original_link_position:ctx.inherited_original_link_position,Q5:ctx.Q5,q3_query:ctx.q3_query,allow:linkAllow,supported_q5_census_endpoint_positions:supportedFivePositions});
      for(const t of ctx.threes) {
        const support=byThree.get(key(t.key)),factor=threeFactorByKey.get(key(t.key));
        contextualThreeSupport.push({key:[q.index,ctx.link_position_in_f7cf,t.key[0],t.key[1]],
          q1_query:factor.q1_query,allow:support.supported.length>0,
          allowed_q5_census_endpoint_positions:support.allowed,
          joint_supported_q5_census_endpoint_positions:support.supported,
          compatible_q1_original_positions:factor.compatible_q1_original_positions});
      }
    }
    fiveQuerySupport.push([q.index,querySupported]);
  }
  ensure(threeFactors.length===threeOrigins.size&&fiveOrigins.length===selectedFiveKeys.size,"Complete original-origin factor coverage");
  ensure(pairDecisions.length===expected35Pairs&&allowed35+rejected35===expected35Pairs,"Complete new pair relation");
  ensure(fiveEndpointSupport.length===fiveOrigins.length&&fiveLinkSupport.length===contexts.length&&fiveQuerySupport.length===graph.q5_outputs.length&&contextualThreeSupport.length===expectedContexts,"Complete contextual support records");
  // Canonicalize only new output arrays to the original census occurrence order.
  const byFiveOrigin=(a,b)=>a.key[0]-b.key[0]||a.key[1]-b.key[1];
  const orderedFiveOrigins=fiveOrigins.slice().sort(byFiveOrigin);
  const orderedFiveSupport=fiveEndpointSupport.slice().sort(byFiveOrigin);
  return {
    schema:"p196-q5-q3-q1-joint-origin-factors/v1",
    status:"COMPUTATIONAL_NECESSARY_PATH_FACTORS_NATIVE_QUALIFICATION_EXTERNAL",
    input_graph:GRAPH,original_origin_graph:ORIGINAL,preceding_origin_mask:MASK,
    original_q5_annotations:ANNOTATIONS,existing_one_three_matrix:MATRIX13,predicate35_source:PREDICATE35,
    source_contract:CONTRACT,joint_Lean_source:JOINT_SOURCE,common_cut:CUT,
    origin_namespaces:{q5:"original Q5 census kept_endpoints position",q3:"f7cf endpoint position inherited by e07d",q1:"f7cf endpoint position inherited by e07d"},
    new35_pair_key_columns:["q5_original_query","q5_original_kept_endpoint_position","q3_original_query","q3_endpoint_position_in_f7cf","allow"],
    joint_path_key_columns:["q5_original_query","q5_original_kept_endpoint_position","q3_original_query","q3_endpoint_position_in_f7cf","q1_original_query","q1_endpoint_position_in_f7cf"],
    q5_origins:orderedFiveOrigins,q3_factors:threeFactors,new35_pair_decisions:pairDecisions,
    q5_endpoint_support:orderedFiveSupport,q5_link_support:fiveLinkSupport,q5_query_support:fiveQuerySupport,
    contextual_q3_support:contextualThreeSupport,
    factorization:"A joint path is allowed exactly when its new35 pair is true and its existing e07d pair is true at the identical Q3 key. q3_factors retains the exact e07d compatible Q1 query/positions. No triple Cartesian product is materialized.",
    support_scope:"A rejected incoming Q5 context does not globally reject its Q3 or Q1 origin. Another same-word query or another Q3 occurrence cannot supply a missing path. Both factor companions must survive any subsequent graph projection.",
    counts:{original_q5_queries:annotations.queries.length,original_q5_endpoint_occurrences:originalFiveEndpoints,
      selected_q5_origins:fiveOrigins.length,q5_links:contexts.length,q3_origins:threeOrigins.size,q1_origins:oneOrigins.size,
      inherited13_pairs:expected13Pairs,new35_pairs:expected35Pairs,allowed35_pairs:allowed35,rejected35_pairs:rejected35,
      joint_supported35_pairs:jointSupported35,factorized_joint_path_count:factoredJointPathCount,
      supported_q5_origins:supportedFiveOrigins,supported_q5_links:supportedFiveLinks,
      supported_q5_queries:fiveQuerySupport.filter(x=>x[1]).length,contextual_q3_records:contextualThreeSupport.length},
    checks:{exact_four_input_hashes:true,original_q5_arrays_and_positions:true,inherited_origin_triples:true,
      complete_existing_matrix_validated_without_predicate_recomputation:true,exact_existing_compatible_children:true,
      same_middle_origin_join:true,complete_new_pair_domain:true,duplicate_row_multiplicity:true,
      no_global_word_rejection:true,no_cross_level_endpoint_equality:true,graph_mutated:false,triple_product_materialized:false},
    actions:{adapter_invocations:1,new35_pair_passes:1,existing13_predicate_evaluations:0,
      inverse_queries:0,terminal_checker_evaluations:0,census_queries:0,historical_propagation_runs:0,graph_projection_runs:0,
      accepted_proof_replay:0,lean_invocations:0,native_actions:0,original_endpoint_calls:0,intake_invocations:0,ref_mutations:0},
    formal_necessity:{module:"P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeFiveEndpointCompatibility",
      theorem:"PhaseOneThreeFiveEndpointCompatibility.closing_phase1_phase3_phase5_annotated_endpoint_path",
      premises:"The SAME ClosingOpeningWholeState Q B n, common cut10 and10<=Q1.length; the same actual Q3 triple occurs in both factors.",
      qualification:"The caller must bind the exact native-qualified suppliers. This adapter does not certify finite inverse coverage of all saved queries or physical realization of retained rows."}
  };
}
