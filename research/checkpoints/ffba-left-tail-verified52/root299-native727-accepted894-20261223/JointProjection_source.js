function projectSavedJointThreeFiveOneOrigins(input, hash) {
  "use strict";
  const GRAPH={git_blob:"a50bba1cafdbda80422e7e3fa462730ea1e62128",bytes:4976322,sha256:"351e68ef8b14fc08389eb169ab68e4ec5b344774859f515a2871a3af8ee94a0d"};
  const MATRIX13={git_blob:"e07d64a18466629e001bacd9f2c553e9c4aa1724",bytes:7615372,sha256:"17a393e4002048fef89d2f123c9584fe0282e06876b84bd9c7f5aef9b66f9168"};
  const ANNOTATIONS={git_blob:"d022e10deb1ed6e7ab00fa29111429f82e5dde5f",bytes:485205,sha256:"e410744ebaf6df4773864611557e3bb60c9549d06c9254f62ba90aa43678bf5f"};
  const PREDICATE35={git_blob:"420df1a8baa38017737cf0c743314df24bf3fe4b",bytes:15812,sha256:"1729493e8efe418e8b2e8c30a949e0450e4ab0fd3edcaeea1bc2997139392c9d"};
  const PREDICATE13={git_blob:"40ba6680db858ad8e000a4bcd8f17a8fc1c1dd41",bytes:13339,sha256:"7507b4d49130ef83b20951e530c0ebbdeb90c7cc6762bf4a1c9c9db0acf4e38a"};
  const ORIGINAL={git_blob:"f7cfb5c0ebb068c1f184187fe02ab12659c104a9",bytes:6247286,sha256:"ebbdc48d3eb6cdfe4fc6354a5d787eba1f5bae66d95f3f6ec851fbf497031ae7"};
  const MASK={git_blob:"b13a08b927816d512bda85f2f0b173a4a4d10e8f",bytes:1494724,sha256:"3fc1b5f350a48db81a19bb2c14fcc6023da07527a7fb14af1398c98274728816"};
  const PRODUCER={git_blob:"9e7daad5431a1a956aa2b8561af02cdcd4d77635",bytes:23218,sha256:"4b5f6f1ad329c60f467ab9930d6359fca65d2925ced418acbc446c5ac7cda680"};
  const CONTRACT="0213f1723643658cbab7506385ef0c49363210a1";
  const JOINT_SOURCE="e68fb2ec0a1c169864207309fa7b6d8dcb9bb85d";
  const CUT=10;
  const ensure=(ok,message)=>{if(!ok)throw Error(message);};
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  const bit=x=>x===0||x===1;
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const key=x=>JSON.stringify(x);
  const sameId=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const validId=x=>!!x&&/^[0-9a-f]{40}$/.test(x.git_blob)&&/^[0-9a-f]{64}$/.test(x.sha256)&&nat(x.bytes)&&x.bytes>0;
  ensure(input&&hash&&typeof hash.id==="function","Exact input texts and pinned hash.id required");
  const inputIds={};
  for(const [field,id] of [["graph_text",GRAPH],["matrix13_text",MATRIX13],["q5_annotations_text",ANNOTATIONS]]) {
    ensure(typeof input[field]==="string","Missing exact input "+field);
    inputIds[field]=hash.id(input[field]);
    ensure(sameId(inputIds[field],id),"Exact input identity "+field);
  }
  ensure(typeof input.binding_text==="string"&&typeof input.joint_factors_text==="string","Frozen invocation binding and complete saved factors required");
  inputIds.binding_text=hash.id(input.binding_text);
  const binding=JSON.parse(input.binding_text);
  ensure(binding.schema==="p196-joint-factor-projection-invocation/v1"&&binding.status==="FROZEN_ROOT_INVOCATION"&&binding.common_cut===CUT,"Frozen invocation scope");
  ensure(sameId(binding.input_graph,GRAPH)&&sameId(binding.existing_one_three_matrix,MATRIX13)&&
    sameId(binding.original_q5_annotations,ANNOTATIONS)&&sameId(binding.joint_producer,PRODUCER),"Invocation input and producer identities");
  ensure(validId(binding.joint_factors),"Concrete saved joint-result identity required; no placeholder");
  inputIds.joint_factors_text=hash.id(input.joint_factors_text);
  ensure(sameId(inputIds.joint_factors_text,binding.joint_factors),"Exact complete saved joint-result bytes");
  const graph=JSON.parse(input.graph_text),matrix=JSON.parse(input.matrix13_text),annotations=JSON.parse(input.q5_annotations_text);
  const joint=JSON.parse(input.joint_factors_text),JOINT=binding.joint_factors;
  ensure(graph.schema==="p196-q1-endpoint-origin-upward-filter/v1"&&graph.status==="COMPUTATIONAL_ONLY_NECESSARY_SAME_WORD_GRAPH","Base graph scope");
  ensure(sameId(graph.source_graph,ORIGINAL)&&sameId(graph.input_identities.mask,MASK),"Inherited graph and mask");
  ensure(matrix.schema==="p196-q1-q3-adjacent-origin-matrix/v1"&&matrix.common_cut===CUT,"Existing pair-matrix scope");
  ensure(sameId(matrix.input_graph,GRAPH)&&sameId(matrix.original_origin_graph,ORIGINAL)&&sameId(matrix.preceding_origin_mask,MASK)&&sameId(matrix.predicate_source,PREDICATE13),"Existing matrix provenance");
  ensure(same(matrix.pair_key_columns,["q3_original_query","q3_original_endpoint_position","q1_original_query","q1_original_endpoint_position","allow"]),"Existing matrix coordinate columns");
  ensure(annotations.schema==="p196-recovered-original-q5-endpoint-annotations/v1"&&annotations.origin_key.namespace==="original-q5-census-kept-endpoint/v1","Recovered Q5 origin namespace");
  ensure(annotations.exact_semantics.cut===CUT&&annotations.exact_semantics.source_state===1&&same(annotations.exact_semantics.full_cut_ports,[1,0]),"Recovered Q5 semantics");
  ensure(joint.schema==="p196-q5-q3-q1-joint-origin-factors/v1"&&joint.status==="COMPUTATIONAL_NECESSARY_PATH_FACTORS_NATIVE_QUALIFICATION_EXTERNAL"&&joint.common_cut===CUT,"Complete saved joint-factor scope");
  ensure(sameId(joint.input_graph,GRAPH)&&sameId(joint.original_origin_graph,ORIGINAL)&&sameId(joint.preceding_origin_mask,MASK)&&
    sameId(joint.original_q5_annotations,ANNOTATIONS)&&sameId(joint.existing_one_three_matrix,MATRIX13)&&sameId(joint.predicate35_source,PREDICATE35)&&
    joint.source_contract===CONTRACT&&joint.joint_Lean_source===JOINT_SOURCE,"Joint factor authority");
  ensure(same(joint.new35_pair_key_columns,["q5_original_query","q5_original_kept_endpoint_position","q3_original_query","q3_endpoint_position_in_f7cf","allow"])&&
    same(joint.joint_path_key_columns,["q5_original_query","q5_original_kept_endpoint_position","q3_original_query","q3_endpoint_position_in_f7cf","q1_original_query","q1_endpoint_position_in_f7cf"]),"Distinct original factor coordinates");
  for(const field of ["q5_origins","q3_factors","new35_pair_decisions","q5_endpoint_support","q5_link_support","q5_query_support","contextual_q3_support"])
    ensure(Array.isArray(joint[field]),"Complete saved joint array "+field);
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
  // Only saved Boolean factors are composed below. No carry predicate is evaluated.
  const factorByThree=new Map();
  let factorCursor=0;
  for(const q of graph.q3_queries)for(const t of threeByQuery.get(q.index)) {
    const f=joint.q3_factors[factorCursor++],children=inheritedChildren.get(key(t.key));
    ensure(f&&same(f.key,t.key)&&same(f.row,t.row)&&f.current_position===t.current_position&&
      f.historical_census_endpoint_index===t.historical_census_endpoint_index&&f.q1_query===t.q1_query&&same(f.q1_link,t.q1_link)&&
      same(f.compatible_q1_original_positions,children.positions),"Literal Q3 factor and exact inherited Q1 children");
    factorByThree.set(key(t.key),f);
  }
  ensure(factorCursor===joint.q3_factors.length&&factorByThree.size===threeOrigins.size,"Complete Q3 factor domain");
  const expectedFive=new Map();
  for(const ctx of contexts)for(const f of ctx.fives)expectedFive.set(key(f.key),{f,ctx});
  ensure(joint.q5_origins.length===expectedFive.size&&joint.q5_endpoint_support.length===expectedFive.size,"Complete selected original Q5 origin domain");
  const fiveOriginByKey=new Map(),fiveSupportByKey=new Map();
  joint.q5_origins.forEach((o,i)=>{
    ensure(o&&Array.isArray(o.key)&&o.key.length===2&&o.key.every(nat),"Q5 original origin key");
    const k=key(o.key),expected=expectedFive.get(k);
    ensure(expected&&!fiveOriginByKey.has(k),"Q5 origin belongs to exact retained word context");
    const {f,ctx}=expected;
    ensure(same(o.row,f.row)&&o.q3_query===ctx.q3_query&&same(o.q7_input,fiveSaved.get(ctx.q5_query).Q7)&&
      same(o.q5_link,{current_position:ctx.current_link_position,position_in_f7cf:ctx.link_position_in_f7cf,inherited_original_link_position:ctx.inherited_original_link_position}),"Original Q5 triple and all separate link coordinates");
    if(i){const previous=joint.q5_origins[i-1].key;ensure(previous[0]<o.key[0]||(previous[0]===o.key[0]&&previous[1]<o.key[1]),"Q5 original census occurrence order");}
    const support=joint.q5_endpoint_support[i];
    ensure(support&&same(support.key,o.key)&&support.q3_query===ctx.q3_query&&typeof support.allow==="boolean","Ordered Q5 origin support");
    fiveOriginByKey.set(k,o);fiveSupportByKey.set(k,support);
  });
  ensure(joint.new35_pair_decisions.length===expected35Pairs&&joint.contextual_q3_support.length===expectedContexts&&
    joint.q5_link_support.length===contexts.length&&joint.q5_query_support.length===graph.q5_outputs.length,"Complete saved joint arrays");
  let pairCursor=0,contextCursor=0,linkCursor=0,queryCursor=0;
  let allowed35=0,rejected35=0,jointSupported35=0,factoredPathCount=0,supportedFiveOrigins=0,supportedFiveLinks=0,supportedFiveQueries=0;
  const supportedThree=new Set(),incomingThreeContexts=new Map(),linkSupport=new Map(),querySupport=new Map();
  const rejectedFiveOrigins=[];
  for(const q of graph.q5_outputs) {
    let queryAllowed=false;
    for(const ctx of contextByQuery.get(q.index)) {
      const byThree=new Map(ctx.threes.map(t=>[key(t.key),{allowed:[],supported:[]}]));
      const supportedFivePositions=[];
      for(const f of ctx.fives) {
        const allowedThree=[],jointThree=[];
        for(const t of ctx.threes) {
          const d=joint.new35_pair_decisions[pairCursor++];
          ensure(Array.isArray(d)&&d.length===5&&same(d.slice(0,4),[f.key[0],f.key[1],t.key[0],t.key[1]])&&typeof d[4]==="boolean","Complete ordered saved35 pair");
          if(d[4]) {
            allowed35++;allowedThree.push(t.key[1]);byThree.get(key(t.key)).allowed.push(f.key[1]);
            const children=inheritedChildren.get(key(t.key)).positions;
            if(children.length) {
              jointSupported35++;jointThree.push(t.key[1]);byThree.get(key(t.key)).supported.push(f.key[1]);
              factoredPathCount+=children.length;ensure(nat(factoredPathCount),"Factored path count overflow");
            }
          } else rejected35++;
        }
        const allowed=jointThree.length>0,saved=fiveSupportByKey.get(key(f.key));
        ensure(saved.allow===allowed&&same(saved.allowed_q3_original_positions,allowedThree)&&
          same(saved.joint_supported_q3_original_positions,jointThree),"Saved Q5 support equals SAME-Q3 Boolean factor existential");
        if(allowed){supportedFiveOrigins++;supportedFivePositions.push(f.key[1]);queryAllowed=true;}
        else rejectedFiveOrigins.push({key:f.key,row:f.row,q3_query:ctx.q3_query,q5_link_position_in_f7cf:ctx.link_position_in_f7cf,
          reason:"NO_JOINT_Q3_Q1_CONTINUATION_FOR_THIS_ORIGINAL_Q5_OCCURRENCE"});
      }
      const allowed=supportedFivePositions.length>0,saved=joint.q5_link_support[linkCursor++];
      ensure(saved&&same(saved.key,[q.index,ctx.link_position_in_f7cf])&&saved.current_position===ctx.current_link_position&&
        saved.inherited_original_link_position===ctx.inherited_original_link_position&&same(saved.Q5,ctx.Q5)&&saved.q3_query===ctx.q3_query&&
        saved.allow===allowed&&same(saved.supported_q5_census_endpoint_positions,supportedFivePositions),"Exact saved Q5 word-context support");
      linkSupport.set(key(saved.key),saved);if(allowed)supportedFiveLinks++;
      for(const t of ctx.threes) {
        const item=byThree.get(key(t.key)),children=inheritedChildren.get(key(t.key)),cs=joint.contextual_q3_support[contextCursor++];
        const ck=[q.index,ctx.link_position_in_f7cf,t.key[0],t.key[1]],contextAllowed=item.supported.length>0;
        ensure(cs&&same(cs.key,ck)&&cs.q1_query===children.q1_query&&cs.allow===contextAllowed&&
          same(cs.allowed_q5_census_endpoint_positions,item.allowed)&&same(cs.joint_supported_q5_census_endpoint_positions,item.supported)&&
          same(cs.compatible_q1_original_positions,children.positions),"Exact contextual Q3 support and inherited Q1 children");
        const tk=key(t.key);
        if(!incomingThreeContexts.has(tk))incomingThreeContexts.set(tk,[]);
        incomingThreeContexts.get(tk).push({key:ck,allow:contextAllowed});
        if(contextAllowed)supportedThree.add(tk);
      }
    }
    ensure(same(joint.q5_query_support[queryCursor++],[q.index,queryAllowed]),"Complete original Q5 query support slots");
    querySupport.set(q.index,queryAllowed);if(queryAllowed)supportedFiveQueries++;
  }
  ensure(pairCursor===joint.new35_pair_decisions.length&&contextCursor===joint.contextual_q3_support.length&&
    linkCursor===joint.q5_link_support.length&&queryCursor===joint.q5_query_support.length,"All saved35 factor/support records consumed exactly");
  ensure(incomingThreeContexts.size===threeOrigins.size,"Every Q3 origin has its exact incoming contexts");
  const factorCounts={original_q5_queries:annotations.queries.length,original_q5_endpoint_occurrences:originalFiveEndpoints,
    selected_q5_origins:expectedFive.size,q5_links:contexts.length,q3_origins:threeOrigins.size,q1_origins:oneOrigins.size,
    inherited13_pairs:expected13Pairs,new35_pairs:expected35Pairs,allowed35_pairs:allowed35,rejected35_pairs:rejected35,
    joint_supported35_pairs:jointSupported35,factorized_joint_path_count:factoredPathCount,supported_q5_origins:supportedFiveOrigins,
    supported_q5_links:supportedFiveLinks,supported_q5_queries:supportedFiveQueries,contextual_q3_records:expectedContexts};
  ensure(joint.counts&&typeof joint.counts==="object","Saved joint counts");
  for(const[name,value]of Object.entries(factorCounts))ensure(nat(value)&&joint.counts[name]===value,"Exact saved factor count "+name);
  function indexedPrimary(rows,label) {
    ensure(Array.isArray(rows),label+" table");const out=new Map();
    rows.forEach((q,i)=>{ensure(q&&q.index===i&&q.origin_filter&&!Object.prototype.hasOwnProperty.call(q,"joint_factor_projection"),label+" fixed primary slot");
      out.set(q.index,q);});return out;
  }
  const B=indexedPrimary(graph.queries,"B"),Q9=indexedPrimary(graph.q9_outputs,"Q9");
  const Q7=indexedPrimary(graph.q7_outputs,"Q7"),Q5=indexedPrimary(graph.q5_outputs,"Q5");
  ensure(Array.isArray(graph.extended),"Complete root records");
  const removed={q5_endpoint_origins:rejectedFiveOrigins,q5_word_contexts:[],q5_empty_queries:[],
    q3_endpoints:[],q3_word_links:[],q3_queries:[],q1_orphan_queries:[],upper_empty_child_edges:[]};
  const output3=new Map(),live3=new Set(),retainedQ1=new Set();
  for(const q of graph.q3_queries) {
    ensure(Array.isArray(q.retained_word_indices)&&q.retained_word_indices.length===q.kept_words.length&&q.retained_word_indices.every(nat),"Separate historical Q3 word coordinates");
    const ep=[],supportedWords=new Set();
    q.kept_endpoints.forEach((row,i)=>{
      const origin=[q.index,q.origin_filter.retained_endpoint_positions[i]],tk=key(origin),contextsForOrigin=incomingThreeContexts.get(tk);
      ensure(contextsForOrigin&&contextsForOrigin.length>0,"Q3 incoming context coverage");
      if(supportedThree.has(tk)){ep.push(i);supportedWords.add(key(row[0]));}
      else {
        ensure(contextsForOrigin.every(x=>x.allow===false),"Q3 origin removed only after every incoming context loses support");
        removed.q3_endpoints.push({key:origin,row,current_position:i,historical_census_endpoint_index:q.retained_endpoint_indices[i],
          q1_query:threeOrigins.get(tk).q1_query,incoming_context_keys:contextsForOrigin.map(x=>x.key),
          reason:"NO_SUPPORTED_INCOMING_Q5_CONTEXT_WITH_SAME_Q1_CONTINUATION"});
      }
    });
    const wp=[],lp=[];
    q.kept_words.forEach((w,i)=>{if(supportedWords.has(key(w)))wp.push(i);});
    q.Q1_links.forEach((l,i)=>{
      if(supportedWords.has(key(l.Q3))){lp.push(i);retainedQ1.add(l.q1_query);}
      else removed.q3_word_links.push({q3_query:q.index,current_link_position:i,original_link_position:q.origin_filter.retained_Q1_link_positions[i],
        current_word_position:i,original_word_position:q.origin_filter.retained_word_positions[i],historical_census_word_index:q.retained_word_indices[i],
        Q3:l.Q3,q1_query:l.q1_query,reason:"NO_GLOBALLY_SUPPORTED_Q3_ORIGIN_FOR_THIS_WORD"});
    });
    ensure(same(wp,lp),"Projected Q3 word/link positions agree");
    if(ep.length)live3.add(q.index);
    else removed.q3_queries.push({query:q.index,reason:"NO_Q3_ORIGIN_SUPPORTED_BY_ANY_INCOMING_Q5_CONTEXT"});
    const next={...q,kept_endpoints:ep.map(i=>q.kept_endpoints[i]),kept_words:wp.map(i=>q.kept_words[i]),Q1_links:lp.map(i=>q.Q1_links[i]),
      retained_endpoint_indices:ep.map(i=>q.retained_endpoint_indices[i]),retained_word_indices:wp.map(i=>q.retained_word_indices[i]),
      origin_filter:{...q.origin_filter,retained_endpoint_positions:ep.map(i=>q.origin_filter.retained_endpoint_positions[i]),
        retained_word_positions:wp.map(i=>q.origin_filter.retained_word_positions[i]),retained_Q1_link_positions:lp.map(i=>q.origin_filter.retained_Q1_link_positions[i])},
      joint_factor_projection:{retained_endpoint_positions:ep,retained_word_positions:wp,retained_Q1_link_positions:lp}};
    ensure(same(next.kept_words,next.Q1_links.map(l=>l.Q3)),"Exact projected Q3 word/link sequence");
    output3.set(q.index,next);
  }
  const output1=new Map();
  graph.q1_queries.forEach((q,i)=>{
    if(retainedQ1.has(q.index))output1.set(q.index,q);
    else removed.q1_orphan_queries.push({query:q.index,input_query_position:i,target_word:q.Q3,
      original_endpoint_positions:q.origin_filter.retained_endpoint_positions,original_word_positions:q.origin_filter.retained_word_positions,
      endpoint_count:q.kept_endpoints.length,word_count:q.kept_words.length,reason:"ORPHAN_NO_RETAINED_Q3_LINK",global_impossibility_claimed:false});
  });
  function projectedMap(old,field,arrayField,selected) {
    positions(old.origin_filter[field],old[arrayField].length,field);
    return {...old.origin_filter,[field]:selected.map(i=>old.origin_filter[field][i])};
  }
  const output5=new Map(),live5=new Set();
  for(const q of graph.q5_outputs) {
    const pos=[],links=[],supportedCensusPositions=[];
    q.Q5_links.forEach((l,i)=>{
      const child=output3.get(l.q3_query),saved=linkSupport.get(key([q.index,q.origin_filter.retained_Q5_link_positions[i]]));
      ensure(child&&saved&&saved.q3_query===l.q3_query&&same(saved.Q5,l.Q5),"Exact Q5 context and projected Q3 child");
      if(saved.allow) {
        ensure(live3.has(l.q3_query),"Supported incoming Q5 context has a globally retained Q3 child");
        for(const p of saved.supported_q5_census_endpoint_positions)supportedCensusPositions.push(p);
        pos.push(i);links.push({...l,Q3_count:child.kept_words.length,Q3_endpoint_count:child.kept_endpoints.length});
      } else removed.q5_word_contexts.push({q5_query:q.index,current_link_position:i,
        link_position_in_f7cf:q.origin_filter.retained_Q5_link_positions[i],inherited_original_link_position:l.original_link_position,
        Q5:l.Q5,q3_query:l.q3_query,child_q3_query_retained_elsewhere:live3.has(l.q3_query),
        reason:"NO_JOINT_CONTINUATION_IN_THIS_INCOMING_Q5_CONTEXT"});
    });
    const supportedSet=new Set(supportedCensusPositions),orderedCensus=[];
    fiveSaved.get(q.index).kept_endpoints.forEach((unused,p)=>{if(supportedSet.has(p))orderedCensus.push(p);});
    ensure(orderedCensus.length===supportedCensusPositions.length,"Q5 supported original occurrences remain distinct");
    const alive=links.length>0;
    ensure(querySupport.get(q.index)===alive,"Q5 projected query matches saved contextual support");
    if(alive)live5.add(q.index);else if(q.Q5_links.length)removed.q5_empty_queries.push({query:q.index,reason:"ALL_OWN_Q5_CONTEXTS_UNSUPPORTED"});
    output5.set(q.index,{...q,Q5:links.map(l=>l.Q5),Q5_links:links,
      origin_filter:projectedMap(q,"retained_Q5_link_positions","Q5_links",pos),
      joint_factor_projection:{retained_Q5_link_positions:pos,supported_original_census_endpoint_positions:orderedCensus}});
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
    output7.set(q.index,{...q,V:links.map(l=>l.V),V_links:links,origin_filter:projectedMap(q,"retained_V_link_positions","V_links",pos),joint_factor_projection:{retained_V_link_positions:pos}});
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
    output9.set(q.index,{...q,Z:links,origin_filter:projectedMap(q,"retained_Z_positions","Z",pos),joint_factor_projection:{retained_Z_positions:pos}});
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
      if(ds.length){cp.push(ci);cs.push({...c,D:ds,origin_filter:projectedMap(c,"retained_D_positions","D",dp),joint_factor_projection:{retained_D_positions:dp}});}
    });
    if(cs.length)liveB.add(q.index);
    outputB.set(q.index,{...q,C:cs,origin_filter:projectedMap(q,"retained_C_positions","C",cp),joint_factor_projection:{retained_C_positions:cp}});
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
      if(bs.length){ep.push(ei);choices.push({...e,B:bs,origin_filter:projectedMap(e,"retained_B_positions","B",bp),joint_factor_projection:{retained_B_positions:bp}});}
    });
    if(choices.length)extended.push({...s,choices,origin_filter:projectedMap(s,"retained_choice_positions","choices",ep),
      joint_factor_projection:{input_extended_position:si,retained_choice_positions:ep}});
  });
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
  for(const q of tables.q1_queries)ensure(q===Q1.get(q.index),"Retained Q1 query contents remain literal");
  for(const q of tables.q3_queries) {
    const old=Q3.get(q.index),p=q.joint_factor_projection;
    q.kept_endpoints.forEach((row,i)=>ensure(row===old.kept_endpoints[p.retained_endpoint_positions[i]]&&
      q.origin_filter.retained_endpoint_positions[i]===old.origin_filter.retained_endpoint_positions[p.retained_endpoint_positions[i]]&&
      q.retained_endpoint_indices[i]===old.retained_endpoint_indices[p.retained_endpoint_positions[i]]&&
      supportedThree.has(key([q.index,q.origin_filter.retained_endpoint_positions[i]])),"Literal supported Q3 origin and both position domains"));
    q.kept_words.forEach((w,i)=>ensure(w===old.kept_words[p.retained_word_positions[i]]&&
      q.origin_filter.retained_word_positions[i]===old.origin_filter.retained_word_positions[p.retained_word_positions[i]]&&
      q.retained_word_indices[i]===old.retained_word_indices[p.retained_word_positions[i]],"Literal Q3 word and historical coordinate"));
    q.Q1_links.forEach((l,i)=>ensure(l===old.Q1_links[p.retained_Q1_link_positions[i]]&&
      q.origin_filter.retained_Q1_link_positions[i]===old.origin_filter.retained_Q1_link_positions[p.retained_Q1_link_positions[i]],"Literal retained Q1 link"));
  }
  for(const q of tables.q5_outputs)for(const p of q.joint_factor_projection.supported_original_census_endpoint_positions) {
    const support=fiveSupportByKey.get(key([q.index,p])),original=fiveSaved.get(q.index).kept_endpoints[p];
    ensure(support&&support.allow===true&&original&&q.Q5_links.some(l=>l.q3_query===support.q3_query&&same(l.Q5,original[0])),"Supported original Q5 occurrence belongs to its exact retained context");
  }
  for(const q of tables.queries)for(const c of q.C)for(const d of c.D)
    ensure(d.Z===output9.get(d.q9_query).Z&&d.Z_count===d.Z.length,"Canonical and cached Z arrays synchronized");
  const sets={E:new Set(),C:new Set(),D:new Set(),V:new Set(),Q5:new Set(),Q3:new Set(),Q1:new Set(),EP1:new Set()};
  ensure(graph.after.S_by_fourth&&graph.after.retained_association_edges,"Original count schema");
  const fourth=Object.fromEntries(Object.keys(graph.after.S_by_fourth).map(k=>[k,0]));
  const edges={S_E:0,S_E_B:0,B_C:0,C_D:0,D_Z_in_B_context:0,Z_V:0,Q7_Q5:0};
  for(const s of extended) {
    ensure(Object.prototype.hasOwnProperty.call(fourth,s.S[3]),"No new root class");
    fourth[s.S[3]]++;
    for(const e of s.choices){sets.E.add(key(e.E));edges.S_E++;edges.S_E_B+=e.B.length;}
  }
  for(const q of tables.queries)for(const c of q.C) {
    sets.C.add(key(c.C));edges.B_C++;edges.C_D+=c.D.length;
    for(const d of c.D){sets.D.add(key(d.D));edges.D_Z_in_B_context+=d.Z.length;}
  }
  for(const q of tables.q7_outputs){edges.Z_V+=q.V_links.length;for(const l of q.V_links)sets.V.add(key(l.V));}
  for(const q of tables.q5_outputs){edges.Q7_Q5+=q.Q5_links.length;for(const l of q.Q5_links)sets.Q5.add(key(l.Q5));}
  for(const q of tables.q3_queries)for(const w of q.kept_words)sets.Q3.add(key(w));
  for(const q of tables.q1_queries){for(const w of q.kept_words)sets.Q1.add(key(w));for(const row of q.kept_endpoints)sets.EP1.add(key(row));}
  function frontier(name,set) {
    ensure(Array.isArray(graph[name]),"Complete original frontier "+name);
    const rows=graph[name].filter(x=>set.has(key(x)));
    ensure(rows.length===set.size,"Exact ordered retained frontier "+name);
    return rows;
  }
  const frontiers={unique_V:frontier("unique_V",sets.V),unique_Q5:frontier("unique_Q5",sets.Q5),unique_Q3:frontier("unique_Q3",sets.Q3),
    unique_Q1:frontier("unique_Q1",sets.Q1),unique_Q1_endpoint_rows:frontier("unique_Q1_endpoint_rows",sets.EP1)};
  const after={S:extended.length,S_by_fourth:fourth,E:sets.E.size,B:liveB.size,C:sets.C.size,D:sets.D.size,Z:live7.size,V:sets.V.size,
    Q5:sets.Q5.size,Q3:sets.Q3.size,Q1:sets.Q1.size,Q5_queries:live5.size,Q3_queries:live3.size,Q1_queries:retainedQ1.size,Q1_nonempty_queries:retainedQ1.size,
    Q3_word_occurrences:tables.q3_queries.reduce((n,q)=>n+q.kept_words.length,0),Q3_endpoint_occurrences:tables.q3_queries.reduce((n,q)=>n+q.kept_endpoints.length,0),
    Q1_word_occurrences:tables.q1_queries.reduce((n,q)=>n+q.kept_words.length,0),Q1_endpoint_occurrences:tables.q1_queries.reduce((n,q)=>n+q.kept_endpoints.length,0),
    unique_Q1_endpoint_rows:sets.EP1.size,retained_association_edges:edges};
  const delta={};
  for(const[name,before]of Object.entries(graph.after))if(typeof before==="number") {
    ensure(nat(before)&&nat(after[name])&&after[name]<=before,"Monotone retained count "+name);
    delta[name]={before,after:after[name],removed:before-after[name]};
  }
  for(const[name,count]of Object.entries(edges))ensure(nat(graph.after.retained_association_edges[name])&&count<=graph.after.retained_association_edges[name],"Monotone retained edge count "+name);
  for(const[name,count]of Object.entries(fourth))ensure(nat(graph.after.S_by_fourth[name])&&count<=graph.after.S_by_fourth[name],"Monotone root class "+name);
  ensure(after.Q3_endpoint_occurrences===supportedThree.size&&delta.Q3_endpoint_occurrences.removed===removed.q3_endpoints.length,"Every global Q3 origin projection accounted for");
  ensure(delta.Q3_queries.removed===removed.q3_queries.length&&delta.Q5_queries.removed===removed.q5_empty_queries.length,"Every newly empty Q3/Q5 query accounted for");
  ensure(delta.Q1_queries.removed===removed.q1_orphan_queries.length&&
    delta.Q1_endpoint_occurrences.removed===removed.q1_orphan_queries.reduce((n,q)=>n+q.endpoint_count,0)&&
    delta.Q1_word_occurrences.removed===removed.q1_orphan_queries.reduce((n,q)=>n+q.word_count,0),"Q1 removal occurs only through whole true-orphan queries");
  ensure(live5.size===supportedFiveQueries,"Projected Q5 query support equals saved factors");
  for(const name of ["queries","q9_outputs","q7_outputs","q5_outputs"])
    ensure(tables[name].length===graph[name].length&&tables[name].every((q,i)=>q.index===graph[name][i].index),"Original primary slots "+name);
  const positionMaps={q3_queries:[],q1_queries:[],extended:[]};
  graph.q3_queries.forEach((q,i)=>{if(live3.has(q.index))positionMaps.q3_queries.push({query:q.index,input_query_position:i,output_query_position:positionMaps.q3_queries.length});});
  graph.q1_queries.forEach((q,i)=>{if(retainedQ1.has(q.index))positionMaps.q1_queries.push({query:q.index,input_query_position:i,output_query_position:positionMaps.q1_queries.length,endpoint_positions_unchanged:true});});
  extended.forEach((s,i)=>positionMaps.extended.push({input_position:s.joint_factor_projection.input_extended_position,output_position:i,original_position:s.origin_filter.source_extended_position}));
  const dataFields=new Set([...Object.keys(tables),...Object.keys(frontiers)]),predecessorMetadata={};
  for(const[name,value]of Object.entries(graph))if(!dataFields.has(name))predecessorMetadata[name]=value;
  return {
    schema:"p196-q5-q3-q1-joint-factor-graph-projection/v1",
    status:"COMPUTATIONAL_NECESSARY_GRAPH_WITH_REQUIRED_JOINT_FACTORS",
    source_graph:GRAPH,origin_coordinate_graph:ORIGINAL,input_identities:inputIds,frozen_invocation:binding,
    factor_constraint_companions:{
      existing_one_three:{identity:MATRIX13,complete_unmodified:true,required:true,pair_key_columns:matrix.pair_key_columns},
      new_three_five_one:{identity:JOINT,producer:PRODUCER,complete_unmodified:true,required:true,
        new35_pair_key_columns:joint.new35_pair_key_columns,joint_path_key_columns:joint.joint_path_key_columns},
      original_q5_annotations:{identity:ANNOTATIONS,complete_unmodified:true,required_for_original_endpoint_coordinates:true},
      embedding:"Complete immutable blobs remain separate required companions. No projected factor matrix replaces either full original.",
      application:"Every retained Q5/Q3/Q1 path must satisfy both saved pair decisions at the identical Q3 origin. Marginal graph membership alone does not authorize a path.",
      contextual_rejection_is_not_global:true,cross_level_endpoint_equality_added:false
    },
    predecessor_metadata:predecessorMetadata,before:graph.after,after,delta,...tables,...frontiers,
    factor_coverage:factorCounts,globally_supported_q3_origins:supportedThree.size,removed,position_maps:positionMaps,
    index_layout:{
      primary_query_arrays:"Original B/Q9/Q7/Q5 slots and IDs remain fixed, including empty slots.",
      sparse_query_arrays:"Q3/Q1 original IDs are never renumbered. position_maps records immediate input/output array positions.",
      original_origin_positions:"All origin_filter coordinates remain composed back to f7cf.",
      immediate_positions:"joint_factor_projection position arrays address immediate a50 records.",
      q5_annotation_positions:"supported_original_census_endpoint_positions addresses d022 queries[index].kept_endpoints, not graph word/link positions.",
      historical_Q3_positions:"retained_endpoint_indices and retained_word_indices select the unchanged older census coordinates.",
      Q1:"All fields, endpoint triples, order, multiplicity and image ports inside retained queries remain literal.",
      upper_fields:"Historical raw counts, roots, epochs and unrelated fields remain literal. after carries current retained counts.",
      companions:"Both complete saved factors retain all original-coordinate decisions, including rejected and projected-away origins."
    },
    checks:{exact_all_input_bytes:true,concrete_root_joint_result_binding:true,complete_old13_factor_coverage:true,complete_new35_factor_coverage:true,
      saved_support_arrays_match_saved_booleans:true,no_scalar_predicate_recomputation:true,
      q3_origin_requires_any_supported_incoming_context:true,q5_link_requires_its_own_context_support:true,
      exact_same_q3_join:true,original_Q5_census_order_and_positions:true,literal_retained_Q1_queries:true,true_orphan_Q1_removal_only:true,
      original_and_historical_positions_preserved:true,empty_Q5_queries_propagated_upward:true,
      primary_slots_preserved:true,root_reachability_exact:true,canonical_cached_Z_synchronized:true,
      ordered_frontiers_and_monotone_counts:true,both_full_factor_companions_required:true,triple_Cartesian_product_materialized:false},
    actions:{new_projection_invocations:1,saved13_boolean_pair_reads:oldDecisions.size,saved35_boolean_pair_reads:pairCursor,
      old_transform_invocations:0,old_projection_invocations:0,factor_adapter_invocations:0,scalar_predicate_evaluations:0,
      inverse_queries:0,terminal_checker_evaluations:0,census_queries:0,lean_invocations:0,native_actions:0,
      original_endpoint_calls:0,intake_invocations:0,ref_mutations:0},
    qualification:"This is a necessary graph projection of already saved Boolean factors. No new inverse, terminal checker, scalar predicate, full-path Cartesian expansion, accepted proof or old propagation is executed. Complete factor companions remain compulsory. Surviving marginal rows do not establish joint realizability, a physical orbit, or a Lean finite-coverage certificate."
  };
}
