function buildFiveSevenOriginFactors(input, hash) {
  "use strict";
  const BASE={git_blob:"a50bba1cafdbda80422e7e3fa462730ea1e62128",bytes:4976322,sha256:"351e68ef8b14fc08389eb169ab68e4ec5b344774859f515a2871a3af8ee94a0d"};
  const ORIGINAL={git_blob:"f7cfb5c0ebb068c1f184187fe02ab12659c104a9",bytes:6247286,sha256:"ebbdc48d3eb6cdfe4fc6354a5d787eba1f5bae66d95f3f6ec851fbf497031ae7"};
  const FIVE={git_blob:"d022e10deb1ed6e7ab00fa29111429f82e5dde5f",bytes:485205,sha256:"e410744ebaf6df4773864611557e3bb60c9549d06c9254f62ba90aa43678bf5f"};
  const SEVEN={git_blob:"0b17cdae322f1d052c36d0787b0a6a629e5898ce",bytes:1125547,sha256:"de48018a0bf20584048260f5b60b31ea7c4951a0e56ccd210dd3628795578286"};
  const LINKS={git_blob:"28ce5e36faf59d39ba205cd42830a058c319c3af",bytes:186019,sha256:"5e2681eb4457fec85370714e463e4ea11e45bcf638015fe1b11b0904136504d6"};
  const LOWER={git_blob:"36f7ab67fd7dee6e73a29d9d7453d5265df0fb71",bytes:5564659,sha256:"0d56a81f6c486b2ae0d26f306b7fe0c0a69c2bad5206f2b7de4eff1cc71bdc88"};
  const MATRIX13={git_blob:"e07d64a18466629e001bacd9f2c553e9c4aa1724",bytes:7615372,sha256:"17a393e4002048fef89d2f123c9584fe0282e06876b84bd9c7f5aef9b66f9168"};
  const PROJECTOR={git_blob:"d56901550d0c994c3b85b930c739837d134eab31",bytes:46351,sha256:"266dcdc8f3e9ea973a55ecd41d84925cbba8e73fdf7320f211ea61108c396ed2"};
  const PROJECTOR_BINDING={git_blob:"fd58baff4cfcd319adc4c9b260d3b21f57e91640",bytes:5420,sha256:"c40c0231aeab8feebeb92ffb7862cda151292e4be26c43fddea9384fcdb8cada"};
  const PREDICATE={git_blob:"52856de58dd165859fc001125fac7f6d7b501a18",bytes:19771,sha256:"2e20639f7c21d8b12f4940cb77469068c4363615f79277fcb57f3c1e2561334d"};
  const CUT=10;
  const ensure=(ok,message)=>{if(!ok)throw Error(message);};
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  const bit=x=>x===0||x===1;
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const key=x=>JSON.stringify(x);
  const sameId=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const validId=x=>!!x&&/^[0-9a-f]{40}$/.test(x.git_blob)&&/^[0-9a-f]{64}$/.test(x.sha256)&&nat(x.bytes)&&x.bytes>0;
  ensure(input&&hash&&typeof hash.id==="function","Exact input texts and pinned hash.id required");
  const ids={};
  for(const [field,id]of [
    ["q5_annotations_text",FIVE],["q7_annotations_text",SEVEN],["link_custody_text",LINKS],
    ["lower_factors_text",LOWER],["projector_binding_text",PROJECTOR_BINDING],["predicate_source_text",PREDICATE]
  ]) {
    ensure(typeof input[field]==="string","Missing exact input "+field);
    ids[field]=hash.id(input[field]);ensure(sameId(ids[field],id),"Exact input identity "+field);
  }
  ensure(typeof input.binding_text==="string"&&typeof input.graph_text==="string","Concrete graph and frozen invocation binding required");
  ids.binding_text=hash.id(input.binding_text);
  const binding=JSON.parse(input.binding_text);
  ensure(binding.schema==="p196-q5-q7-origin-factor-invocation/v1"&&binding.status==="FROZEN_ROOT_INVOCATION"&&binding.common_cut===CUT,"Frozen invocation scope");
  for(const [field,id]of [
    ["projector_source",PROJECTOR],["projector_binding",PROJECTOR_BINDING],["q5_annotations",FIVE],
    ["q7_annotations",SEVEN],["link_custody",LINKS],["lower_joint_factors",LOWER],["existing_one_three_matrix",MATRIX13],["predicate_source",PREDICATE]
  ])ensure(sameId(binding[field],id),"Frozen invocation identity "+field);
  ensure(validId(binding.projected_graph),"Concrete saved projector-result identity; no placeholder");
  ids.graph_text=hash.id(input.graph_text);
  ensure(sameId(ids.graph_text,binding.projected_graph),"Exact projected graph bytes");
  const graph=JSON.parse(input.graph_text),five=JSON.parse(input.q5_annotations_text),seven=JSON.parse(input.q7_annotations_text);
  const custody=JSON.parse(input.link_custody_text),lower=JSON.parse(input.lower_factors_text),projectorBinding=JSON.parse(input.projector_binding_text);
  ensure(graph.schema==="p196-q5-q3-q1-joint-factor-graph-projection/v1"&&graph.status==="COMPUTATIONAL_NECESSARY_GRAPH_WITH_REQUIRED_JOINT_FACTORS","Projected graph scope");
  ensure(sameId(graph.source_graph,BASE)&&sameId(graph.origin_coordinate_graph,ORIGINAL)&&same(graph.frozen_invocation,projectorBinding),"Exact graph predecessor and frozen producer binding");
  ensure(sameId(graph.input_identities.binding_text,PROJECTOR_BINDING)&&sameId(graph.input_identities.joint_factors_text,LOWER),"Projected graph lower-factor custody");
  const companions=graph.factor_constraint_companions;
  ensure(companions&&sameId(companions.existing_one_three.identity,MATRIX13)&&companions.existing_one_three.required===true&&
    sameId(companions.new_three_five_one.identity,LOWER)&&companions.new_three_five_one.required===true&&
    sameId(companions.original_q5_annotations.identity,FIVE),"Both complete lower factor companions remain required");
  ensure(five.schema==="p196-recovered-original-q5-endpoint-annotations/v1"&&five.origin_key.namespace==="original-q5-census-kept-endpoint/v1","Original Q5 occurrence namespace");
  ensure(five.exact_semantics.cut===CUT&&five.exact_semantics.source_state===1&&same(five.exact_semantics.full_cut_ports,[1,0]),"Q5 inlet1/image0 semantics");
  ensure(seven.schema==="p196-original-q7-annotated-endpoint-occurrences/v1"&&seven.origin_key.namespace==="original-root15-q7-kept-endpoint/v1","Original Root15 V occurrence namespace");
  ensure(seven.exact_semantics.cut===CUT&&seven.exact_semantics.outer_inlet===1&&same(seven.exact_semantics.inverse_roots,
    ["prefixPreimagesWithPorts Z [] 0 1 1 0 7","prefixPreimagesWithPorts Z [] 0 1 1 1 8"]),"Q7 outer1 branches preserved");
  ensure(custody.schema==="p196-q7-endpoint-occurrence-graph-link-custody/v1"&&sameId(custody.annotations,SEVEN)&&
    sameId(custody.original_graph,ORIGINAL)&&sameId(custody.current_graph,BASE)&&sameId(custody.q5_annotations,FIVE),"Exact recovered graph-link custody");
  ensure(same(custody.current_link_columns,["a50_link_position","f7cf_link_position","inherited_original_link_position","saved_kept_word_position","q5_query","saved_kept_endpoint_positions"]),"Explicit link coordinate columns");
  ensure(lower.schema==="p196-q5-q3-q1-joint-origin-factors/v1"&&lower.common_cut===CUT&&
    sameId(lower.input_graph,BASE)&&sameId(lower.original_q5_annotations,FIVE)&&sameId(lower.existing_one_three_matrix,MATRIX13),"Exact lower saved factors");
  ensure(same(lower.new35_pair_key_columns,["q5_original_query","q5_original_kept_endpoint_position","q3_original_query","q3_endpoint_position_in_f7cf","allow"]),"Lower original-coordinate namespace");
  function word(w,label) {
    ensure(Array.isArray(w)&&w.length===CUT&&w.every(x=>nat(x)&&x<=18),label+" bounded ten-cell word");
  }
  function row(r,label) {
    ensure(Array.isArray(r)&&r.length===3&&bit(r[1])&&bit(r[2]),label+" original source/image bits");word(r[0],label);
  }
  function positions(xs,label) {
    ensure(Array.isArray(xs)&&xs.every(nat),label+" position list");
    for(let i=1;i<xs.length;i++)ensure(xs[i-1]<xs[i],label+" original order and multiplicity positions");
  }
  function orderedQueries(xs,n,label) {
    ensure(Array.isArray(xs)&&xs.length===n,label+" complete slots");
    xs.forEach((q,i)=>ensure(q&&q.index===i,label+" original query identity"));
  }
  orderedQueries(five.queries,1038,"Q5 census");orderedQueries(seven.queries,2580,"Q7 census");
  orderedQueries(graph.q5_outputs,1038,"Projected Q5");orderedQueries(graph.q7_outputs,2580,"Projected Q7");
  const fiveByQuery=new Map(),sevenByQuery=new Map();
  let originalFiveCount=0,originalSevenCount=0;
  for(const q of five.queries) {
    word(q.Q7,"Original Q5 input");ensure(Array.isArray(q.kept_endpoints)&&Array.isArray(q.kept_words),"Original Q5 arrays");
    const words=new Map();q.kept_endpoints.forEach((r,p)=>{row(r,"Original Q5 "+q.index+"/"+p);words.set(key(r[0]),r[0]);});
    ensure(same([...words.values()],q.kept_words),"Original Q5 literal word projection");
    fiveByQuery.set(q.index,q);originalFiveCount+=q.kept_endpoints.length;
  }
  for(const q of seven.queries) {
    word(q.Z,"Original V target");ensure(Array.isArray(q.kept_endpoints)&&Array.isArray(q.kept_words),"Original V arrays");
    const byWord=new Map(),words=new Map();
    q.kept_endpoints.forEach((r,p)=>{row(r,"Original V "+q.index+"/"+p);const k=key(r[0]);if(!byWord.has(k))byWord.set(k,[]);byWord.get(k).push(p);words.set(k,r[0]);});
    ensure(same([...words.values()],q.kept_words),"Original V literal word projection");
    sevenByQuery.set(q.index,{record:q,byWord});originalSevenCount+=q.kept_endpoints.length;
  }
  ensure(originalFiveCount===7172&&originalSevenCount===11738,"Complete saved occurrence inventories; no fabricated bits");
  const custodyContexts=new Map();
  ensure(Array.isArray(custody.current),"Complete a50 link custody");
  for(const g of custody.current) {
    ensure(nat(g.q7_query)&&g.q7_query<2580&&Array.isArray(g.links),"Custody query");
    const saved=sevenByQuery.get(g.q7_query);
    for(const r of g.links) {
      ensure(Array.isArray(r)&&r.length===6&&r.slice(0,5).every(nat),"Custody link record");
      const [a50,f7cf,inherited,wpos,q5,eps]=r,ck=key([g.q7_query,f7cf]);
      ensure(!custodyContexts.has(ck)&&wpos<saved.record.kept_words.length&&q5<1038,"Unique custody context");
      positions(eps,"Custody endpoint occurrences");
      const w=saved.record.kept_words[wpos];
      ensure(same(eps,saved.byWord.get(key(w)))&&same(fiveByQuery.get(q5).Q7,[8,...w.slice(0,9)]),"All SAME-query V occurrences and exact Q5 input");
      custodyContexts.set(ck,{q7_query:g.q7_query,a50,f7cf,inherited,wpos,q5,eps,word:w});
    }
  }
  ensure(custodyContexts.size===custody.counts.current_graph_V_links,"Complete baseline custody contexts");
  ensure(Array.isArray(lower.q5_origins)&&Array.isArray(lower.q5_endpoint_support)&&lower.q5_origins.length===lower.q5_endpoint_support.length,"Complete lower original Q5 domain");
  const lowerFive=new Map(),lowerTrueByQuery=new Map();
  for(let i=0;i<lower.q5_origins.length;i++) {
    const o=lower.q5_origins[i],s=lower.q5_endpoint_support[i];
    ensure(o&&Array.isArray(o.key)&&o.key.length===2&&o.key.every(nat)&&!lowerFive.has(key(o.key)),"Unique lower Q5 key");
    const q=fiveByQuery.get(o.key[0]);
    ensure(q&&o.key[1]<q.kept_endpoints.length&&same(o.row,q.kept_endpoints[o.key[1]])&&same(o.q7_input,q.Q7),"Literal lower Q5 origin");
    ensure(s&&same(s.key,o.key)&&s.q3_query===o.q3_query&&typeof s.allow==="boolean","Lower saved support key");
    positions(s.joint_supported_q3_original_positions,"Lower supported Q3 positions");
    ensure(s.allow===(s.joint_supported_q3_original_positions.length>0),"Lower saved support existence");
    lowerFive.set(key(o.key),{origin:o,support:s});
    if(s.allow){if(!lowerTrueByQuery.has(q.index))lowerTrueByQuery.set(q.index,[]);lowerTrueByQuery.get(q.index).push(o.key[1]);}
  }
  for(const xs of lowerTrueByQuery.values())positions(xs,"Lower original Q5 support order");
  const projectedThree=new Map();
  ensure(Array.isArray(graph.q3_queries),"Projected Q3 table");
  for(const q of graph.q3_queries) {
    ensure(nat(q.index)&&!projectedThree.has(q.index)&&q.origin_filter,"Sparse projected Q3 identity");
    word(q.Q5,"Projected Q3 input");positions(q.origin_filter.retained_endpoint_positions,"Projected Q3 origins");
    projectedThree.set(q.index,q);
  }
  const selectedFive=new Map(),fiveByChildQuery=new Map();
  for(const q of graph.q5_outputs) {
    const original=fiveByQuery.get(q.index),projection=q.joint_factor_projection;
    ensure(same(q.Q7,original.Q7)&&Array.isArray(q.Q5_links)&&same(q.Q5,q.Q5_links.map(l=>l.Q5))&&q.origin_filter&&projection,"Projected Q5 ordered word contexts");
    positions(q.origin_filter.retained_Q5_link_positions,"Projected Q5 f7cf links");
    ensure(q.origin_filter.retained_Q5_link_positions.length===q.Q5_links.length,"Q5 link-position coverage");
    const selected=projection.supported_original_census_endpoint_positions;positions(selected,"Selected original Q5 occurrences");
    ensure(same(selected,lowerTrueByQuery.get(q.index)||[]),"Projection retains exactly lower-supported Q5 occurrences");
    const links=new Map();
    q.Q5_links.forEach((l,p)=>{
      word(l.Q5,"Q5 context");ensure(nat(l.q3_query)&&!links.has(key(l.Q5))&&nat(l.original_link_position),"Exact Q5 child context");
      const child=projectedThree.get(l.q3_query);
      ensure(child&&same(child.Q5,l.Q5)&&l.Q3_count===child.kept_words.length&&l.Q3_endpoint_count===child.kept_endpoints.length,"Projected Q3 child counts");
      links.set(key(l.Q5),{link:l,current_position:p,f7cf_position:q.origin_filter.retained_Q5_link_positions[p],child});
    });
    const items=[];
    for(const p of selected) {
      ensure(p<original.kept_endpoints.length,"Selected Q5 position bound");
      const r=original.kept_endpoints[p],lo=lowerFive.get(key([q.index,p])),ctx=links.get(key(r[0]));
      ensure(lo&&lo.support.allow&&ctx&&lo.origin.q3_query===ctx.link.q3_query,"SAME lower-supported Q5 occurrence and Q3 child");
      ensure(lo.support.joint_supported_q3_original_positions.every(x=>ctx.child.origin_filter.retained_endpoint_positions.includes(x)),"Every lower continuation retains the same Q3 origin");
      const item={key:[q.index,p],row:r,q7_input:q.Q7,q3_query:ctx.link.q3_query,
        q5_link:{current_position:ctx.current_position,position_in_f7cf:ctx.f7cf_position,inherited_original_link_position:ctx.link.original_link_position},
        lower_joint_supported_q3_original_positions:lo.support.joint_supported_q3_original_positions.slice()};
      selectedFive.set(key(item.key),item);items.push(item);
    }
    ensure(links.size===new Set(items.map(x=>key(x.row[0]))).size,"Every projected Q5 word has original supported occurrences");
    fiveByChildQuery.set(q.index,items);
  }
  // These four scalar helpers are byte-literal to the previously reviewed 9e7 producer.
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
  const fiveFactors=[],fiveFactorsByKey=new Map();
  for(const item of selectedFive.values()) {
    const r=item.row,image=aligned(r[0],1,r[1]),inlet=exitCarry(image,0);
    const initialPad=1+exitCarry(image.slice().reverse(),r[2]),pad=prefixSeamPad(image,r[2],initialPad);
    ensure(image.length===CUT&&image.every(x=>nat(x)&&x<=18)&&bit(inlet)&&initialPad>=1&&initialPad<=2&&nat(pad)&&pad<=9,"Exact Q5 row-image and variable image carry");
    const factor={...item,seam:{image_prefix:image,inlet,initial_pad:initialPad,pad,image_endpoint:r[2],pad_plus_inlet:pad+inlet,
      requires_shifted_target_zero:pad+inlet<r[2],requires_shifted_target_one:r[2]+10<=pad+inlet}};
    fiveFactors.push(factor);fiveFactorsByKey.set(key(item.key),factor);
  }
  const sevenOrigins=new Map(),sevenSupport=new Map(),globalFive=new Map(),pairDecisions=[],contextualFiveSupport=[],linkSupport=[],querySupport=[];
  for(const f of fiveFactors)globalFive.set(key(f.key),{key:f.key,q3_query:f.q3_query,incoming_contexts:[],supported_contexts:[]});
  const seenPairs=new Set(),seenContexts=new Set(),referencedFiveQueries=new Set();
  let expectedPairs=0,allowedPairs=0,rejectedPairs=0,supportedLinks=0,supportedQueries=0;
  for(const q of graph.q7_outputs) {
    const saved=sevenByQuery.get(q.index),projection=q.joint_factor_projection;
    ensure(same(q.Z,saved.record.Z)&&Array.isArray(q.V_links)&&same(q.V,q.V_links.map(l=>l.V))&&q.origin_filter&&projection,"Projected Q7 exact saved query");
    const f7cfPositions=q.origin_filter.retained_V_link_positions,a50Positions=projection.retained_V_link_positions;
    positions(f7cfPositions,"Q7 f7cf link positions");positions(a50Positions,"Q7 immediate a50 positions");
    ensure(f7cfPositions.length===q.V_links.length&&a50Positions.length===q.V_links.length,"Q7 link coordinate coverage");
    let queryAllowed=false;
    const seenWords=new Set();
    for(let p=0;p<q.V_links.length;p++) {
      const l=q.V_links[p],contextKey=[q.index,f7cfPositions[p]],ck=key(contextKey),authority=custodyContexts.get(ck);
      ensure(authority&&!seenContexts.has(ck)&&!seenWords.has(key(l.V)),"Unique SAME original V context");seenContexts.add(ck);seenWords.add(key(l.V));
      word(l.V,"Projected V");
      ensure(same(l.V,authority.word)&&a50Positions[p]===authority.a50&&l.original_link_position===authority.inherited&&l.q5_query===authority.q5,"Exact original/current V link coordinates");
      ensure(same(l.Q7,[8,...l.V.slice(0,9)])&&same(l.Q7,fiveByQuery.get(l.q5_query).Q7),"Accepted812 inclusive Q7 prefix relation");
      const child=graph.q5_outputs[l.q5_query],fives=fiveByChildQuery.get(l.q5_query);
      ensure(child&&same(child.Q7,l.Q7)&&l.Q5_count===child.Q5.length&&fives&&fives.length>0,"Exact nonempty Q5 child context");
      referencedFiveQueries.add(l.q5_query);
      const vPositions=authority.eps,allowedByFive=new Map(fives.map(f=>[key(f.key),[]])),supportedV=[];
      expectedPairs+=vPositions.length*fives.length;ensure(nat(expectedPairs),"Pair domain integer bound");
      for(const vp of vPositions) {
        const vr=saved.record.kept_endpoints[vp],vk=[q.index,vp],vks=key(vk);
        ensure(vr&&same(vr[0],l.V)&&!sevenOrigins.has(vks),"Literal original V occurrence assigned once");
        const shifted=Math.floor((vr[0][CUT-1]+vr[1])/10);
        ensure(bit(shifted),"Shifted physical Q7 residual carry");
        const origin={key:vk,row:vr,target_Z:q.Z,q5_query:l.q5_query,shifted_source_endpoint:shifted,
          q7_link:{current_position:p,position_in_a50:a50Positions[p],position_in_f7cf:f7cfPositions[p],inherited_original_link_position:l.original_link_position},
          original_kept_word_position:authority.wpos};
        sevenOrigins.set(vks,origin);
        const compatibleFive=[];
        for(const f of fives) {
          const factor=fiveFactorsByKey.get(key(f.key)),seam=factor.seam;
          const allow=vr[0].length===0||((!seam.requires_shifted_target_zero||shifted===0)&&(!seam.requires_shifted_target_one||shifted===1));
          const pk=[q.index,vp,f.key[0],f.key[1]];
          ensure(!seenPairs.has(key(pk)),"Unique original V/Q5 pair");seenPairs.add(key(pk));pairDecisions.push([...pk,allow]);
          if(allow){allowedPairs++;compatibleFive.push(f.key[1]);allowedByFive.get(key(f.key)).push(vp);}else rejectedPairs++;
        }
        const allow=compatibleFive.length>0;
        if(allow)supportedV.push(vp);
        sevenSupport.set(vks,{key:vk,q5_query:l.q5_query,allow,compatible_q5_original_positions:compatibleFive});
      }
      const supportedFive=[];
      for(const f of fives) {
        const allowedV=allowedByFive.get(key(f.key)),allow=allowedV.length>0,g=globalFive.get(key(f.key));
        const record={key:[q.index,f7cfPositions[p],f.key[0],f.key[1]],allow,compatible_q7_Root15_positions:allowedV};
        contextualFiveSupport.push(record);g.incoming_contexts.push(contextKey.slice());
        if(allow){supportedFive.push(f.key[1]);g.supported_contexts.push(contextKey.slice());}
      }
      const allow=supportedV.length>0;
      ensure(allow===(supportedFive.length>0),"Both views of exact context support");
      if(allow){supportedLinks++;queryAllowed=true;}
      linkSupport.push({key:contextKey,current_position:p,position_in_a50:a50Positions[p],inherited_original_link_position:l.original_link_position,
        V:l.V,Q7:l.Q7,q5_query:l.q5_query,allow,supported_q7_Root15_positions:supportedV,supported_q5_original_positions:supportedFive});
    }
    querySupport.push([q.index,queryAllowed]);if(queryAllowed)supportedQueries++;
  }
  ensure(pairDecisions.length===expectedPairs&&seenPairs.size===expectedPairs&&allowedPairs+rejectedPairs===expectedPairs,"Complete new57 pair domain");
  const expectedLiveFive=new Set(graph.q5_outputs.filter(q=>q.Q5_links.length>0).map(q=>q.index));
  ensure(referencedFiveQueries.size===expectedLiveFive.size&&[...expectedLiveFive].every(q=>referencedFiveQueries.has(q)),"Every retained Q5 query has an exact incoming V context");
  const fiveSupport=[],fiveQuerySupport=[];
  let supportedFiveOrigins=0,supportedFiveQueries=0;
  for(const g of globalFive.values()) {
    ensure(g.incoming_contexts.length>0,"Every original selected Q5 occurrence has incoming contexts");
    const allow=g.supported_contexts.length>0;if(allow)supportedFiveOrigins++;
    fiveSupport.push({...g,allow});
  }
  for(const q of graph.q5_outputs) {
    const allow=fiveByChildQuery.get(q.index).some(f=>globalFive.get(key(f.key)).supported_contexts.length>0);
    fiveQuerySupport.push([q.index,allow]);if(allow)supportedFiveQueries++;
  }
  const byOrigin=(a,b)=>a.key[0]-b.key[0]||a.key[1]-b.key[1];
  const orderedSeven=[...sevenOrigins.values()].sort(byOrigin),orderedSevenSupport=[...sevenSupport.values()].sort(byOrigin);
  ensure(same(orderedSeven.map(x=>x.key),orderedSevenSupport.map(x=>x.key)),"Original V occurrence order preserved");
  const counts={q7_query_slots:graph.q7_outputs.length,q5_query_slots:graph.q5_outputs.length,
    original_q7_endpoint_occurrences:originalSevenCount,original_q5_endpoint_occurrences:originalFiveCount,
    selected_q7_origins:orderedSeven.length,selected_q5_origins:fiveFactors.length,contexts:linkSupport.length,
    pairs:expectedPairs,allowed_pairs:allowedPairs,rejected_pairs:rejectedPairs,
    supported_q7_origins:orderedSevenSupport.filter(x=>x.allow).length,supported_q5_origins:supportedFiveOrigins,
    supported_q7_links:supportedLinks,supported_q7_queries:supportedQueries,supported_q5_queries:supportedFiveQueries};
  return {
    schema:"p196-q7-q5-original-occurrence-factors/v1",status:"COMPUTATIONAL_NECESSARY_FACTORS_NATIVE_QUALIFICATION_EXTERNAL",common_cut:CUT,
    input_identities:ids,frozen_invocation:binding,input_graph:binding.projected_graph,base_graph:BASE,origin_coordinate_graph:ORIGINAL,
    predicate_source:PREDICATE,original_q5_annotations:FIVE,original_q7_annotations:SEVEN,link_custody:LINKS,
    pair_key_columns:["q7_original_query","q7_Root15_kept_endpoint_position","q5_original_query","q5_original_kept_endpoint_position","allow"],
    contextual_q5_key_columns:["q7_original_query","q7_link_position_in_f7cf","q5_original_query","q5_original_kept_endpoint_position"],
    q7_origins:orderedSeven,q5_factors:fiveFactors,new57_pair_decisions:pairDecisions,
    q7_endpoint_support:orderedSevenSupport,contextual_q5_support:contextualFiveSupport,global_q5_support:fiveSupport,
    q7_link_support:linkSupport,q7_query_support:querySupport,q5_query_support:fiveQuerySupport,counts,
    required_companions:{
      existing_one_three:{identity:MATRIX13,required:true,complete_unmodified:true},
      lower_three_five_one:{identity:LOWER,required:true,complete_unmodified:true},
      projected_graph:{identity:binding.projected_graph,required:true,unmodified:true},
      original_annotations:{five:FIVE,seven:SEVEN,required:true},
      path_rule:"A full retained path must use this saved57 decision, the saved35 decision and saved13 decision at the identical original Q5 and Q3 occurrences. Marginal support is insufficient."
    },
    exact_semantics:{
      five:"(Q5.take10, exitCarry(Q5.drop10).reverse1, exitCarry((aligned Q5 1 1).drop10).reverse0)",
      seven:"(V.take10, exitCarry(V.drop10).reverse0, exitCarry((aligned V 0 0).drop10).reverse0), V=Q7.tail++[4]",
      prefix_relation:"Q7.take10=[8]++V.take9, including V.length=10.",
      shifted_target:"exitCarry(Q7.drop10).reverse0=(V.take10.last+V_source_endpoint)/10.",
      row_image:"aligned(Q5prefix,1,Q5_source_endpoint)",
      row_inlet:"exitCarry(row_image,0)",
      initial_pad:"1+exitCarry(row_image.reverse,Q5_image_endpoint)",
      residual_pad:"prefixSeamPad(row_image,Q5_image_endpoint,initial_pad)",
      possible:"(P+I<Q5image -> shifted=0) AND (Q5image+10<=P+I -> shifted=1); the source theorem's empty-prefix antecedent is retained, but this adapter accepts ten-cell rows only.",
      border:"No strict/full cut is inferred from endpoint values or word length10. V's full-cut inverse endpoints0/0 and terminal endpoint1 remain distinct; no terminal checker is called.",
      images:"Both original image endpoints are retained literally; the V image endpoint is not identified with the Q5 image endpoint.",
      root_ports:"Recovered V membership keeps outer inlet1 and the two original image0/pad7 or image1/pad8 roots."
    },
    support_scope:{
      V:"Each V occurrence is supported only by original Q5 occurrences in its exact child query.",
      Q5_context:"Contextual support retains the original incoming V query/link. A rejected context is not a global Q5 rejection.",
      Q5_global:"The returned global Q5 flag is the union over exact incoming V contexts, all already restricted to saved lower joint support.",
      propagation:"No graph is pruned or propagated by this factor adapter."
    },
    actions:{factor_adapter_invocations:1,new57_pair_evaluations:expectedPairs,old35_predicate_evaluations:0,old13_predicate_evaluations:0,
      inverse_queries:0,terminal_checker_evaluations:0,old_census_invocations:0,graph_projection_invocations:0,native_original_intake_actions:0,ref_mutations:0},
    qualification:"Only the new52856 necessary pair predicate is evaluated when Root invokes this source. Exact saved original occurrences and lower support are retained. No new inverse enumeration, terminal test, finite Lean coverage, global compatible carry witness or physical realization is asserted."
  };
}
