function projectSavedFiveSevenJointOrigins(input, hash) {
  "use strict";
  const GRAPH={git_blob:"88f58ebbd6aa6a44a540526a03151a81239035b1",bytes:5907478,sha256:"d60f22c91b20fbda662b0e37dffc2491c820da6ba7040f2824c38330bd9ac5bf"};
  const FACTOR57={git_blob:"7ee7dfa2108c5dcf7e3cf414ec59c930cca8d011",bytes:6547284,sha256:"6a20ea46b387a88a7a6cf82c7c8be8448da00cd6a699876ab0e0f877f4aebe61"};
  const FACTOR35={git_blob:"36f7ab67fd7dee6e73a29d9d7453d5265df0fb71",bytes:5564659,sha256:"0d56a81f6c486b2ae0d26f306b7fe0c0a69c2bad5206f2b7de4eff1cc71bdc88"};
  const MATRIX13={git_blob:"e07d64a18466629e001bacd9f2c553e9c4aa1724",bytes:7615372,sha256:"17a393e4002048fef89d2f123c9584fe0282e06876b84bd9c7f5aef9b66f9168"};
  const BASE={git_blob:"a50bba1cafdbda80422e7e3fa462730ea1e62128",bytes:4976322,sha256:"351e68ef8b14fc08389eb169ab68e4ec5b344774859f515a2871a3af8ee94a0d"};
  const ORIGINAL={git_blob:"f7cfb5c0ebb068c1f184187fe02ab12659c104a9",bytes:6247286,sha256:"ebbdc48d3eb6cdfe4fc6354a5d787eba1f5bae66d95f3f6ec851fbf497031ae7"};
  const FIVE={git_blob:"d022e10deb1ed6e7ab00fa29111429f82e5dde5f",bytes:485205,sha256:"e410744ebaf6df4773864611557e3bb60c9549d06c9254f62ba90aa43678bf5f"};
  const SEVEN={git_blob:"0b17cdae322f1d052c36d0787b0a6a629e5898ce",bytes:1125547,sha256:"de48018a0bf20584048260f5b60b31ea7c4951a0e56ccd210dd3628795578286"};
  const LINKS={git_blob:"28ce5e36faf59d39ba205cd42830a058c319c3af",bytes:186019,sha256:"5e2681eb4457fec85370714e463e4ea11e45bcf638015fe1b11b0904136504d6"};
  const BINDING57={git_blob:"983a22b6809cd90f0f4bc22e654c6a8b4cd4a22a",bytes:5141,sha256:"ec0f1f41dca99c9dcd8655adc84e8832ab26de81a1a0cb839222a6aa1d5f321f"};
  const PREDICATE57={git_blob:"52856de58dd165859fc001125fac7f6d7b501a18",bytes:19771,sha256:"2e20639f7c21d8b12f4940cb77469068c4363615f79277fcb57f3c1e2561334d"};
  const OLDPROJECTOR={git_blob:"d56901550d0c994c3b85b930c739837d134eab31",bytes:46351,sha256:"266dcdc8f3e9ea973a55ecd41d84925cbba8e73fdf7320f211ea61108c396ed2"};
  const CUT=10;
  const ensure=(ok,message)=>{if(!ok)throw Error(message);};
  const nat=x=>Number.isSafeInteger(x)&&x>=0,bit=x=>x===0||x===1;
  const key=x=>JSON.stringify(x),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const sameId=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  ensure(input&&hash&&typeof hash.id==="function","Exact input texts and pinned hash.id required");
  const inputIds={};
  for(const [field,id]of [["graph_text",GRAPH],["factor57_text",FACTOR57],["factor35_text",FACTOR35],["matrix13_text",MATRIX13]]){
    ensure(typeof input[field]==="string","Missing exact input "+field);
    inputIds[field]=hash.id(input[field]);ensure(sameId(inputIds[field],id),"Exact complete input identity "+field);
  }
  ensure(typeof input.binding_text==="string","Frozen invocation binding required");
  inputIds.binding_text=hash.id(input.binding_text);
  const binding=JSON.parse(input.binding_text);
  ensure(binding.schema==="p196-saved57-joint-graph-projection-invocation/v1"&&binding.status==="FROZEN_ROOT_INVOCATION"&&binding.common_cut===CUT,"Frozen invocation scope");
  for(const [field,id]of [["input_graph",GRAPH],["saved57",FACTOR57],["saved35",FACTOR35],["saved13",MATRIX13],["original_q5_annotations",FIVE],["original_q7_annotations",SEVEN],["link_custody",LINKS],["factor57_invocation",BINDING57],["structural_reference",OLDPROJECTOR],["predicate57_source",PREDICATE57]])
    ensure(sameId(binding[field],id),"Frozen invocation identity "+field);
  const graph=JSON.parse(input.graph_text),f57=JSON.parse(input.factor57_text),f35=JSON.parse(input.factor35_text),m13=JSON.parse(input.matrix13_text);
  ensure(graph.schema==="p196-q5-q3-q1-joint-factor-graph-projection/v1"&&graph.status==="COMPUTATIONAL_NECESSARY_GRAPH_WITH_REQUIRED_JOINT_FACTORS","Current graph schema");
  ensure(sameId(graph.source_graph,BASE)&&sameId(graph.origin_coordinate_graph,ORIGINAL)&&sameId(graph.input_identities.joint_factors_text,FACTOR35),"Current graph predecessor custody");
  const oldCompanions=graph.factor_constraint_companions;
  ensure(oldCompanions&&oldCompanions.existing_one_three.required===true&&sameId(oldCompanions.existing_one_three.identity,MATRIX13)&&oldCompanions.new_three_five_one.required===true&&sameId(oldCompanions.new_three_five_one.identity,FACTOR35),"Both original complete lower companions");
  ensure(f57.schema==="p196-q7-q5-original-occurrence-factors/v1"&&f57.common_cut===CUT&&sameId(f57.input_graph,GRAPH)&&sameId(f57.base_graph,BASE)&&sameId(f57.origin_coordinate_graph,ORIGINAL),"Exact saved57 graph domain");
  ensure(sameId(f57.input_identities.binding_text,BINDING57)&&sameId(f57.predicate_source,PREDICATE57)&&sameId(f57.original_q5_annotations,FIVE)&&sameId(f57.original_q7_annotations,SEVEN)&&sameId(f57.link_custody,LINKS),"Exact saved57 source and original occurrences");
  ensure(sameId(f57.required_companions.existing_one_three.identity,MATRIX13)&&f57.required_companions.existing_one_three.required===true&&sameId(f57.required_companions.lower_three_five_one.identity,FACTOR35)&&f57.required_companions.lower_three_five_one.required===true,"Saved57 retains both lower factors");
  ensure(same(f57.pair_key_columns,["q7_original_query","q7_Root15_kept_endpoint_position","q5_original_query","q5_original_kept_endpoint_position","allow"])&&same(f57.contextual_q5_key_columns,["q7_original_query","q7_link_position_in_f7cf","q5_original_query","q5_original_kept_endpoint_position"]),"Saved57 original coordinate columns");
  ensure(f35.schema==="p196-q5-q3-q1-joint-origin-factors/v1"&&f35.common_cut===CUT&&sameId(f35.input_graph,BASE)&&sameId(f35.original_origin_graph,ORIGINAL)&&sameId(f35.existing_one_three_matrix,MATRIX13)&&sameId(f35.original_q5_annotations,FIVE),"Exact saved35 provenance");
  ensure(same(f35.new35_pair_key_columns,["q5_original_query","q5_original_kept_endpoint_position","q3_original_query","q3_endpoint_position_in_f7cf","allow"]),"Saved35 original coordinate columns");
  ensure(m13.schema==="p196-q1-q3-adjacent-origin-matrix/v1"&&m13.common_cut===CUT&&sameId(m13.input_graph,BASE)&&sameId(m13.original_origin_graph,ORIGINAL),"Exact saved13 provenance");
  ensure(same(m13.pair_key_columns,["q3_original_query","q3_original_endpoint_position","q1_original_query","q1_original_endpoint_position","allow"]),"Saved13 original coordinate columns");
  function word(w,label){ensure(Array.isArray(w)&&w.length===CUT&&w.every(x=>nat(x)&&x<=18),label+" bounded ten-cell word");}
  function row(r,label){ensure(Array.isArray(r)&&r.length===3&&bit(r[1])&&bit(r[2]),label+" exact endpoint triple");word(r[0],label);}
  function positions(xs,n,label){ensure(Array.isArray(xs)&&xs.length===n&&xs.every(nat),label+" position coverage");for(let i=1;i<xs.length;i++)ensure(xs[i-1]<xs[i],label+" strict order");}
  function keyed(xs,width,label){
    ensure(Array.isArray(xs),label+" array");const out=new Map();
    for(const x of xs){ensure(x&&Array.isArray(x.key)&&x.key.length===width&&x.key.every(nat)&&!out.has(key(x.key)),label+" unique original key");out.set(key(x.key),x);}
    return out;
  }
  function primary(xs,label){
    ensure(Array.isArray(xs),label+" complete primary slots");const out=new Map();
    xs.forEach((q,i)=>{ensure(q&&q.index===i&&q.origin_filter&&q.joint_factor_projection,label+" fixed original slot");out.set(q.index,q);});return out;
  }
  function sparse(xs,label){
    ensure(Array.isArray(xs),label+" sparse table");const out=new Map();
    for(const q of xs){
      ensure(q&&nat(q.index)&&!out.has(q.index)&&q.origin_filter&&Array.isArray(q.kept_endpoints)&&q.kept_endpoints.length>0&&Array.isArray(q.kept_words),label+" original query");
      positions(q.origin_filter.retained_endpoint_positions,q.kept_endpoints.length,label+" f7cf endpoints");
      positions(q.origin_filter.retained_word_positions,q.kept_words.length,label+" f7cf words");
      const projection=new Set(),words=new Set();
      for(const w of q.kept_words){word(w,label);ensure(!words.has(key(w)),label+" distinct projected words");words.add(key(w));}
      for(const r of q.kept_endpoints){row(r,label);ensure(words.has(key(r[0])),label+" endpoint word");projection.add(key(r[0]));}
      ensure(projection.size===words.size,label+" complete word projection");out.set(q.index,q);
    }return out;
  }
  const B=primary(graph.queries,"B"),Q9=primary(graph.q9_outputs,"Q9"),Q7=primary(graph.q7_outputs,"Q7"),Q5=primary(graph.q5_outputs,"Q5");
  ensure(Q7.size===2580&&Q5.size===1038,"Original Q7/Q5 query slots");
  const Q1=sparse(graph.q1_queries,"Q1"),Q3=sparse(graph.q3_queries,"Q3");
  const oneOrigins=new Map(),threeOrigins=new Map(),threeByQuery=new Map(),q3LinkByWord=new Map();
  for(const q of graph.q1_queries){
    word(q.Q3,"Q1 target");q.kept_endpoints.forEach((r,p)=>{const origin=[q.index,q.origin_filter.retained_endpoint_positions[p]];ensure(!oneOrigins.has(key(origin)),"Unique current Q1 origin");oneOrigins.set(key(origin),{key:origin,row:r,current_position:p,target_word:q.Q3});});
  }
  const referenced1=new Set();
  for(const q of graph.q3_queries){
    word(q.Q5,"Q3 target");ensure(q.joint_factor_projection&&Array.isArray(q.Q1_links)&&same(q.kept_words,q.Q1_links.map(l=>l.Q3)),"Current ordered Q3/Q1 links");
    positions(q.origin_filter.retained_Q1_link_positions,q.Q1_links.length,"Q3 f7cf child links");
    for(const [field,n]of [["retained_endpoint_positions",q.kept_endpoints.length],["retained_word_positions",q.kept_words.length],["retained_Q1_link_positions",q.Q1_links.length]])positions(q.joint_factor_projection[field],n,"Q3 a50 "+field);
    ensure(Array.isArray(q.retained_endpoint_indices)&&q.retained_endpoint_indices.length===q.kept_endpoints.length&&q.retained_endpoint_indices.every(nat)&&Array.isArray(q.retained_word_indices)&&q.retained_word_indices.length===q.kept_words.length&&q.retained_word_indices.every(nat),"Separate historical Q3 census coordinates");
    const links=new Map();
    q.Q1_links.forEach((l,p)=>{const child=Q1.get(l.q1_query);ensure(child&&same(child.Q3,l.Q3)&&!links.has(key(l.Q3))&&l.Q1_count===child.kept_words.length&&l.Q1_endpoint_count===child.kept_endpoints.length,"Exact current Q1 child");links.set(key(l.Q3),{child,position:p,position_in_a50:q.joint_factor_projection.retained_Q1_link_positions[p],position_in_f7cf:q.origin_filter.retained_Q1_link_positions[p]});referenced1.add(child.index);});
    const origins=[];
    q.kept_endpoints.forEach((r,p)=>{const l=links.get(key(r[0])),origin=[q.index,q.origin_filter.retained_endpoint_positions[p]];ensure(l&&!threeOrigins.has(key(origin)),"SAME Q3 origin and exact Q1 child");const item={key:origin,row:r,current_position:p,position_in_a50:q.joint_factor_projection.retained_endpoint_positions[p],historical_census_endpoint_index:q.retained_endpoint_indices[p],q1_query:l.child.index,link:l};threeOrigins.set(key(origin),item);origins.push(item);});
    threeByQuery.set(q.index,origins);q3LinkByWord.set(q.index,links);
  }
  ensure(referenced1.size===Q1.size&&[...Q1.keys()].every(q=>referenced1.has(q)),"Input Q1 reachability");
  const savedOne=keyed(m13.q1_origins,2,"Saved13 Q1"),savedThree=keyed(m13.q3_origins,2,"Saved13 Q3"),saved13Support=keyed(m13.q3_endpoint_support,2,"Saved13 support");
  for(const o of oneOrigins.values()){const s=savedOne.get(key(o.key));ensure(s&&same(s.row,o.row)&&s.current_position===o.current_position&&same(s.target_word,o.target_word),"Literal current Q1 origin in complete13");}
  for(const t of threeOrigins.values()){
    const s=savedThree.get(key(t.key));ensure(s&&same(s.row,t.row)&&s.current_position===t.position_in_a50&&s.historical_census_endpoint_index===t.historical_census_endpoint_index&&s.q1_query===t.q1_query&&same(s.q1_link,{current_position:t.link.position_in_a50,original_position:t.link.position_in_f7cf}),"Literal current Q3 origin and all old positions");
  }
  // Read only saved booleans in the complete current subdomain. No predicate is called.
  const decisions13=new Map();let expected13=0;
  for(const t of threeOrigins.values())expected13+=Q1.get(t.q1_query).kept_endpoints.length;
  ensure(Array.isArray(m13.pair_decisions)&&nat(expected13),"Complete saved13 decision array");
  for(const p of m13.pair_decisions){
    ensure(Array.isArray(p)&&p.length===5&&p.slice(0,4).every(nat)&&typeof p[4]==="boolean","Saved13 decision shape");
    const t=threeOrigins.get(key(p.slice(0,2)));if(!t)continue;
    const o=oneOrigins.get(key(p.slice(2,4))),pk=key(p.slice(0,4));ensure(o&&t.q1_query===p[2]&&same(o.target_word,t.row[0])&&!decisions13.has(pk),"Exact current saved13 pair path");decisions13.set(pk,p[4]);
  }
  ensure(decisions13.size===expected13,"Complete current saved13 pair subdomain");
  const inheritedChildren=new Map();
  for(const t of threeOrigins.values()){
    const child=Q1.get(t.q1_query),ps=[];
    child.kept_endpoints.forEach((r,p)=>{const op=child.origin_filter.retained_endpoint_positions[p],pk=key([t.key[0],t.key[1],child.index,op]);ensure(decisions13.has(pk),"Every current Q1 occurrence has a saved13 decision");if(decisions13.get(pk))ps.push(op);});
    const s=saved13Support.get(key(t.key));ensure(s&&s.q1_query===t.q1_query&&typeof s.allow==="boolean"&&same(s.compatible_q1_original_positions,ps)&&s.allow===(ps.length>0)&&ps.length>0,"Exact inherited current Q1 support");
    inheritedChildren.set(key(t.key),{q1_query:t.q1_query,positions:ps});
  }
  const lowerThree=keyed(f35.q3_factors,2,"Saved35 Q3 factors"),lowerFive=keyed(f35.q5_origins,2,"Saved35 Q5"),lowerFiveSupport=keyed(f35.q5_endpoint_support,2,"Saved35 Q5 support");
  for(const t of threeOrigins.values()){const f=lowerThree.get(key(t.key)),ch=inheritedChildren.get(key(t.key));ensure(f&&same(f.row,t.row)&&f.current_position===t.position_in_a50&&f.historical_census_endpoint_index===t.historical_census_endpoint_index&&f.q1_query===t.q1_query&&same(f.q1_link,{current_position:t.link.position_in_a50,original_position:t.link.position_in_f7cf})&&same(f.compatible_q1_original_positions,ch.positions),"SAME middle origin in saved35 and saved13");}
  const fiveContexts=new Map(),fiveContextByQuery=new Map(),fiveByQuery=new Map();
  for(const q of graph.q5_outputs){
    word(q.Q7,"Q5 target");ensure(Array.isArray(q.Q5_links)&&same(q.Q5,q.Q5_links.map(l=>l.Q5)),"Current ordered Q5 links");
    positions(q.origin_filter.retained_Q5_link_positions,q.Q5_links.length,"Q5 f7cf links");positions(q.joint_factor_projection.retained_Q5_link_positions,q.Q5_links.length,"Q5 a50 links");
    const selected=q.joint_factor_projection.supported_original_census_endpoint_positions;positions(selected,selected.length,"Current original Q5 occurrences");
    const byWord=new Map(),contexts=[];
    q.Q5_links.forEach((l,p)=>{word(l.Q5,"Q5 word");const child=Q3.get(l.q3_query);ensure(child&&same(child.Q5,l.Q5)&&!byWord.has(key(l.Q5))&&nat(l.original_link_position)&&l.Q3_count===child.kept_words.length&&l.Q3_endpoint_count===child.kept_endpoints.length,"Exact current Q5 child");const c={key:[q.index,q.origin_filter.retained_Q5_link_positions[p]],query:q.index,current_position:p,position_in_a50:q.joint_factor_projection.retained_Q5_link_positions[p],position_in_f7cf:q.origin_filter.retained_Q5_link_positions[p],inherited:l.original_link_position,link:l,child,fives:[]};byWord.set(key(l.Q5),c);fiveContexts.set(key(c.key),c);contexts.push(c);});
    fiveContextByQuery.set(q.index,{byWord,contexts,selected});fiveByQuery.set(q.index,[]);
  }
  ensure(Array.isArray(f57.q5_factors),"Complete selected saved57 Q5 factors");
  const fiveOrigins=new Map();let previousFive=null;
  for(const f of f57.q5_factors){
    ensure(f&&Array.isArray(f.key)&&f.key.length===2&&f.key.every(nat)&&!fiveOrigins.has(key(f.key)),"Unique original saved57 Q5 origin");row(f.row,"Saved57 Q5 origin");
    if(previousFive)ensure(previousFive[0]<f.key[0]||(previousFive[0]===f.key[0]&&previousFive[1]<f.key[1]),"Original Q5 occurrence order");previousFive=f.key;
    const q=Q5.get(f.key[0]),c=q&&fiveContextByQuery.get(q.index).byWord.get(key(f.row[0])),old=lowerFive.get(key(f.key)),support=lowerFiveSupport.get(key(f.key));
    ensure(q&&c&&old&&support&&f.q3_query===c.child.index&&same(f.q7_input,q.Q7)&&same(f.q5_link,{current_position:c.current_position,position_in_f7cf:c.position_in_f7cf,inherited_original_link_position:c.inherited}),"Saved57 SAME current Q5 context");
    ensure(same(old.row,f.row)&&old.q3_query===f.q3_query&&same(old.q7_input,q.Q7)&&same(old.q5_link,{current_position:c.position_in_a50,position_in_f7cf:c.position_in_f7cf,inherited_original_link_position:c.inherited}),"Same Q5 origin with distinct old/current link maps");
    ensure(support.allow===true&&support.q3_query===f.q3_query&&same(support.joint_supported_q3_original_positions,f.lower_joint_supported_q3_original_positions),"Saved lower continuation retained literally");
    positions(f.lower_joint_supported_q3_original_positions,f.lower_joint_supported_q3_original_positions.length,"Saved35 Q3 continuation positions");
    ensure(f.lower_joint_supported_q3_original_positions.length>0&&f.lower_joint_supported_q3_original_positions.every(p=>threeOrigins.has(key([f.q3_query,p]))),"Complete selected lower continuation lies in the input graph");
    const item={origin:f,context:c,lower_positions:f.lower_joint_supported_q3_original_positions};fiveOrigins.set(key(f.key),item);c.fives.push(item);fiveByQuery.get(q.index).push(item);
  }
  for(const q of graph.q5_outputs){
    const items=fiveByQuery.get(q.index),data=fiveContextByQuery.get(q.index);
    ensure(same(items.map(f=>f.origin.key[1]),data.selected)&&data.contexts.every(c=>c.fives.length>0),"Exact original Q5 selected domain and every word context");
  }
  const decisions35=new Map();let expected35=0;
  for(const f of fiveOrigins.values())expected35+=threeByQuery.get(f.origin.q3_query).length;
  ensure(Array.isArray(f35.new35_pair_decisions)&&nat(expected35),"Complete saved35 decision array");
  for(const p of f35.new35_pair_decisions){
    ensure(Array.isArray(p)&&p.length===5&&p.slice(0,4).every(nat)&&typeof p[4]==="boolean","Saved35 decision shape");
    const f=fiveOrigins.get(key(p.slice(0,2))),t=threeOrigins.get(key(p.slice(2,4)));if(!f||!t)continue;
    const pk=key(p.slice(0,4));ensure(f.origin.q3_query===t.key[0]&&!decisions35.has(pk),"Exact current saved35 pair path");decisions35.set(pk,p[4]);
  }
  ensure(decisions35.size===expected35,"Complete current saved35 pair subdomain");
  const incomingThree=new Map([...threeOrigins.keys()].map(k=>[k,[]]));
  for(const f of fiveOrigins.values()){
    const supported=[];
    for(const t of threeByQuery.get(f.origin.q3_query)){const pk=key([...f.origin.key,...t.key]);ensure(decisions35.has(pk),"Every current Q3 occurrence has a saved35 decision");if(decisions35.get(pk)&&inheritedChildren.get(key(t.key)).positions.length>0){supported.push(t.key[1]);incomingThree.get(key(t.key)).push(f.origin.key);}}
    ensure(same(supported,f.lower_positions),"Exact SAME-Q3 lower35/13 continuation");
  }
  for(const xs of incomingThree.values())ensure(xs.length>0,"Every current Q3 origin has a current lower-supported Q5 origin");

  const sevenContexts=new Map(),sevenContextByQuery=new Map(),sevenOriginsByQuery=new Map();
  for(const q of graph.q7_outputs){
    word(q.Z,"Q7 target");ensure(Array.isArray(q.V_links)&&same(q.V,q.V_links.map(l=>l.V)),"Current ordered V links");
    positions(q.origin_filter.retained_V_link_positions,q.V_links.length,"Q7 f7cf links");
    positions(q.joint_factor_projection.retained_V_link_positions,q.V_links.length,"Q7 a50 links");
    const byWord=new Map(),contexts=[];
    q.V_links.forEach((l,p)=>{
      word(l.V,"V word");word(l.Q7,"Physical Q7 prefix");
      const child=Q5.get(l.q5_query);
      ensure(child&&same(l.Q7,[8,...l.V.slice(0,CUT-1)])&&same(child.Q7,l.Q7)&&l.Q5_count===child.Q5.length&&child.Q5_links.length>0&&!byWord.has(key(l.V))&&nat(l.original_link_position),"SAME V/Q7 shift and exact current Q5 child");
      const c={key:[q.index,q.origin_filter.retained_V_link_positions[p]],query:q.index,current_position:p,position_in_a50:q.joint_factor_projection.retained_V_link_positions[p],position_in_f7cf:q.origin_filter.retained_V_link_positions[p],inherited:l.original_link_position,link:l,child,sevens:[],allow:false};
      ensure(!sevenContexts.has(key(c.key)),"Unique original V context");
      sevenContexts.set(key(c.key),c);byWord.set(key(l.V),c);contexts.push(c);
    });
    sevenContextByQuery.set(q.index,{byWord,contexts});sevenOriginsByQuery.set(q.index,[]);
  }
  ensure(Array.isArray(f57.q7_origins),"Complete original saved57 V origins");
  const sevenOrigins=new Map();let previousSeven=null;
  for(const v of f57.q7_origins){
    ensure(v&&Array.isArray(v.key)&&v.key.length===2&&v.key.every(nat)&&!sevenOrigins.has(key(v.key)),"Unique original V occurrence");row(v.row,"Saved57 V origin");
    if(previousSeven)ensure(previousSeven[0]<v.key[0]||(previousSeven[0]===v.key[0]&&previousSeven[1]<v.key[1]),"Original Root15 V occurrence order");previousSeven=v.key;
    const q=Q7.get(v.key[0]),c=q&&sevenContextByQuery.get(q.index).byWord.get(key(v.row[0]));
    ensure(q&&c&&v.q5_query===c.child.index&&same(v.target_Z,q.Z)&&bit(v.shifted_source_endpoint)&&nat(v.original_kept_word_position)&&same(v.q7_link,{current_position:c.current_position,position_in_a50:c.position_in_a50,position_in_f7cf:c.position_in_f7cf,inherited_original_link_position:c.inherited}),"SAME saved V origin and current/a50/f7cf link positions");
    const item={origin:v,context:c};sevenOrigins.set(key(v.key),item);c.sevens.push(item);sevenOriginsByQuery.get(q.index).push(item);
  }
  for(const c of sevenContexts.values())ensure(c.sevens.length>0,"Every retained V word has exact original endpoint occurrences");
  const savedSevenSupport=keyed(f57.q7_endpoint_support,2,"Saved57 V support"),savedFiveGlobal=keyed(f57.global_q5_support,2,"Saved57 global Q5 support");
  ensure(savedSevenSupport.size===sevenOrigins.size&&savedFiveGlobal.size===fiveOrigins.size&&Array.isArray(f57.new57_pair_decisions)&&Array.isArray(f57.contextual_q5_support)&&Array.isArray(f57.q7_link_support)&&Array.isArray(f57.q7_query_support)&&Array.isArray(f57.q5_query_support),"Complete saved57 support arrays");
  const supportedSeven=new Set(),supportedFive=new Set(),incomingFive=new Map([...fiveOrigins.keys()].map(k=>[k,{all:[],supported:[]}])),supportedFiveContexts=new Set();
  const sevenQuerySupport=new Map(),fiveQuerySupport=new Map();
  let pairCursor=0,contextCursor=0,linkCursor=0,queryCursor=0,expected57=0,allowed57=0,rejected57=0,supportedSevenLinks=0,supportedSevenQueries=0;
  for(const q of graph.q7_outputs){
    let queryAllow=false;
    for(const c of sevenContextByQuery.get(q.index).contexts){
      const fs=fiveByQuery.get(c.child.index),allowedByFive=new Map(fs.map(f=>[key(f.origin.key),[]])),supportedV=[];
      ensure(fs.length>0,"Every selected V context has its exact original Q5 child occurrences");
      expected57+=c.sevens.length*fs.length;ensure(nat(expected57),"Saved57 pair domain integer bound");
      for(const v of c.sevens){
        const compatible=[];
        for(const f of fs){
          const p=f57.new57_pair_decisions[pairCursor++];
          ensure(Array.isArray(p)&&p.length===5&&p.slice(0,4).every(nat)&&typeof p[4]==="boolean"&&same(p.slice(0,4),[...v.origin.key,...f.origin.key]),"Exact complete ordered saved57 pair domain");
          if(p[4]){allowed57++;compatible.push(f.origin.key[1]);allowedByFive.get(key(f.origin.key)).push(v.origin.key[1]);}else rejected57++;
        }
        const s=savedSevenSupport.get(key(v.origin.key)),allow=compatible.length>0;
        ensure(s&&s.q5_query===c.child.index&&typeof s.allow==="boolean"&&s.allow===allow&&same(s.compatible_q5_original_positions,compatible),"Saved V support equals its original-child Boolean decisions");
        if(allow){supportedSeven.add(key(v.origin.key));supportedV.push(v.origin.key[1]);}
      }
      const supportedF=[];
      for(const f of fs){
        const compatible=allowedByFive.get(key(f.origin.key)),allow=compatible.length>0,record=f57.contextual_q5_support[contextCursor++],ck=[q.index,c.position_in_f7cf,...f.origin.key];
        ensure(record&&same(record.key,ck)&&typeof record.allow==="boolean"&&record.allow===allow&&same(record.compatible_q7_Root15_positions,compatible),"Exact contextual Q5 support at the SAME V query/link");
        const incoming=incomingFive.get(key(f.origin.key));incoming.all.push(c.key.slice());
        if(allow){incoming.supported.push(c.key.slice());supportedF.push(f.origin.key[1]);supportedFiveContexts.add(key(ck));}
      }
      c.allow=supportedV.length>0;ensure(c.allow===(supportedF.length>0),"Both sides of one saved57 context agree");
      const s=f57.q7_link_support[linkCursor++];
      ensure(s&&same(s.key,c.key)&&s.current_position===c.current_position&&s.position_in_a50===c.position_in_a50&&s.inherited_original_link_position===c.inherited&&same(s.V,c.link.V)&&same(s.Q7,c.link.Q7)&&s.q5_query===c.child.index&&typeof s.allow==="boolean"&&s.allow===c.allow&&same(s.supported_q7_Root15_positions,supportedV)&&same(s.supported_q5_original_positions,supportedF),"Exact saved57 V link support and both original endpoint lists");
      c.support=s;
      if(c.allow){queryAllow=true;supportedSevenLinks++;}
    }
    ensure(same(f57.q7_query_support[queryCursor++],[q.index,queryAllow]),"Every original Q7 query support slot");
    sevenQuerySupport.set(q.index,queryAllow);if(queryAllow)supportedSevenQueries++;
  }
  ensure(pairCursor===expected57&&pairCursor===f57.new57_pair_decisions.length&&allowed57+rejected57===expected57&&contextCursor===f57.contextual_q5_support.length&&linkCursor===f57.q7_link_support.length&&queryCursor===f57.q7_query_support.length,"All complete saved57 records consumed exactly once");
  for(const f of fiveOrigins.values()){
    const k=key(f.origin.key),incoming=incomingFive.get(k),s=savedFiveGlobal.get(k),allow=incoming.supported.length>0;
    ensure(incoming.all.length>0&&s&&s.q3_query===f.origin.q3_query&&typeof s.allow==="boolean"&&s.allow===allow&&same(s.incoming_contexts,incoming.all)&&same(s.supported_contexts,incoming.supported),"Global Q5 support is only the union of its exact incoming saved57 contexts");
    if(allow)supportedFive.add(k);
  }
  let fiveQueryCursor=0,supportedFiveQueries=0;
  for(const q of graph.q5_outputs){
    const allow=fiveByQuery.get(q.index).some(f=>supportedFive.has(key(f.origin.key)));
    ensure(same(f57.q5_query_support[fiveQueryCursor++],[q.index,allow]),"Every original Q5 query support slot");
    fiveQuerySupport.set(q.index,allow);if(allow)supportedFiveQueries++;
  }
  ensure(fiveQueryCursor===f57.q5_query_support.length,"Complete Q5 query support array");
  const factor57Counts={q7_query_slots:Q7.size,q5_query_slots:Q5.size,original_q7_endpoint_occurrences:11738,original_q5_endpoint_occurrences:7172,selected_q7_origins:sevenOrigins.size,selected_q5_origins:fiveOrigins.size,contexts:sevenContexts.size,pairs:expected57,allowed_pairs:allowed57,rejected_pairs:rejected57,supported_q7_origins:supportedSeven.size,supported_q5_origins:supportedFive.size,supported_q7_links:supportedSevenLinks,supported_q7_queries:supportedSevenQueries,supported_q5_queries:supportedFiveQueries};
  ensure(f57.counts&&typeof f57.counts==="object","Saved57 count object");
  for(const[name,value]of Object.entries(factor57Counts))ensure(nat(value)&&f57.counts[name]===value,"Exact saved57 count "+name);
  const supportedThree=new Set(),threeIncomingSurvivors=new Map();
  for(const t of threeOrigins.values()){
    const retained=incomingThree.get(key(t.key)).filter(k=>supportedFive.has(key(k)));
    threeIncomingSurvivors.set(key(t.key),retained);if(retained.length>0)supportedThree.add(key(t.key));
  }
  const removed={q7_endpoint_origins:[],q7_word_contexts:[],q7_empty_queries:[],q5_endpoint_origins:[],q5_word_contexts:[],q5_empty_queries:[],q3_endpoints:[],q3_word_links:[],q3_queries:[],q1_orphan_queries:[],upper_empty_child_edges:[]};
  for(const v of sevenOrigins.values())if(!supportedSeven.has(key(v.origin.key)))removed.q7_endpoint_origins.push({origin:v.origin,support:savedSevenSupport.get(key(v.origin.key)),reason:"NO_COMPATIBLE_ORIGINAL_Q5_OCCURRENCE_IN_THIS_EXACT_CHILD_QUERY"});
  for(const f of fiveOrigins.values())if(!supportedFive.has(key(f.origin.key)))removed.q5_endpoint_origins.push({origin:f.origin,support:savedFiveGlobal.get(key(f.origin.key)),reason:"NO_SUPPORTED_INCOMING_V_CONTEXT_FOR_THIS_ORIGINAL_Q5_OCCURRENCE"});
  function selectMaps(old,field,arrayField,selected){
    positions(old.origin_filter[field],old[arrayField].length,"f7cf "+field);
    positions(old.joint_factor_projection[field],old[arrayField].length,"a50 "+field);
    positions(selected,selected.length,"Immediate88f58 selected "+field);
    ensure(selected.every(i=>i<old[arrayField].length),"Immediate88f58 position bound "+field);
    return {origin_filter:{...old.origin_filter,[field]:selected.map(i=>old.origin_filter[field][i])},
      joint_factor_projection:{...old.joint_factor_projection,[field]:selected.map(i=>old.joint_factor_projection[field][i])},
      factor57_projection:{input_graph:GRAPH.git_blob,[field]:selected.slice()}};
  }

  const output3=new Map(),live3=new Set(),retainedQ1=new Set();
  for(const q of graph.q3_queries){
    const ep=[],supportedWords=new Set();
    q.kept_endpoints.forEach((r,p)=>{
      const tk=key([q.index,q.origin_filter.retained_endpoint_positions[p]]),t=threeOrigins.get(tk),incoming=incomingThree.get(tk);
      ensure(t&&incoming&&incoming.length>0,"Complete current Q3 incoming lower-support records");
      if(supportedThree.has(tk)){ep.push(p);supportedWords.add(key(r[0]));}
      else{
        ensure(incoming.every(f=>!supportedFive.has(key(f))),"Q3 origin removed only after all its exact incoming Q5 origins lose saved57 support");
        removed.q3_endpoints.push({key:t.key,row:r,current_position:p,position_in_a50:t.position_in_a50,historical_census_endpoint_index:t.historical_census_endpoint_index,q1_query:t.q1_query,incoming_q5_original_keys:incoming,compatible_q1_original_positions:inheritedChildren.get(tk).positions,reason:"NO_RETAINED_INCOMING_Q5_ORIGIN_WITH_SAME_Q3_AND_Q1_CONTINUATION"});
      }
    });
    const wp=[],lp=[];
    q.kept_words.forEach((w,p)=>{if(supportedWords.has(key(w)))wp.push(p);});
    q.Q1_links.forEach((l,p)=>{
      if(supportedWords.has(key(l.Q3))){lp.push(p);retainedQ1.add(l.q1_query);}
      else removed.q3_word_links.push({q3_query:q.index,current_link_position:p,link_position_in_a50:q.joint_factor_projection.retained_Q1_link_positions[p],link_position_in_f7cf:q.origin_filter.retained_Q1_link_positions[p],current_word_position:p,word_position_in_a50:q.joint_factor_projection.retained_word_positions[p],word_position_in_f7cf:q.origin_filter.retained_word_positions[p],historical_census_word_index:q.retained_word_indices[p],Q3:l.Q3,q1_query:l.q1_query,reason:"NO_RETAINED_Q3_ORIGIN_FOR_THIS_EXACT_WORD_AND_CHILD"});
    });
    ensure(same(wp,lp),"Q3 word/link projections use identical immediate positions");
    if(ep.length>0)live3.add(q.index);else removed.q3_queries.push({query:q.index,reason:"NO_Q3_ORIGIN_RETAINED_BY_ANY_INCOMING_ORIGINAL_Q5_OCCURRENCE"});
    const next={...q,kept_endpoints:ep.map(p=>q.kept_endpoints[p]),kept_words:wp.map(p=>q.kept_words[p]),Q1_links:lp.map(p=>q.Q1_links[p]),
      retained_endpoint_indices:ep.map(p=>q.retained_endpoint_indices[p]),retained_word_indices:wp.map(p=>q.retained_word_indices[p]),
      origin_filter:{...q.origin_filter,retained_endpoint_positions:ep.map(p=>q.origin_filter.retained_endpoint_positions[p]),retained_word_positions:wp.map(p=>q.origin_filter.retained_word_positions[p]),retained_Q1_link_positions:lp.map(p=>q.origin_filter.retained_Q1_link_positions[p])},
      joint_factor_projection:{...q.joint_factor_projection,retained_endpoint_positions:ep.map(p=>q.joint_factor_projection.retained_endpoint_positions[p]),retained_word_positions:wp.map(p=>q.joint_factor_projection.retained_word_positions[p]),retained_Q1_link_positions:lp.map(p=>q.joint_factor_projection.retained_Q1_link_positions[p])},
      factor57_projection:{input_graph:GRAPH.git_blob,retained_endpoint_positions:ep,retained_word_positions:wp,retained_Q1_link_positions:lp}};
    ensure(same(next.kept_words,next.Q1_links.map(l=>l.Q3)),"Exact projected Q3/Q1 word sequence");output3.set(q.index,next);
  }
  const output1=new Map();
  graph.q1_queries.forEach((q,p)=>{
    if(retainedQ1.has(q.index))output1.set(q.index,q);
    else removed.q1_orphan_queries.push({query:q.index,input_query_position:p,target_word:q.Q3,original_endpoint_positions:q.origin_filter.retained_endpoint_positions,original_word_positions:q.origin_filter.retained_word_positions,endpoint_count:q.kept_endpoints.length,word_count:q.kept_words.length,reason:"ORPHAN_NO_RETAINED_Q3_LINK",global_impossibility_claimed:false});
  });
  const output5=new Map(),live5=new Set(),outputFiveLinkPositions=new Map();
  for(const q of graph.q5_outputs){
    const pos=[],links=[];
    for(const c of fiveContextByQuery.get(q.index).contexts){
      const child=output3.get(c.child.index),own=c.fives.filter(f=>supportedFive.has(key(f.origin.key)));
      ensure(child,"Existing Q5 context has its exact projected Q3 child");
      if(own.length>0){
        ensure(live3.has(c.child.index)&&own.every(f=>f.lower_positions.some(p=>supportedThree.has(key([f.origin.q3_query,p])))),"Own Q5 origins have a SAME retained Q3/Q1 continuation");
        outputFiveLinkPositions.set(key(c.key),links.length);pos.push(c.current_position);
        links.push({...c.link,Q3_count:child.kept_words.length,Q3_endpoint_count:child.kept_endpoints.length});
      }else removed.q5_word_contexts.push({q5_query:q.index,current_link_position:c.current_position,link_position_in_a50:c.position_in_a50,link_position_in_f7cf:c.position_in_f7cf,inherited_original_link_position:c.inherited,Q5:c.link.Q5,q3_query:c.child.index,child_q3_query_retained_elsewhere:live3.has(c.child.index),reason:"NO_OWN_ORIGINAL_Q5_ORIGIN_HAS_ANY_SUPPORTED_INCOMING_V_CONTEXT"});
    }
    const ordered=fiveByQuery.get(q.index).filter(f=>supportedFive.has(key(f.origin.key))).map(f=>f.origin.key[1]),alive=links.length>0;
    ensure(fiveQuerySupport.get(q.index)===alive&&alive===(ordered.length>0),"Q5 projection equals exact saved57 global support");
    if(alive)live5.add(q.index);else if(q.Q5_links.length>0)removed.q5_empty_queries.push({query:q.index,reason:"ALL_OWN_ORIGINAL_Q5_ORIGINS_LOST_INCOMING_V_SUPPORT"});
    const maps=selectMaps(q,"retained_Q5_link_positions","Q5_links",pos);
    output5.set(q.index,{...q,Q5:links.map(l=>l.Q5),Q5_links:links,...maps,
      joint_factor_projection:{...maps.joint_factor_projection,supported_original_census_endpoint_positions:ordered},
      factor57_projection:{...maps.factor57_projection,supported_original_census_endpoint_positions:ordered}});
  }
  const output7=new Map(),live7=new Set(),outputSevenLinkPositions=new Map();
  for(const q of graph.q7_outputs){
    const pos=[],links=[];
    for(const c of sevenContextByQuery.get(q.index).contexts){
      const child=output5.get(c.child.index);ensure(child,"Exact projected V/Q5 child");
      if(c.allow){
        ensure(live5.has(c.child.index)&&c.support.supported_q5_original_positions.every(p=>supportedFive.has(key([c.child.index,p]))),"Each retained V context has its own retained Q5 pair");
        outputSevenLinkPositions.set(key(c.key),links.length);pos.push(c.current_position);links.push({...c.link,Q5_count:child.Q5.length});
      }else removed.q7_word_contexts.push({q7_query:q.index,current_link_position:c.current_position,link_position_in_a50:c.position_in_a50,link_position_in_f7cf:c.position_in_f7cf,inherited_original_link_position:c.inherited,V:c.link.V,Q7:c.link.Q7,q5_query:c.child.index,child_q5_query_retained_elsewhere:live5.has(c.child.index),reason:"NO_SAVED57_PAIR_IN_THIS_EXACT_V_CONTEXT"});
    }
    const ordered=sevenOriginsByQuery.get(q.index).filter(v=>supportedSeven.has(key(v.origin.key))).map(v=>v.origin.key[1]),alive=links.length>0;
    ensure(sevenQuerySupport.get(q.index)===alive&&alive===(ordered.length>0),"Q7 projection equals exact contextual saved57 support");
    if(alive)live7.add(q.index);else if(q.V_links.length>0)removed.q7_empty_queries.push({query:q.index,reason:"ALL_OWN_V_CONTEXTS_HAVE_EMPTY_SAVED57_PAIR_SUPPORT"});
    const maps=selectMaps(q,"retained_V_link_positions","V_links",pos);
    output7.set(q.index,{...q,V:links.map(l=>l.V),V_links:links,...maps,
      factor57_projection:{...maps.factor57_projection,supported_original_Root15_endpoint_positions:ordered}});
  }

  const output9=new Map(),live9=new Set();
  for(const q of graph.q9_outputs){
    ensure(Array.isArray(q.Z),"Q9 Z edges");const pos=[],links=[];
    q.Z.forEach((l,p)=>{
      const old=Q7.get(l.q7_query),child=output7.get(l.q7_query);
      ensure(old&&child&&same(old.Z,l.Z)&&l.V_count===old.V.length,"SAME Z and exact original V count");
      if(live7.has(l.q7_query)){pos.push(p);links.push({...l,V_count:child.V.length});}
      else removed.upper_empty_child_edges.push({kind:"Q9_Q7",parent:q.index,current_position:p,position_in_a50:q.joint_factor_projection.retained_Z_positions[p],position_in_f7cf:q.origin_filter.retained_Z_positions[p],child:l.q7_query});
    });
    if(links.length>0)live9.add(q.index);
    output9.set(q.index,{...q,Z:links,...selectMaps(q,"retained_Z_positions","Z",pos)});
  }
  const outputB=new Map(),liveB=new Set();
  for(const q of graph.queries){
    ensure(Array.isArray(q.C),"B C edges");const cp=[],cs=[];
    q.C.forEach((c,ci)=>{
      ensure(Array.isArray(c.D),"C D edges");const dp=[],ds=[];
      c.D.forEach((d,di)=>{
        const old=Q9.get(d.q9_query),child=output9.get(d.q9_query);
        ensure(old&&child&&same(old.D,d.D)&&same(old.Z,d.Z)&&d.Z_count===old.Z.length,"Complete canonical input D/Z cache");
        if(live9.has(d.q9_query)){dp.push(di);ds.push({...d,Z:child.Z,Z_count:child.Z.length});}
        else removed.upper_empty_child_edges.push({kind:"B_Q9",parent:q.index,current_c_position:ci,c_position_in_a50:q.joint_factor_projection.retained_C_positions[ci],c_position_in_f7cf:q.origin_filter.retained_C_positions[ci],current_d_position:di,d_position_in_a50:c.joint_factor_projection.retained_D_positions[di],d_position_in_f7cf:c.origin_filter.retained_D_positions[di],child:d.q9_query});
      });
      if(ds.length>0){cp.push(ci);cs.push({...c,D:ds,...selectMaps(c,"retained_D_positions","D",dp)});}
    });
    if(cs.length>0)liveB.add(q.index);
    outputB.set(q.index,{...q,C:cs,...selectMaps(q,"retained_C_positions","C",cp)});
  }
  ensure(Array.isArray(graph.extended),"Complete extended root records");
  const extended=[];
  graph.extended.forEach((s,si)=>{
    ensure(Array.isArray(s.choices)&&s.origin_filter&&nat(s.origin_filter.source_extended_position)&&s.joint_factor_projection&&nat(s.joint_factor_projection.input_extended_position),"Distinct original and a50 extended root positions");
    const ep=[],choices=[];
    s.choices.forEach((e,ei)=>{
      ensure(Array.isArray(e.B),"E B edges");const bp=[],bs=[];
      e.B.forEach((b,bi)=>{
        const old=B.get(b.query_index),child=outputB.get(b.query_index);
        ensure(old&&child&&same(old.B,b.B)&&b.C_count===old.C.length,"SAME original root B and exact C count");
        if(liveB.has(b.query_index)){bp.push(bi);bs.push({...b,C_count:child.C.length});}
        else removed.upper_empty_child_edges.push({kind:"ROOT_B",current_s_position:si,s_position_in_a50:s.joint_factor_projection.input_extended_position,s_position_in_f7cf:s.origin_filter.source_extended_position,current_e_position:ei,e_position_in_a50:s.joint_factor_projection.retained_choice_positions[ei],e_position_in_f7cf:s.origin_filter.retained_choice_positions[ei],current_b_position:bi,b_position_in_a50:e.joint_factor_projection.retained_B_positions[bi],b_position_in_f7cf:e.origin_filter.retained_B_positions[bi],child:b.query_index});
      });
      if(bs.length>0){ep.push(ei);choices.push({...e,B:bs,...selectMaps(e,"retained_B_positions","B",bp)});}
    });
    if(choices.length>0){
      const maps=selectMaps(s,"retained_choice_positions","choices",ep);
      extended.push({...s,choices,...maps,factor57_projection:{...maps.factor57_projection,input_extended_position:si}});
    }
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
  for(const kind of Object.keys(live))ensure(reachable[kind].size===live[kind].size&&[...live[kind]].every(x=>reachable[kind].has(x)),"Exact extended-root reachability "+kind);
  for(const q of tables.q1_queries)ensure(q===Q1.get(q.index),"Retained Q1 query contents remain literal");
  for(const q of tables.q3_queries){
    const old=Q3.get(q.index),p=q.factor57_projection;
    q.kept_endpoints.forEach((r,i)=>ensure(r===old.kept_endpoints[p.retained_endpoint_positions[i]]&&
      q.origin_filter.retained_endpoint_positions[i]===old.origin_filter.retained_endpoint_positions[p.retained_endpoint_positions[i]]&&
      q.joint_factor_projection.retained_endpoint_positions[i]===old.joint_factor_projection.retained_endpoint_positions[p.retained_endpoint_positions[i]]&&
      q.retained_endpoint_indices[i]===old.retained_endpoint_indices[p.retained_endpoint_positions[i]]&&
      supportedThree.has(key([q.index,q.origin_filter.retained_endpoint_positions[i]])),"Literal Q3 row, f7cf/a50/immediate positions and historical census index"));
    q.kept_words.forEach((w,i)=>ensure(w===old.kept_words[p.retained_word_positions[i]]&&
      q.origin_filter.retained_word_positions[i]===old.origin_filter.retained_word_positions[p.retained_word_positions[i]]&&
      q.joint_factor_projection.retained_word_positions[i]===old.joint_factor_projection.retained_word_positions[p.retained_word_positions[i]]&&
      q.retained_word_indices[i]===old.retained_word_indices[p.retained_word_positions[i]],"Literal Q3 word and all separate position domains"));
    q.Q1_links.forEach((l,i)=>ensure(l===old.Q1_links[p.retained_Q1_link_positions[i]]&&
      q.origin_filter.retained_Q1_link_positions[i]===old.origin_filter.retained_Q1_link_positions[p.retained_Q1_link_positions[i]]&&
      q.joint_factor_projection.retained_Q1_link_positions[i]===old.joint_factor_projection.retained_Q1_link_positions[p.retained_Q1_link_positions[i]],"Literal retained Q1 link and composed positions"));
  }
  const retainedSeven=[],retainedFive=[],retainedThree=[];
  for(const v of sevenOrigins.values())if(supportedSeven.has(key(v.origin.key))){
    const c=v.context,p=outputSevenLinkPositions.get(key(c.key)),s=savedSevenSupport.get(key(v.origin.key));
    ensure(nat(p)&&live7.has(c.query)&&same(output7.get(c.query).V_links[p].V,v.origin.row[0])&&s.compatible_q5_original_positions.some(fp=>supportedFive.has(key([v.origin.q5_query,fp]))),"Every retained original V occurrence belongs to its exact supported context");
    retainedSeven.push({key:v.origin.key,row:v.origin.row,target_Z:v.origin.target_Z,q5_query:v.origin.q5_query,
      original_kept_word_position:v.origin.original_kept_word_position,shifted_source_endpoint:v.origin.shifted_source_endpoint,
      input_link_position:c.current_position,output_link_position:p,position_in_a50:c.position_in_a50,position_in_f7cf:c.position_in_f7cf,inherited_original_link_position:c.inherited});
  }
  for(const f of fiveOrigins.values())if(supportedFive.has(key(f.origin.key))){
    const c=f.context,p=outputFiveLinkPositions.get(key(c.key)),g=savedFiveGlobal.get(key(f.origin.key));
    ensure(nat(p)&&live5.has(c.query)&&same(output5.get(c.query).Q5_links[p].Q5,f.origin.row[0])&&g.supported_contexts.length>0&&f.lower_positions.every(tp=>supportedThree.has(key([f.origin.q3_query,tp]))),"Every retained original Q5 occurrence has its exact V and SAME-Q3 continuations");
    retainedFive.push({key:f.origin.key,row:f.origin.row,q7_input:f.origin.q7_input,q3_query:f.origin.q3_query,
      input_link_position:c.current_position,output_link_position:p,position_in_a50:c.position_in_a50,position_in_f7cf:c.position_in_f7cf,inherited_original_link_position:c.inherited,
      lower_joint_supported_q3_original_positions:f.lower_positions});
  }
  for(const t of threeOrigins.values())if(supportedThree.has(key(t.key))){
    const ch=inheritedChildren.get(key(t.key));
    retainedThree.push({key:t.key,incoming_q5_original_keys:threeIncomingSurvivors.get(key(t.key)),q1_query:ch.q1_query,compatible_q1_original_positions:ch.positions});
  }
  for(const q of tables.queries)for(const c of q.C)for(const d of c.D)ensure(d.Z===output9.get(d.q9_query).Z&&d.Z_count===d.Z.length,"Canonical and cached Z arrays synchronized");

  const sets={E:new Set(),C:new Set(),D:new Set(),V:new Set(),Q5:new Set(),Q3:new Set(),Q1:new Set(),EP1:new Set()};
  ensure(graph.after&&graph.after.S_by_fourth&&graph.after.retained_association_edges,"Complete input count schema");
  const fourth=Object.fromEntries(Object.keys(graph.after.S_by_fourth).map(k=>[k,0]));
  const edges={S_E:0,S_E_B:0,B_C:0,C_D:0,D_Z_in_B_context:0,Z_V:0,Q7_Q5:0};
  for(const s of extended){
    ensure(Object.prototype.hasOwnProperty.call(fourth,s.S[3]),"No new root class");fourth[s.S[3]]++;
    for(const e of s.choices){sets.E.add(key(e.E));edges.S_E++;edges.S_E_B+=e.B.length;}
  }
  for(const q of tables.queries)for(const c of q.C){
    sets.C.add(key(c.C));edges.B_C++;edges.C_D+=c.D.length;
    for(const d of c.D){sets.D.add(key(d.D));edges.D_Z_in_B_context+=d.Z.length;}
  }
  for(const q of tables.q7_outputs){edges.Z_V+=q.V_links.length;for(const l of q.V_links)sets.V.add(key(l.V));}
  for(const q of tables.q5_outputs){edges.Q7_Q5+=q.Q5_links.length;for(const l of q.Q5_links)sets.Q5.add(key(l.Q5));}
  for(const q of tables.q3_queries)for(const w of q.kept_words)sets.Q3.add(key(w));
  for(const q of tables.q1_queries){for(const w of q.kept_words)sets.Q1.add(key(w));for(const r of q.kept_endpoints)sets.EP1.add(key(r));}
  function frontier(name,set){
    ensure(Array.isArray(graph[name]),"Complete input frontier "+name);
    const xs=graph[name].filter(x=>set.has(key(x)));ensure(xs.length===set.size,"Exact ordered retained frontier "+name);return xs;
  }
  const frontiers={unique_V:frontier("unique_V",sets.V),unique_Q5:frontier("unique_Q5",sets.Q5),unique_Q3:frontier("unique_Q3",sets.Q3),unique_Q1:frontier("unique_Q1",sets.Q1),unique_Q1_endpoint_rows:frontier("unique_Q1_endpoint_rows",sets.EP1)};
  const after={S:extended.length,S_by_fourth:fourth,E:sets.E.size,B:liveB.size,C:sets.C.size,D:sets.D.size,Z:live7.size,V:sets.V.size,Q5:sets.Q5.size,Q3:sets.Q3.size,Q1:sets.Q1.size,Q5_queries:live5.size,Q3_queries:live3.size,Q1_queries:retainedQ1.size,Q1_nonempty_queries:retainedQ1.size,
    Q3_word_occurrences:tables.q3_queries.reduce((n,q)=>n+q.kept_words.length,0),Q3_endpoint_occurrences:tables.q3_queries.reduce((n,q)=>n+q.kept_endpoints.length,0),
    Q1_word_occurrences:tables.q1_queries.reduce((n,q)=>n+q.kept_words.length,0),Q1_endpoint_occurrences:tables.q1_queries.reduce((n,q)=>n+q.kept_endpoints.length,0),unique_Q1_endpoint_rows:sets.EP1.size,retained_association_edges:edges};
  const delta={};
  for(const[name,before]of Object.entries(graph.after))if(typeof before==="number"){
    ensure(nat(before)&&nat(after[name])&&after[name]<=before,"Monotone retained count "+name);delta[name]={before,after:after[name],removed:before-after[name]};
  }
  for(const[name,count]of Object.entries(edges))ensure(nat(graph.after.retained_association_edges[name])&&count<=graph.after.retained_association_edges[name],"Monotone edge count "+name);
  for(const[name,count]of Object.entries(fourth))ensure(nat(graph.after.S_by_fourth[name])&&count<=graph.after.S_by_fourth[name],"Monotone root class "+name);
  ensure(after.Q3_endpoint_occurrences===supportedThree.size&&delta.Q3_endpoint_occurrences.removed===removed.q3_endpoints.length,"Every Q3 occurrence deletion accounted for");
  ensure(delta.Q3_queries.removed===removed.q3_queries.length&&delta.Q5_queries.removed===removed.q5_empty_queries.length&&delta.Z.removed===removed.q7_empty_queries.length,"Every newly empty Q3/Q5/Q7 query accounted for");
  ensure(delta.Q1_queries.removed===removed.q1_orphan_queries.length&&delta.Q1_endpoint_occurrences.removed===removed.q1_orphan_queries.reduce((n,q)=>n+q.endpoint_count,0)&&delta.Q1_word_occurrences.removed===removed.q1_orphan_queries.reduce((n,q)=>n+q.word_count,0),"Q1 deletion only through whole true-orphan queries");
  ensure(live5.size===supportedFiveQueries&&live7.size===supportedSevenQueries&&retainedSeven.length===supportedSeven.size&&retainedFive.length===supportedFive.size&&retainedThree.length===supportedThree.size,"Exact origin registries and saved query support");
  ensure(removed.q7_endpoint_origins.length===sevenOrigins.size-supportedSeven.size&&removed.q5_endpoint_origins.length===fiveOrigins.size-supportedFive.size&&removed.q7_word_contexts.length===sevenContexts.size-supportedSevenLinks,"Every direct saved57 deletion accounted for");
  for(const name of ["queries","q9_outputs","q7_outputs","q5_outputs"])ensure(tables[name].length===graph[name].length&&tables[name].every((q,i)=>q.index===graph[name][i].index),"Original primary slots "+name);
  const positionMaps={q3_queries:[],q1_queries:[],extended:[]};
  graph.q3_queries.forEach((q,p)=>{if(live3.has(q.index))positionMaps.q3_queries.push({query:q.index,input_query_position:p,output_query_position:positionMaps.q3_queries.length});});
  graph.q1_queries.forEach((q,p)=>{if(retainedQ1.has(q.index))positionMaps.q1_queries.push({query:q.index,input_query_position:p,output_query_position:positionMaps.q1_queries.length,all_query_contents_unchanged:true});});
  extended.forEach((s,p)=>positionMaps.extended.push({input_position:s.factor57_projection.input_extended_position,output_position:p,position_in_a50:s.joint_factor_projection.input_extended_position,position_in_f7cf:s.origin_filter.source_extended_position}));
  const dataFields=new Set([...Object.keys(tables),...Object.keys(frontiers)]),predecessorMetadata={};
  for(const[name,value]of Object.entries(graph))if(!dataFields.has(name))predecessorMetadata[name]=value;
  return {
    schema:"p196-q7-q5-q3-q1-saved-factor-graph-projection/v1",status:"COMPUTATIONAL_NECESSARY_GRAPH_WITH_REQUIRED_THREE_FACTORS",common_cut:CUT,
    source_graph:GRAPH,base_graph:BASE,origin_coordinate_graph:ORIGINAL,input_identities:inputIds,frozen_invocation:binding,
    factor_constraint_companions:{
      existing_one_three:{identity:MATRIX13,complete_unmodified:true,required:true,pair_key_columns:m13.pair_key_columns},
      existing_three_five_one:{identity:FACTOR35,complete_unmodified:true,required:true,new35_pair_key_columns:f35.new35_pair_key_columns,joint_path_key_columns:f35.joint_path_key_columns},
      new_five_seven:{identity:FACTOR57,complete_unmodified:true,required:true,pair_key_columns:f57.pair_key_columns,contextual_q5_key_columns:f57.contextual_q5_key_columns},
      input_graph:{identity:GRAPH,complete_unmodified:true,required_for_history_and_lossless_deletion_reconstruction:true},
      original_annotations:{five:FIVE,seven:SEVEN,link_custody:LINKS,required_for_original_coordinate_interpretation:true},
      path_rule:"A permitted full path uses the identical original V, Q5, Q3 and Q1 occurrences in saved57(V,Q5), saved35(Q5,Q3), and saved13(Q3,Q1). Projected marginal graph membership is insufficient.",
      contextual_rejection_is_not_global:true,cross_level_endpoint_equality_added:false,
      embedding:"All three complete immutable factor blobs remain mandatory separate companions. This projection neither replaces nor weakens any original factor."
    },
    predecessor_metadata:predecessorMetadata,before:graph.after,after,delta,...tables,...frontiers,
    retained_q7_origin_records:retainedSeven,retained_q5_origin_records:retainedFive,retained_q3_origin_support:retainedThree,
    origin_record_custody:{
      seven:"key selects the complete unchanged q7_origins record in saved57; row, target, shifted endpoint and original word position are copied literally. Explicit input/output/a50/f7cf links stay separate.",
      five:"key selects the complete unchanged q5_factors record in saved57; row, target, child and lower positions are copied literally. Arithmetic seam inspection remains in that mandatory full companion and is not recomputed or duplicated.",
      three:"key selects the original f7cf endpoint. incoming_q5_original_keys is the surviving saved35/57 support union; compatible_q1_original_positions remains the exact same saved13 child list.",
      no_multiplicity_collapse:true
    },
    factor_coverage:{saved57_counts:factor57Counts,saved13_current_pair_domain:expected13,saved35_current_pair_domain:expected35,saved57_contextual_q5_records:contextCursor,retained_q3_original_occurrences:supportedThree.size},
    removed,position_maps:positionMaps,
    index_layout:{
      primary_query_arrays:"Original B/Q9/Q7/Q5 slots and IDs remain fixed, including empty slots.",
      sparse_query_arrays:"Q3/Q1 original IDs are not renumbered. position_maps records immediate88f58/output array positions; predecessor_metadata retains all earlier array maps.",
      original_origin_positions:"origin_filter coordinates remain composed to f7cf.",
      a50_positions:"joint_factor_projection position arrays are composed through the new selection and continue to address a50. Its historical input_extended_position stays a50.",
      immediate_positions:"factor57_projection position arrays address immediate88f58 records. Its input_extended_position is a separate88f58 coordinate.",
      q5_annotations:"supported_original_census_endpoint_positions selects d022 queries[index].kept_endpoints in original occurrence order.",
      q7_annotations:"supported_original_Root15_endpoint_positions selects0b17 queries[index].kept_endpoints in original occurrence order; no four-bit expansion is fabricated.",
      historical_Q3_positions:"retained_endpoint_indices and retained_word_indices preserve their separate older census coordinates.",
      Q1:"Every field, endpoint triple, original image port, ordering and multiplicity inside each retained query stays literal; only true-orphan whole queries are removed.",
      upper_fields:"Historical raw counts, roots, epochs and unrelated data stay literal. after and live child-count fields describe the new projection.",
      companions:"All saved pair decisions, including rejected and projected-away origins, remain in the complete required companions."
    },
    checks:{exact_all_input_bytes:true,frozen_root_invocation_scope:true,complete_saved57_pair_domain:true,complete_current_saved35_domain:true,complete_current_saved13_domain:true,
      saved_support_arrays_match_saved_booleans:true,no_scalar_predicate_recomputation:true,exact_same_q5_and_q3_occurrences:true,
      V_link_requires_its_own_saved57_pair:true,Q5_origin_support_unions_only_its_exact_incoming_V_contexts:true,
      Q3_origin_support_unions_only_its_exact_retained_incoming_Q5_origins:true,
      literal_retained_Q1_queries:true,true_orphan_Q1_removal_only:true,
      original_endpoint_rows_order_and_multiplicity_preserved:true,original_a50_immediate_and_historical_positions_distinct:true,
      only_truly_empty_child_queries_propagate_upward:true,primary_slots_preserved:true,root_reachability_exact:true,canonical_cached_Z_synchronized:true,
      ordered_frontiers_and_monotone_counts:true,all_three_full_companions_required:true,full_path_Cartesian_product_materialized:false},
    actions:{new_projection_invocations:1,saved57_boolean_pair_reads:pairCursor,saved35_current_boolean_pair_reads:decisions35.size,saved13_current_boolean_pair_reads:decisions13.size,
      old_transform_invocations:0,old_projection_invocations:0,factor_adapter_invocations:0,scalar_predicate_evaluations:0,inverse_queries:0,terminal_checker_evaluations:0,census_queries:0,lean_invocations:0,native_actions:0,original_endpoint_calls:0,intake_invocations:0,ref_mutations:0},
    qualification:"This source performs only a necessary graph projection of already saved Boolean factors when Root invokes it. No inverse, terminal checker, scalar predicate, earlier transform or adapter is executed. Complete factor companions remain compulsory. Surviving marginal rows do not establish a globally compatible carry witness, a physical orbit, or a Lean finite-coverage certificate. Q1 orphan removal is reachability bookkeeping, not a global impossibility claim."
  };
}
