function projectSavedUpperContextFactors(input, hash) {
  "use strict";
  // Reads saved Boolean relations only. No scalar, inverse, checker, factor or old projector is invoked.
  const PIN = {"graph":{"git_blob":"64710d8e0d0ade1338c01d0b335482d0253eb2a0","bytes":10666468,"sha256":"17203311f01aefba1df2669a230f2e8d7ad1dd2ace26efcaec0136d4ef01fce5"},"graph_transport":{"git_blob":"40791f76999390655fce2b49dd69a41cac35b397","bytes":4003,"sha256":"8d2fbe7670b739fbe9e65b15bb3bba030fae26f60549b3b08671eb875018d997"},"saved13":{"git_blob":"e07d64a18466629e001bacd9f2c553e9c4aa1724","bytes":7615372,"sha256":"17a393e4002048fef89d2f123c9584fe0282e06876b84bd9c7f5aef9b66f9168"},"saved35":{"git_blob":"36f7ab67fd7dee6e73a29d9d7453d5265df0fb71","bytes":5564659,"sha256":"0d56a81f6c486b2ae0d26f306b7fe0c0a69c2bad5206f2b7de4eff1cc71bdc88"},"saved57":{"git_blob":"7ee7dfa2108c5dcf7e3cf414ec59c930cca8d011","bytes":6547284,"sha256":"6a20ea46b387a88a7a6cf82c7c8be8448da00cd6a699876ab0e0f877f4aebe61"},"base_graph":{"git_blob":"a50bba1cafdbda80422e7e3fa462730ea1e62128","bytes":4976322,"sha256":"351e68ef8b14fc08389eb169ab68e4ec5b344774859f515a2871a3af8ee94a0d"},"origin_graph":{"git_blob":"f7cfb5c0ebb068c1f184187fe02ab12659c104a9","bytes":6247286,"sha256":"ebbdc48d3eb6cdfe4fc6354a5d787eba1f5bae66d95f3f6ec851fbf497031ae7"},"original_q5":{"git_blob":"d022e10deb1ed6e7ab00fa29111429f82e5dde5f","bytes":485205,"sha256":"e410744ebaf6df4773864611557e3bb60c9549d06c9254f62ba90aa43678bf5f"},"original_q7":{"git_blob":"0b17cdae322f1d052c36d0787b0a6a629e5898ce","bytes":1125547,"sha256":"de48018a0bf20584048260f5b60b31ea7c4951a0e56ccd210dd3628795578286"},"upper_authority":{"bytes":92819,"sha256":"713caf6876d89de7959b2a1ccbe4e1c0afcb13ed00db458e0a0335d4627c2c63","git_blob":"b90cdc72aad642d92af02c98bf4ec3ffd7f121f4"},"q9_chunks":[{"bytes":116901,"sha256":"8980f4067785b71c2138bf7d75ce3ed1bea887766b6f861dcbd64d2b78ab7a40","git_blob":"bd76b7787c50b4afd8bd5df5e154b02bf7d5df0e"},{"bytes":195405,"sha256":"09267108a51992fee910aac2cbc3f1ca88e58c51edb1437b5a74ff639b8cbf32","git_blob":"14a613fa3ac6184e732d826f1bec3c3b0c8ef6a9"},{"bytes":120475,"sha256":"fe2eabb0eae4be43d530c6b6b10c25c0d223ef0998d5920e6e4362df699862a3","git_blob":"fd79791d1cc89807b9b1f7617c66336b79b98dc9"},{"bytes":123194,"sha256":"1157f25e546869f5623f9ac28e8df176a104a2404d2e39643c6279de4a39d373","git_blob":"ac30e90cd1e50cd67b208a0da4ef1135c3aeb868"}],"q11":{"bytes":466664,"sha256":"c1433b8ffb7e7467d257a35a02d9b7b1ce322e4cc950bdbed321f0772e1bcea4","git_blob":"608b9b58cf05daf6f2361d9cb9a6d0b868c71001"},"q13":{"bytes":546640,"sha256":"d3fb5e17886fec0a81bca5c583c57bd46211fee407f0a1c610470eab33bdbcfd","git_blob":"2be4eb4a92557d4907e1a6da5aae5fa7464ea3b0"},"upper_factor_program":{"bytes":46390,"sha256":"d1e3290107ba33d6c26884e1781905f5e6e62966cc9711dac6eebdff72f11457","git_blob":"55b9e93b2750c8f9b4bfeb155b13bc41b3a458d0"},"structural_reference":{"bytes":57788,"sha256":"c839ad2f2b1ce243618e0771c753137d70435337ca936e61ad2461f352be1e02","git_blob":"3e239a1cc30ed91a4b797e771fb7a95cf5faf195"},"hash_helper":{"git_blob":"b4eaf7d0fd241226ca92b27f7f3c171f12177516","bytes":3323,"sha256":"b1979d52d536d22175fb096332410726b06d6014e34552c25c7312ceeaa87916"},"previous_graph":{"git_blob":"88f58ebbd6aa6a44a540526a03151a81239035b1","bytes":5907478,"sha256":"d60f22c91b20fbda662b0e37dffc2491c820da6ba7040f2824c38330bd9ac5bf"},"upper_result":{"git_blob":"107a0cb2b10689d21a830d5e3b2a5fff59804ab1","bytes":52611359,"sha256":"4f80caaf7e3522b590ebf590f3e3e7874829168c3308d42c25df180ac33f01f4"},"upper_result_transport":{"git_blob":"05ffdb41b7028ad907d81beb2d9c68495bb1c6fe","bytes":15479,"sha256":"c85094ae179439f4538c2b4a5c2348c6a6b2d8e14fdff1223bd1bae5203914e3"},"upper_result_whole_blob_created":false};
  const CUT=10;
  const ensure=(ok,label)=>{if(!ok)throw Error(label);};
  const nat=x=>Number.isSafeInteger(x)&&x>=0,bit=x=>x===0||x===1;
  const key=x=>JSON.stringify(x),same=(a,b)=>{
    if(a===null||b===null)return a===null&&b===null;
    if(typeof a!==typeof b)return false;
    if(typeof a==="string"||typeof a==="boolean")return a===b;
    if(typeof a==="number")return Number.isFinite(a)&&Number.isFinite(b)&&a===b;
    if(typeof a!=="object")return false;
    const aa=Array.isArray(a),ba=Array.isArray(b);
    if(aa!==ba)return false;
    if(aa){
      if(a.length!==b.length)return false;
      for(let i=0;i<a.length;i++)if(!same(a[i],b[i]))return false;
      return true;
    }
    const ak=Object.keys(a),bk=Object.keys(b);
    if(ak.length!==bk.length)return false;
    for(const k of ak)if(!Object.prototype.hasOwnProperty.call(b,k)||!same(a[k],b[k]))return false;
    return true;
  };
  const sameId=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  function idShape(x,label){ensure(x&&/^[0-9a-f]{40}$/.test(x.git_blob)&&nat(x.bytes)&&/^[0-9a-f]{64}$/.test(x.sha256),label);}
  function exactText(t,id,label){ensure(typeof t==="string",label+" full text");const got=hash.id(t);ensure(sameId(got,id),label+" exact identity");return got;}
  function word(w,label,n=CUT){ensure(Array.isArray(w)&&w.length===n&&w.every(x=>nat(x)&&x<=18),label+" bounded word");}
  function row(r,label){ensure(Array.isArray(r)&&r.length===3&&bit(r[1])&&bit(r[2]),label+" original endpoint triple");word(r[0],label);}
  function positions(xs,n,label){ensure(Array.isArray(xs)&&xs.length===n&&xs.every(nat),label+" complete positions");for(let i=1;i<xs.length;i++)ensure(xs[i-1]<xs[i],label+" original order");}
  function keyList(xs,label,width=2){ensure(Array.isArray(xs),label+" array");const out=new Set();for(const x of xs){ensure(Array.isArray(x)&&x.length===width&&x.every(nat)&&!out.has(key(x)),label+" unique original key");out.add(key(x));}return out;}
  function equalKeys(a,b,label){const x=keyList(a,label+" left"),y=keyList(b,label+" right");ensure(x.size===y.size&&[...x].every(k=>y.has(k)),label);}
  function keyed(xs,field,label){ensure(Array.isArray(xs),label+" records");const out=new Map();for(const x of xs){const k=x&&x[field];ensure(Array.isArray(k)&&k.length===2&&k.every(nat)&&!out.has(key(k)),label+" exact original key");out.set(key(k),x);}return out;}
  function primary(xs,label){ensure(Array.isArray(xs),label+" slots");const out=new Map();xs.forEach((q,i)=>{ensure(q&&q.index===i,label+" fixed original index");out.set(i,q);});return out;}
  function sparse(xs,label){ensure(Array.isArray(xs),label+" sparse slots");const out=new Map();for(const q of xs){ensure(q&&nat(q.index)&&!out.has(q.index),label+" original sparse index");out.set(q.index,q);}return out;}
  function maps(old,field,n,label){
    for(const owner of ["origin_filter","joint_factor_projection","factor57_projection"]){ensure(old&&old[owner],label+" "+owner);positions(old[owner][field],n,label+" "+owner);}
    ensure(old.factor57_projection.input_graph===PIN.previous_graph.git_blob,label+" exact88f58 predecessor");
    return {in_graph64710:Array.from({length:n},(_,i)=>i),in_graph88f58:old.factor57_projection[field],in_grapha50:old.joint_factor_projection[field],in_graphf7cf:old.origin_filter[field]};
  }
  function at(m,i){return {in_graph64710:i,in_graph88f58:m.in_graph88f58[i],in_grapha50:m.in_grapha50[i],in_graphf7cf:m.in_graphf7cf[i]};}
  function selectMaps(old,selections){
    const out={origin_filter:{...old.origin_filter},joint_factor_projection:{...old.joint_factor_projection},factor57_projection:{...old.factor57_projection},upper_factor_projection:{input_graph:PIN.graph.git_blob}};
    for(const [field,arrayField,selected] of selections){
      const m=maps(old,field,old[arrayField].length,arrayField);positions(selected,selected.length,"Selected64710 "+field);
      ensure(selected.every(p=>p<old[arrayField].length),"Selected position bound "+field);
      out.origin_filter[field]=selected.map(p=>m.in_graphf7cf[p]);out.joint_factor_projection[field]=selected.map(p=>m.in_grapha50[p]);
      out.factor57_projection[field]=selected.map(p=>m.in_graph88f58[p]);out.upper_factor_projection[field]=selected.slice();
    }return out;
  }
  ensure(input&&hash&&typeof hash.id==="function","Exact input texts and pinned hash.id required");
  ensure(typeof input.binding_text==="string","Frozen Root binding required");
  const binding=JSON.parse(input.binding_text),program=hash.id(projectSavedUpperContextFactors.toString());
  ensure(binding.schema==="p196-saved-upper-context-graph-projection-invocation/v1"&&binding.status==="FROZEN_ROOT_INVOCATION"&&binding.common_cut===CUT,"Frozen reviewed Root invocation only");
  ensure(sameId(binding.program,program),"Exact projector program");
  for(const f of ["graph","graph_transport","upper_result","upper_result_transport","upper_factor_program","saved13","saved35","saved57","base_graph","origin_graph","structural_reference","hash_helper"])ensure(sameId(binding[f],PIN[f]),"Frozen binding "+f);
  ensure(binding.graph_whole_blob_created===false&&binding.upper_result_whole_blob_created===false,"No fictitious whole input blobs");
  idShape(binding.projector_independent_peer,"Completed projector peer required");
  const inputIds={binding_text:hash.id(input.binding_text),graph_text:exactText(input.graph_text,PIN.graph,"Input64710 graph"),upper_factor_text:exactText(input.upper_factor_text,PIN.upper_result,"Complete upper factors")};
  const graph=JSON.parse(input.graph_text),upper=JSON.parse(input.upper_factor_text);
  ensure(graph.schema==="p196-q7-q5-q3-q1-saved-factor-graph-projection/v1"&&graph.status==="COMPUTATIONAL_NECESSARY_GRAPH_WITH_REQUIRED_THREE_FACTORS"&&graph.common_cut===CUT,"Predecessor graph version");
  ensure(upper.schema==="p196-v-q9-q11-q13-original-occurrence-factors/v1"&&upper.status==="COMPUTATIONAL_NECESSARY_RELATIONS_WITH_COMPLETE_SIX_FACTOR_COMPANIONS"&&upper.common_cut===CUT,"Complete upper factor version");
  ensure(sameId(upper.input_graph,PIN.graph)&&sameId(upper.input_identities.graph_text,PIN.graph)&&sameId(upper.frozen_invocation.program,PIN.upper_factor_program),"Saved result binds exact graph and factor program");
  ensure(sameId(graph.base_graph,PIN.base_graph)&&sameId(graph.origin_coordinate_graph,PIN.origin_graph)&&sameId(upper.base_graph,PIN.base_graph)&&sameId(upper.origin_coordinate_graph,PIN.origin_graph),"Original coordinate domains");
  for(const [oldField,newField,pin] of [["existing_one_three","saved_one_three",PIN.saved13],["existing_three_five_one","saved_three_five",PIN.saved35],["new_five_seven","saved_five_v",PIN.saved57]]){
    const a=graph.factor_constraint_companions[oldField],b=upper.required_companions[newField];
    ensure(a&&b&&a.required===true&&b.required===true&&a.complete_unmodified===true&&b.complete_unmodified===true&&sameId(a.identity,pin)&&sameId(b.identity,pin),"Unchanged lower factor "+oldField);
  }
  ensure(upper.required_companions.input_graph.required===true&&upper.required_companions.input_graph.complete_unmodified===true&&sameId(upper.required_companions.input_graph.identity,PIN.graph),"Full input graph companion");
  ensure(sameId(upper.input_identities.matrix13_text,PIN.saved13)&&sameId(upper.input_identities.factor35_text,PIN.saved35)&&sameId(upper.input_identities.factor57_text,PIN.saved57),"Lower relations already validated by fixed upper pass");
  ensure(same(upper.pair79_key_columns,["original_Q7_query","original_Root15_kept_endpoints_position","original_Q9_query","original_Q9_kept_endpoints_position","allow"]),"Exact79 original key columns");
  ensure(same(upper.pair911_key_columns,["original_Q9_query","original_Q9_kept_endpoints_position","original_Q11_query","original_Q11_raw_ordinal","allow"]),"Exact911 original key columns");
  ensure(same(upper.pair1113_key_columns,["original_Q11_query","original_Q11_raw_ordinal","original_Q13_query","original_Q13_raw_ordinal","allow"]),"Exact1113 original key columns");
  const B=primary(graph.queries,"B"),Q9=primary(graph.q9_outputs,"Q9"),Q7=primary(graph.q7_outputs,"Q7"),Q5=primary(graph.q5_outputs,"Q5"),Q3=sparse(graph.q3_queries,"Q3"),Q1=sparse(graph.q1_queries,"Q1");
  const vGraph=keyed(graph.retained_q7_origin_records,"key","Input V"),fGraph=keyed(graph.retained_q5_origin_records,"key","Input Q5"),tGraph=keyed(graph.retained_q3_origin_support,"key","Input Q3 support");
  const vUpper=keyed(upper.original_v_origins,"key","Saved V"),nUpper=keyed(upper.original_q9_origins,"key","Q9 kept positions"),eUpper=keyed(upper.original_q11_origins,"key","Q11 raw ordinals"),cUpper=keyed(upper.original_q13_origins,"key","Q13 raw ordinals");
  equalKeys([...vGraph.values()].map(x=>x.key),[...vUpper.values()].map(x=>x.key),"Complete input V domain");
  for(const v of vGraph.values()){row(v.row,"V");ensure(same(vUpper.get(key(v.key)),v),"Literal complete V origin");}
  for(const n of nUpper.values()){row(n.row,"Q9");ensure(n.original_kept_position===n.key[1]&&n.original_raw_ordinal===null,"Distinct Q9 kept coordinate");}
  for(const e of eUpper.values()){row(e.row,"Q11");ensure(e.original_raw_ordinal===e.key[1]&&nat(e.retained_position)&&same(e.original_record,[e.key[1],...e.row]),"Distinct Q11 raw and retained coordinates");}
  for(const c of cUpper.values()){row(c.row,"Q13");ensure(c.original_raw_ordinal===c.key[1]&&nat(c.retained_position)&&same(c.original_record,[c.key[1],...c.row]),"Distinct Q13 raw and retained coordinates");word(c.input_word,"B input",CUT-1);}
  const oneOrigins=new Map(),threeOrigins=new Map();
  for(const q of Q1.values()){
    word(q.Q3,"Q1 target");positions(q.origin_filter.retained_endpoint_positions,q.kept_endpoints.length,"Q1 original positions");
    q.kept_endpoints.forEach((r,p)=>{row(r,"Q1");const k=[q.index,q.origin_filter.retained_endpoint_positions[p]];ensure(!oneOrigins.has(key(k)),"Unique Q1 origin");oneOrigins.set(key(k),{key:k,row:r,query:q.index,input_position:p});});
  }
  for(const q of Q3.values()){
    word(q.Q5,"Q3 target");ensure(Array.isArray(q.Q1_links)&&same(q.kept_words,q.Q1_links.map(l=>l.Q3)),"Q3 word and child sequence");
    maps(q,"retained_endpoint_positions",q.kept_endpoints.length,"Q3 endpoint positions");maps(q,"retained_word_positions",q.kept_words.length,"Q3 word positions");maps(q,"retained_Q1_link_positions",q.Q1_links.length,"Q3 child positions");
    ensure(q.retained_endpoint_indices.length===q.kept_endpoints.length&&q.retained_word_indices.length===q.kept_words.length,"Historical Q3 census positions");
    const links=new Map();for(const l of q.Q1_links){const child=Q1.get(l.q1_query);ensure(child&&same(child.Q3,l.Q3)&&!links.has(key(l.Q3))&&l.Q1_count===child.kept_words.length&&l.Q1_endpoint_count===child.kept_endpoints.length,"Exact query-local Q3 child");links.set(key(l.Q3),l);}
    q.kept_endpoints.forEach((r,p)=>{row(r,"Q3");const k=[q.index,q.origin_filter.retained_endpoint_positions[p]],l=links.get(key(r[0]));ensure(l&&!threeOrigins.has(key(k)),"Original Q3 endpoint and SAME child");threeOrigins.set(key(k),{key:k,row:r,query:q.index,input_position:p,q1_query:l.q1_query,historical_census_endpoint_index:q.retained_endpoint_indices[p]});});
  }
  equalKeys([...threeOrigins.values()].map(x=>x.key),[...tGraph.values()].map(x=>x.key),"Complete Q3 support domain");
  const low57=keyed(upper.inherited_lower_support.v_to_q5,"v_key","Saved same-V lower57"),low35=keyed(upper.inherited_lower_support.q5_to_q3,"q5_key","Saved same-Q5 lower35"),low13=keyed(upper.inherited_lower_support.q3_to_q1,"q3_key","Saved same-Q3 lower13");
  equalKeys([...low57.values()].map(x=>x.v_key),[...vGraph.values()].map(x=>x.key),"Complete inherited57 domain");
  equalKeys([...low35.values()].map(x=>x.q5_key),[...fGraph.values()].map(x=>x.key),"Complete inherited35 domain");
  equalKeys([...low13.values()].map(x=>x.q3_key),[...threeOrigins.values()].map(x=>x.key),"Complete inherited13 domain");
  for(const r of low57.values()){
    const v=vGraph.get(key(r.v_key));ensure(same(r.graph_origin_record,v)&&same(r.v_row,v.row)&&r.q5_query===v.q5_query,"Literal V-specific continuation");
    keyList(r.q5_original_keys,"Saved V-specific Q5 keys");ensure(r.q5_original_keys.length>0,"Current V has lower continuation");
    for(const k of r.q5_original_keys){const f=fGraph.get(key(k));ensure(f&&k[0]===v.q5_query,"SAME original Q5 child");}
  }
  for(const r of low35.values()){
    const f=fGraph.get(key(r.q5_key));row(f.row,"Q5");
    ensure(same(r.graph_origin_record,f)&&same(r.q5_row,f.row)&&r.q3_query===f.q3_query&&same(r.q3_original_keys,f.lower_joint_supported_q3_original_positions.map(p=>[f.q3_query,p])),"Literal Q5-specific continuation");
    keyList(r.q3_original_keys,"Saved Q5-specific Q3 keys");ensure(r.q3_original_keys.length>0,"Current Q5 has lower continuation");
    for(const k of r.q3_original_keys){const t=threeOrigins.get(key(k));ensure(t&&same(Q3.get(k[0]).Q5,f.row[0]),"SAME original Q3 child");}
  }
  for(const r of low13.values()){
    const t=threeOrigins.get(key(r.q3_key)),g=tGraph.get(key(r.q3_key));
    ensure(same(r.graph_support_record,g)&&same(r.q3_row,t.row)&&r.q1_query===t.q1_query&&same(r.q1_original_keys,g.compatible_q1_original_positions.map(p=>[t.q1_query,p])),"Literal Q3-specific Q1 continuation");
    keyList(r.q1_original_keys,"Saved Q3-specific Q1 keys");ensure(r.q1_original_keys.length>0,"Current Q3 has lower continuation");
    for(const k of r.q1_original_keys){const o=oneOrigins.get(key(k));ensure(o&&k[0]===t.q1_query&&same(Q1.get(k[0]).Q3,t.row[0]),"SAME original Q1 child and endpoint");}
  }
  function group(reg,byWord){
    const out=new Map();for(const o of reg.values()){const k=byWord?key([o.key[0],o.row[0]]):key(o.key[0]);if(!out.has(k))out.set(k,[]);out.get(k).push(o.key);}return out;
  }
  const byV=group(vGraph,false),byF=group(fGraph,false),byN=group(nUpper,true),byE=group(eUpper,true),byC=group(cUpper,true);
  function matched(g,q,w,label){const xs=g.get(key(w===null?q:[q,w]));ensure(xs&&xs.length>0,label+" all original occurrences");return xs;}
  function pairTable(rows,contexts,source,target,label){
    ensure(Array.isArray(rows)&&Array.isArray(contexts)&&rows.length===contexts.length,label+" complete decisions and references");
    const lookup=new Map(),seenContexts=rows.map(()=>[]);
    rows.forEach((r,i)=>{ensure(Array.isArray(r)&&r.length===5&&r.slice(0,4).every(nat)&&typeof r[4]==="boolean"&&source.has(key(r.slice(0,2)))&&target.has(key(r.slice(2,4)))&&!lookup.has(key(r.slice(0,4))),label+" exact original pair");lookup.set(key(r.slice(0,4)),i);positions(contexts[i],contexts[i].length,label+" context ids");});
    return {rows,contexts,lookup,seenContexts,label};
  }
  const p79=pairTable(upper.new79_pair_decisions,upper.pair79_context_ids,vUpper,nUpper,"79"),
    p911=pairTable(upper.new911_pair_decisions,upper.pair911_context_ids,nUpper,eUpper,"911"),
    p1113=pairTable(upper.new1113_pair_decisions,upper.pair1113_context_ids,eUpper,cUpper,"1113");
  function pairRefs(p,left,right,saved,id){
    const expected=[];for(const a of left)for(const b of right){const i=p.lookup.get(key([...a,...b]));ensure(nat(i),p.label+" complete contextual pair");expected.push(i);p.seenContexts[i].push(id);}
    ensure(same(expected,saved),p.label+" literal complete contextual pair indices");
  }
  function allow(p,a,b){const i=p.lookup.get(key([...a,...b]));ensure(nat(i),p.label+" saved pair exists");return p.rows[i][4];}
  const liveContexts=[],deadContexts=[],contextByKey=new Map(),contextsByD=new Map(),contextsByV=new Map();
  const liveV=new Set(),liveN=new Set(),liveE=new Set(),liveC=new Set(),unionZ=new Map(),usedN=new Set(),usedE=new Set(),usedC=new Set(),usedV=new Set();
  const bContextIds=new Map(),liveBContexts=new Map();
  ensure(Array.isArray(upper.upper_contexts),"Complete upper contexts");let contextCursor=0;
  for(const b of B.values()){
    word(b.B,"B",CUT-1);const cm=maps(b,"retained_C_positions",b.C.length,"B/C");
    b.C.forEach((c,ci)=>{
      word(c.C,"C");ensure(nat(c.q11_query)&&nat(c.original_C_position)&&Array.isArray(c.D),"Original C");
      const cs=matched(byC,b.index,c.C,"Q13");for(const k of cs)ensure(same(cUpper.get(key(k)).input_word,b.B),"Exact Q13 B/input association");
      const dm=maps(c,"retained_D_positions",c.D.length,"C/D");
      c.D.forEach((d,di)=>{
        word(d.D,"D");const q9=Q9.get(d.q9_query);ensure(q9&&same(q9.D,d.D)&&same(d.Z,q9.Z)&&d.Z_count===q9.Z.length&&nat(d.original_D_position),"Input D/Z is the old complete canonical cache");
        const es=matched(byE,c.q11_query,d.D,"Q11");for(const k of es)ensure(same(eUpper.get(key(k)).input_word,c.C),"Exact Q11 C/input association");
        const zm=maps(q9,"retained_Z_positions",q9.Z.length,"Q9/Z");
        q9.Z.forEach((z,zi)=>{
          word(z.Z,"Z");const q7=Q7.get(z.q7_query);ensure(q7&&same(q7.Z,z.Z)&&z.V_count===q7.V.length&&nat(z.original_link_position),"Original Z/V query");
          const vs=matched(byV,z.q7_query,null,"V"),ns=matched(byN,d.q9_query,z.Z,"Q9");
          for(const k of ns)ensure(same(nUpper.get(key(k)).input_word,d.D),"Exact Q9 D/input association");
          const saved=upper.upper_contexts[contextCursor],ctxKey=[b.index,ci,di,zi];
          ensure(saved&&saved.id===contextCursor&&same(saved.key,ctxKey)&&sameId(saved.input_graph,PIN.graph),"Exact original upper context slot");
          ensure(saved.B_query===b.index&&saved.q13_query===b.index&&saved.q11_query===c.q11_query&&saved.q9_query===d.q9_query&&saved.q7_query===z.q7_query&&same(saved.B,b.B)&&same(saved.C,c.C)&&same(saved.D,d.D)&&same(saved.Z,z.Z),"SAME B/C/D/Z context");
          ensure(same(saved.C_positions,at(cm,ci))&&same(saved.D_positions,at(dm,di))&&same(saved.Z_positions,at(zm,zi))&&saved.inherited_original_C_position===c.original_C_position&&saved.inherited_original_D_position===d.original_D_position&&saved.inherited_original_Z_link_position===z.original_link_position,"All original and historical upper coordinates");
          ensure(same(saved.candidate_v_keys,vs)&&same(saved.candidate_q9_keys,ns)&&same(saved.candidate_q11_keys,es)&&same(saved.candidate_q13_keys,cs),"Complete contextual original-occurrence lists");
          pairRefs(p79,vs,ns,saved.factor79_pair_indices,saved.id);pairRefs(p911,ns,es,saved.factor911_pair_indices,saved.id);pairRefs(p1113,es,cs,saved.factor1113_pair_indices,saved.id);
          const rn=ns.filter(n=>vs.some(v=>allow(p79,v,n))),re=es.filter(e=>rn.some(n=>allow(p911,n,e))),rc=cs.filter(t=>re.some(e=>allow(p1113,e,t)));
          const se=re.filter(e=>rc.some(t=>allow(p1113,e,t))),sn=rn.filter(n=>se.some(e=>allow(p911,n,e))),sv=vs.filter(v=>sn.some(n=>allow(p79,v,n)));
          ensure(same(saved.reachable_q9_keys,rn)&&same(saved.reachable_q11_keys,re)&&same(saved.reachable_q13_keys,rc)&&same(saved.supported_v_keys,sv)&&same(saved.supported_q9_keys,sn)&&same(saved.supported_q11_keys,se)&&same(saved.supported_q13_keys,rc)&&saved.allow===(sv.length>0),"Saved Boolean support preserves SAME Q9 and Q11 intermediates");
          for(const [xs,set] of [[vs,usedV],[ns,usedN],[es,usedE],[cs,usedC]])for(const k of xs)set.add(key(k));
          ensure(!contextByKey.has(key(ctxKey)),"Unique structural context");contextByKey.set(key(ctxKey),saved);
          if(!bContextIds.has(b.index))bContextIds.set(b.index,[]);bContextIds.get(b.index).push(saved.id);
          const dk=key([b.index,ci,di]);if(!contextsByD.has(dk))contextsByD.set(dk,[]);contextsByD.get(dk).push(saved);
          if(saved.allow){
            liveContexts.push(saved);if(!liveBContexts.has(b.index))liveBContexts.set(b.index,[]);liveBContexts.get(b.index).push(saved.id);
            if(!unionZ.has(d.q9_query))unionZ.set(d.q9_query,new Set());unionZ.get(d.q9_query).add(zi);
            for(const [xs,set]of [[sv,liveV],[sn,liveN],[se,liveE],[rc,liveC]])for(const k of xs)set.add(key(k));
            for(const k of sv){const s=key(k);if(!contextsByV.has(s))contextsByV.set(s,[]);contextsByV.get(s).push(saved.id);}
          }else deadContexts.push({original_context_id:saved.id,input_context_key:saved.key,original_context:saved,reason:"SAVED_UPPER_CONTEXT_HAS_NO_SAME_INTERMEDIATE_PATH",global_word_impossibility_claimed:false});
          contextCursor++;
        });
      });
    });
  }
  ensure(contextCursor===upper.upper_contexts.length,"Every saved context and every input graph context covered");
  for(const p of [p79,p911,p1113])p.rows.forEach((r,i)=>ensure(p.seenContexts[i].length>0&&same(p.seenContexts[i],p.contexts[i]),p.label+" complete original context incidence"));
  for(const [used,orig,label]of [[usedV,vUpper,"V"],[usedN,nUpper,"Q9"],[usedE,eUpper,"Q11"],[usedC,cUpper,"Q13"]])ensure(used.size===orig.size&&[...orig.keys()].every(k=>used.has(k)),"Complete used occurrence domain "+label);
  ensure(Array.isArray(upper.B_contexts)&&upper.B_contexts.length===bContextIds.size,"Complete per-B support records");
  const seenBGroups=new Set();
  for(const g of upper.B_contexts){ensure(!seenBGroups.has(g.B_query)&&B.has(g.B_query)&&same(g.B,B.get(g.B_query).B)&&same(g.context_ids,bContextIds.get(g.B_query))&&same(g.supported_context_ids,liveBContexts.get(g.B_query)||[]),"Literal complete saved B context support");seenBGroups.add(g.B_query);}
  const liveF=new Set(),liveT=new Set(),incomingF=new Map(),incomingT=new Map();
  function incoming(map,k,parent){const s=key(k);if(!map.has(s))map.set(s,[]);map.get(s).push(parent);}
  for(const s of liveV){const r=low57.get(s);ensure(r,"SAME live V lower continuation");for(const k of r.q5_original_keys){liveF.add(key(k));incoming(incomingF,k,r.v_key);}}
  for(const s of liveF){const r=low35.get(s);ensure(r,"SAME live Q5 lower continuation");for(const k of r.q3_original_keys){liveT.add(key(k));incoming(incomingT,k,r.q5_key);}}
  const vLinks=new Map(),fLinks=new Map();
  for(const q of Q7.values()){
    word(q.Z,"Q7 input");ensure(same(q.V,q.V_links.map(l=>l.V)),"Ordered V links");maps(q,"retained_V_link_positions",q.V_links.length,"V links");
    q.V_links.forEach((l,p)=>{word(l.V,"V word");word(l.Q7,"Physical Q7 word");const child=Q5.get(l.q5_query);ensure(child&&same(child.Q7,l.Q7)&&same(l.Q7,[8,...l.V.slice(0,9)])&&l.Q5_count===child.Q5.length,"Shifted Q7 and SAME Q5 child");vLinks.set(key([q.index,p]),[]);});
  }
  for(const v of vGraph.values()){
    const q=Q7.get(v.key[0]);ensure(q&&nat(v.output_link_position)&&v.output_link_position<q.V_links.length,"Original V link");const l=q.V_links[v.output_link_position],m=maps(q,"retained_V_link_positions",q.V_links.length,"V coordinates");
    ensure(same(v.row[0],l.V)&&same(v.target_Z,q.Z)&&v.q5_query===l.q5_query&&v.input_link_position===m.in_graph88f58[v.output_link_position]&&v.position_in_a50===m.in_grapha50[v.output_link_position]&&v.position_in_f7cf===m.in_graphf7cf[v.output_link_position]&&v.inherited_original_link_position===l.original_link_position,"Literal V and historical links");
    vLinks.get(key([q.index,v.output_link_position])).push(v);
  }
  for(const q of Q5.values()){
    word(q.Q7,"Q5 input");ensure(same(q.Q5,q.Q5_links.map(l=>l.Q5)),"Ordered Q5 links");maps(q,"retained_Q5_link_positions",q.Q5_links.length,"Q5 links");
    q.Q5_links.forEach((l,p)=>{const child=Q3.get(l.q3_query);ensure(child&&same(child.Q5,l.Q5)&&l.Q3_count===child.kept_words.length&&l.Q3_endpoint_count===child.kept_endpoints.length,"Exact Q5 child counts");fLinks.set(key([q.index,p]),[]);});
  }
  for(const f of fGraph.values()){
    const q=Q5.get(f.key[0]);ensure(q&&nat(f.output_link_position)&&f.output_link_position<q.Q5_links.length,"Original Q5 link");const l=q.Q5_links[f.output_link_position],m=maps(q,"retained_Q5_link_positions",q.Q5_links.length,"Q5 coordinates");
    ensure(same(f.row[0],l.Q5)&&same(f.q7_input,q.Q7)&&f.q3_query===l.q3_query&&f.input_link_position===m.in_graph88f58[f.output_link_position]&&f.position_in_a50===m.in_grapha50[f.output_link_position]&&f.position_in_f7cf===m.in_graphf7cf[f.output_link_position]&&f.inherited_original_link_position===l.original_link_position,"Literal Q5 and historical links");
    fLinks.get(key([q.index,f.output_link_position])).push(f);
  }
  for(const xs of [...vLinks.values(),...fLinks.values()])ensure(xs.length>0,"Every word link has original endpoints");
  const removed={upper_contexts:deadContexts,v_original_origins:[],q5_original_origins:[],q3_original_origins:[],q9_upper_origins:[],q11_upper_origins:[],q13_upper_origins:[],v_word_links:[],q5_word_links:[],q3_word_links:[],q1_orphan_queries:[],q3_orphan_queries:[],q5_orphan_queries:[],q7_orphan_queries:[],q9_orphan_queries:[],upper_structural_edges:[],root_edges:[]};
  for(const v of vGraph.values())if(!liveV.has(key(v.key)))removed.v_original_origins.push({original_record:v,reason:"NO_RETAINED_UPPER_CONTEXT_SUPPORTS_THIS_ORIGINAL_V",global_impossibility_claimed:false});
  for(const f of fGraph.values())if(!liveF.has(key(f.key)))removed.q5_original_origins.push({original_record:f,reason:"ORPHAN_FROM_ALL_RETAINED_V_SPECIFIC_CONTINUATIONS",global_impossibility_claimed:false});
  for(const t of threeOrigins.values())if(!liveT.has(key(t.key)))removed.q3_original_origins.push({original_record:t,old_support:tGraph.get(key(t.key)),reason:"ORPHAN_FROM_ALL_RETAINED_Q5_SPECIFIC_CONTINUATIONS",global_impossibility_claimed:false});
  for(const [orig,live,out]of [[nUpper,liveN,removed.q9_upper_origins],[eUpper,liveE,removed.q11_upper_origins],[cUpper,liveC,removed.q13_upper_origins]])for(const o of orig.values())if(!live.has(key(o.key)))out.push({original_record:o,reason:"NO_RETAINED_UPPER_CONTEXT_SUPPORT",global_impossibility_claimed:false});
  const output3=new Map(),retainedQ1=new Set(),live3=new Set();
  for(const q of graph.q3_queries){
    const ep=[],words=new Set();q.kept_endpoints.forEach((r,p)=>{if(liveT.has(key([q.index,q.origin_filter.retained_endpoint_positions[p]]))){ep.push(p);words.add(key(r[0]));}});
    const wp=[],lp=[];q.kept_words.forEach((w,p)=>{if(words.has(key(w)))wp.push(p);});
    q.Q1_links.forEach((l,p)=>{if(words.has(key(l.Q3))){lp.push(p);retainedQ1.add(l.q1_query);}else removed.q3_word_links.push({query:q.index,input_position:p,original_record:l,reason:"NO_REACHABLE_ORIGINAL_Q3_OCCURRENCE"});});
    ensure(same(wp,lp),"Q3 word and Q1-link projection");
    if(ep.length>0)live3.add(q.index);else removed.q3_orphan_queries.push({query:q.index,reason:"NO_REACHABLE_Q3_ORIGIN"});
    const mm=selectMaps(q,[["retained_endpoint_positions","kept_endpoints",ep],["retained_word_positions","kept_words",wp],["retained_Q1_link_positions","Q1_links",lp]]);
    output3.set(q.index,{...q,kept_endpoints:ep.map(p=>q.kept_endpoints[p]),kept_words:wp.map(p=>q.kept_words[p]),Q1_links:lp.map(p=>q.Q1_links[p]),retained_endpoint_indices:ep.map(p=>q.retained_endpoint_indices[p]),retained_word_indices:wp.map(p=>q.retained_word_indices[p]),...mm});
  }
  const output1=new Map();
  graph.q1_queries.forEach((q,p)=>{if(retainedQ1.has(q.index))output1.set(q.index,q);else removed.q1_orphan_queries.push({query:q.index,input_position:p,Q3:q.Q3,endpoint_count:q.kept_endpoints.length,word_count:q.kept_words.length,original_endpoint_positions:q.origin_filter.retained_endpoint_positions,reason:"ORPHAN_NO_RETAINED_Q3_WORD_LINK",global_impossibility_claimed:false});});
  const output5=new Map(),live5=new Set(),newFLinkPosition=new Map();
  for(const q of graph.q5_outputs){
    const pos=[],links=[];q.Q5_links.forEach((l,p)=>{
      const own=fLinks.get(key([q.index,p])).filter(f=>liveF.has(key(f.key))),child=output3.get(l.q3_query);
      if(own.length>0){ensure(child&&live3.has(l.q3_query)&&own.every(f=>low35.get(key(f.key)).q3_original_keys.every(k=>liveT.has(key(k)))),"Own Q5 occurrences retain exact children");newFLinkPosition.set(key([q.index,p]),links.length);pos.push(p);links.push({...l,Q3_count:child.kept_words.length,Q3_endpoint_count:child.kept_endpoints.length});}
      else removed.q5_word_links.push({query:q.index,input_position:p,original_record:l,child_retained_elsewhere:live3.has(l.q3_query),reason:"NO_REACHABLE_OWN_Q5_OCCURRENCE"});
    });
    const ordered=(byF.get(key(q.index))||[]).filter(k=>liveF.has(key(k))).map(k=>k[1]);
    ensure((links.length>0)===(ordered.length>0),"Q5 word/origin support");
    if(links.length>0)live5.add(q.index);else if(q.Q5_links.length>0)removed.q5_orphan_queries.push({query:q.index,reason:"NO_REACHABLE_OWN_Q5_OCCURRENCE"});
    const mm=selectMaps(q,[["retained_Q5_link_positions","Q5_links",pos]]);
    mm.joint_factor_projection.supported_original_census_endpoint_positions=ordered;mm.factor57_projection.supported_original_census_endpoint_positions=ordered;mm.upper_factor_projection.supported_original_census_endpoint_positions=ordered;
    output5.set(q.index,{...q,Q5:links.map(l=>l.Q5),Q5_links:links,...mm});
  }
  const output7=new Map(),live7=new Set(),newVLinkPosition=new Map();
  for(const q of graph.q7_outputs){
    const pos=[],links=[];q.V_links.forEach((l,p)=>{
      const own=vLinks.get(key([q.index,p])).filter(v=>liveV.has(key(v.key))),child=output5.get(l.q5_query);
      if(own.length>0){ensure(child&&live5.has(l.q5_query)&&own.every(v=>low57.get(key(v.key)).q5_original_keys.every(k=>liveF.has(key(k)))),"Own V occurrences retain exact Q5 children");newVLinkPosition.set(key([q.index,p]),links.length);pos.push(p);links.push({...l,Q5_count:child.Q5.length});}
      else removed.v_word_links.push({query:q.index,input_position:p,original_record:l,child_retained_elsewhere:live5.has(l.q5_query),reason:"NO_OWN_V_OCCURRENCE_IN_ANY_RETAINED_UPPER_CONTEXT"});
    });
    const ordered=(byV.get(key(q.index))||[]).filter(k=>liveV.has(key(k))).map(k=>k[1]);
    ensure((links.length>0)===(ordered.length>0),"V word/origin support");
    if(links.length>0)live7.add(q.index);else if(q.V_links.length>0)removed.q7_orphan_queries.push({query:q.index,reason:"NO_REACHABLE_V_ORIGIN"});
    const mm=selectMaps(q,[["retained_V_link_positions","V_links",pos]]);
    mm.factor57_projection.supported_original_Root15_endpoint_positions=ordered;mm.upper_factor_projection.supported_original_Root15_endpoint_positions=ordered;
    output7.set(q.index,{...q,V:links.map(l=>l.V),V_links:links,...mm});
  }
  const output9=new Map(),live9=new Set(),canonicalZPosition=new Map();
  for(const q of graph.q9_outputs){
    const selected=unionZ.get(q.index)||new Set(),pos=[],links=[];
    q.Z.forEach((z,p)=>{if(selected.has(p)){const child=output7.get(z.q7_query);ensure(child&&live7.has(z.q7_query),"Retained canonical Z has reachable V query");canonicalZPosition.set(key([q.index,p]),links.length);pos.push(p);links.push({...z,V_count:child.V.length});}});
    ensure(pos.length===selected.size,"Exact canonical Z union");
    if(links.length>0)live9.add(q.index);else if(q.Z.length>0)removed.q9_orphan_queries.push({query:q.index,reason:"NO_RETAINED_B_C_D_Z_CONTEXT"});
    output9.set(q.index,{...q,Z:links,...selectMaps(q,[["retained_Z_positions","Z",pos]])});
  }
  const outputB=new Map(),liveB=new Set(),retainedContexts=[];
  for(const b of graph.queries){
    const cp=[],cs=[];b.C.forEach((c,ci)=>{
      const dp=[],ds=[];c.D.forEach((d,di)=>{
        const saved=contextsByD.get(key([b.index,ci,di]))||[],live=saved.filter(x=>x.allow),child=output9.get(d.q9_query);
        ensure(saved.length===d.Z.length,"Complete original D context sequence");
        if(live.length>0){
          const zs=[],oldZ=[],newCanonical=[],ids=[];
          live.forEach(ctx=>{
            const oldPosition=ctx.key[3],canonical=canonicalZPosition.get(key([d.q9_query,oldPosition]));
            ensure(child&&nat(canonical)&&same(child.Z[canonical].Z,ctx.Z),"Context maps into canonical Q9 union");
            const wordCount=new Set(ctx.supported_v_keys.map(k=>key(vGraph.get(key(k)).row[0]))).size;
            zs.push({...child.Z[canonical],upper_context_id:ctx.id,contextual_V_word_count:wordCount,contextual_V_original_keys:ctx.supported_v_keys});
            oldZ.push(oldPosition);newCanonical.push(canonical);ids.push(ctx.id);
            retainedContexts.push({original_context_id:ctx.id,original_context:ctx,output_context_key:[b.index,cs.length,ds.length,zs.length-1],canonical_Q9_output_Z_position:canonical,
              lower_continuation_reference:{companion:PIN.upper_result,field:"inherited_lower_support.v_to_q5",original_V_keys:ctx.supported_v_keys},no_marginal_path_substitution:true});
          });
          dp.push(di);ds.push({...d,Z:zs,Z_count:zs.length,contextual_Z_mapping:{schema:"p196-contextual-D-Z-to-canonical-Q9/v1",canonical_q9_query:d.q9_query,input_graph:PIN.graph,
            input_canonical_Z_positions:oldZ,output_canonical_Z_positions:newCanonical,upper_context_ids:ids,original_Z_positions:live.map(x=>x.Z_positions),
            old_complete_cache_invariant:false,V_count_is_canonical_union:true,contextual_V_count_field:"contextual_V_word_count"}});
        }else removed.upper_structural_edges.push({kind:"C_D",B_query:b.index,input_C_position:ci,input_D_position:di,original_record:d,reason:"ALL_OWN_Z_CONTEXTS_REJECTED"});
      });
      if(ds.length>0){cp.push(ci);cs.push({...c,D:ds,...selectMaps(c,[["retained_D_positions","D",dp]])});}
      else removed.upper_structural_edges.push({kind:"B_C",B_query:b.index,input_C_position:ci,original_record:c,reason:"ALL_OWN_D_CONTEXTS_EMPTY"});
    });
    if(cs.length>0)liveB.add(b.index);
    outputB.set(b.index,{...b,C:cs,...selectMaps(b,[["retained_C_positions","C",cp]])});
  }
  ensure(Array.isArray(graph.extended)&&Array.isArray(upper.root_associations),"Complete S/E/B associations");
  const extended=[],originalRootB=new Set();let rootCursor=0;
  graph.extended.forEach((s,si)=>{
    ensure(s&&Array.isArray(s.S)&&s.S.every(nat)&&Array.isArray(s.choices)&&nat(s.origin_filter.source_extended_position)&&nat(s.joint_factor_projection.input_extended_position)&&nat(s.factor57_projection.input_extended_position),"S and historical root positions");
    const em=maps(s,"retained_choice_positions",s.choices.length,"S/E"),ep=[],choices=[];
    s.choices.forEach((e,ei)=>{
      ensure(e&&Array.isArray(e.E)&&e.E.every(nat)&&Array.isArray(e.B),"E choices");
      const bm=maps(e,"retained_B_positions",e.B.length,"E/B"),bp=[],bs=[];
      e.B.forEach((b,bi)=>{
        const old=B.get(b.query_index),child=outputB.get(b.query_index),r=upper.root_associations[rootCursor];
        ensure(old&&child&&same(old.B,b.B)&&b.C_count===old.C.length&&old.C.length>0,"Original root B association");
        ensure(r&&same(r.key,[si,ei,bi])&&r.B_query===b.query_index&&same(r.S,s.S)&&same(r.E,e.E)&&same(r.B,b.B),"Literal saved root association");
        ensure(same(r.S_positions,{in_graph64710:si,in_graph88f58:s.factor57_projection.input_extended_position,in_grapha50:s.joint_factor_projection.input_extended_position,in_graphf7cf:s.origin_filter.source_extended_position})&&same(r.E_positions,at(em,ei))&&same(r.B_positions,at(bm,bi))&&same(r.original_record_pointer,["extended",si,"choices",ei,"B",bi]),"Original root positions and pointer");
        originalRootB.add(b.query_index);
        if(liveB.has(b.query_index)){bp.push(bi);bs.push({...b,C_count:child.C.length});}
        else removed.root_edges.push({original_association:r,original_record:b,reason:"ALL_CONTEXTS_OF_THIS_EXACT_B_QUERY_REJECTED",global_impossibility_claimed:false});
        rootCursor++;
      });
      if(bs.length>0){ep.push(ei);choices.push({...e,B:bs,...selectMaps(e,[["retained_B_positions","B",bp]])});}
    });
    if(choices.length>0){const mm=selectMaps(s,[["retained_choice_positions","choices",ep]]);mm.upper_factor_projection.input_extended_position=si;extended.push({...s,choices,...mm});}
  });
  ensure(rootCursor===upper.root_associations.length&&originalRootB.size===bContextIds.size&&[...bContextIds.keys()].every(q=>originalRootB.has(q)),"Complete root reachability of input contexts");
  ensure(same(retainedContexts.map(x=>x.original_context_id),liveContexts.map(x=>x.id)),"Every and only live saved context retained in original order");
  const tables={queries:graph.queries.map(q=>outputB.get(q.index)),extended,
    q9_outputs:graph.q9_outputs.map(q=>output9.get(q.index)),q7_outputs:graph.q7_outputs.map(q=>output7.get(q.index)),q5_outputs:graph.q5_outputs.map(q=>output5.get(q.index)),
    q3_queries:graph.q3_queries.filter(q=>live3.has(q.index)).map(q=>output3.get(q.index)),q1_queries:graph.q1_queries.filter(q=>retainedQ1.has(q.index)).map(q=>output1.get(q.index))};
  const reachable={B:new Set(),Q9:new Set(),Q7:new Set(),Q5:new Set(),Q3:new Set(),Q1:new Set()};
  for(const s of extended)for(const e of s.choices)for(const b of e.B)reachable.B.add(b.query_index);
  // Reach Q7 through each contextual D.Z, never by substituting the canonical union.
  for(const q of reachable.B)for(const c of outputB.get(q).C)for(const d of c.D){reachable.Q9.add(d.q9_query);for(const z of d.Z)reachable.Q7.add(z.q7_query);}
  for(const q of reachable.Q7)for(const l of output7.get(q).V_links)reachable.Q5.add(l.q5_query);
  for(const q of reachable.Q5)for(const l of output5.get(q).Q5_links)reachable.Q3.add(l.q3_query);
  for(const q of reachable.Q3)for(const l of output3.get(q).Q1_links)reachable.Q1.add(l.q1_query);
  const liveQueries={B:liveB,Q9:live9,Q7:live7,Q5:live5,Q3:live3,Q1:retainedQ1};
  for(const name of Object.keys(liveQueries)){const a=reachable[name],b=liveQueries[name];ensure(a.size===b.size&&[...a].every(x=>b.has(x)),"Exact root-reachable query projection "+name);}
  for(const q of tables.q1_queries)ensure(q===Q1.get(q.index),"Every retained Q1 query is unchanged in all fields");
  for(const q of tables.q3_queries){
    const old=Q3.get(q.index),p=q.upper_factor_projection;
    q.kept_endpoints.forEach((r,i)=>ensure(r===old.kept_endpoints[p.retained_endpoint_positions[i]]&&q.retained_endpoint_indices[i]===old.retained_endpoint_indices[p.retained_endpoint_positions[i]],"Literal Q3 endpoint and historical census index"));
    q.kept_words.forEach((w,i)=>ensure(w===old.kept_words[p.retained_word_positions[i]]&&q.retained_word_indices[i]===old.retained_word_indices[p.retained_word_positions[i]],"Literal Q3 word and historical index"));
    q.Q1_links.forEach((l,i)=>ensure(l===old.Q1_links[p.retained_Q1_link_positions[i]],"Literal same-query Q1 child link"));
  }
  for(const q of tables.queries)for(const c of q.C)for(const d of c.D){
    const canonical=output9.get(d.q9_query),m=d.contextual_Z_mapping;ensure(m&&m.old_complete_cache_invariant===false&&m.upper_context_ids.length===d.Z.length&&d.Z_count===d.Z.length,"Explicit contextual D.Z version");
    d.Z.forEach((z,i)=>ensure(same(z.Z,canonical.Z[m.output_canonical_Z_positions[i]].Z)&&z.q7_query===canonical.Z[m.output_canonical_Z_positions[i]].q7_query&&z.upper_context_id===m.upper_context_ids[i],"Each contextual Z selects its exact canonical entry and saved context"));
  }
  const retainedV=[],retainedF=[],retainedT=[];
  for(const v of vGraph.values())if(liveV.has(key(v.key))){
    const p=newVLinkPosition.get(key([v.key[0],v.output_link_position])),r=low57.get(key(v.key));
    ensure(nat(p)&&same(output7.get(v.key[0]).V_links[p].V,v.row[0])&&contextsByV.get(key(v.key)).length>0,"Retained V exact new link and context");
    retainedV.push({...v,output_link_position:p,position_in_graph64710:v.output_link_position,
      upper_factor_projection:{input_graph:PIN.graph.git_blob,input_link_position:v.output_link_position,output_link_position:p,supported_upper_context_ids:contextsByV.get(key(v.key)),same_V_q5_original_keys:r.q5_original_keys}});
  }
  for(const f of fGraph.values())if(liveF.has(key(f.key))){
    const p=newFLinkPosition.get(key([f.key[0],f.output_link_position]));
    ensure(nat(p)&&same(output5.get(f.key[0]).Q5_links[p].Q5,f.row[0])&&incomingF.get(key(f.key)).length>0,"Retained Q5 exact new link and incoming V");
    retainedF.push({...f,output_link_position:p,position_in_graph64710:f.output_link_position,
      upper_factor_projection:{input_graph:PIN.graph.git_blob,input_link_position:f.output_link_position,output_link_position:p,incoming_V_original_keys:incomingF.get(key(f.key))}});
  }
  for(const t of tGraph.values())if(liveT.has(key(t.key)))retainedT.push({...t,incoming_q5_original_keys:incomingT.get(key(t.key)),
    upper_factor_projection:{input_graph:PIN.graph.git_blob,previous_incoming_q5_original_keys:t.incoming_q5_original_keys}});
  const occurrenceContexts={Q9:new Map(),Q11:new Map(),Q13:new Map()};
  for(const ctx of liveContexts)for(const [name,field]of [["Q9","supported_q9_keys"],["Q11","supported_q11_keys"],["Q13","supported_q13_keys"]])for(const k of ctx[field])incoming(occurrenceContexts[name],k,ctx.id);
  function retainedUpper(reg,live,name){return [...reg.values()].filter(o=>live.has(key(o.key))).map(o=>({original_record:o,supported_upper_context_ids:occurrenceContexts[name].get(key(o.key))}));}
  const retainedUpperOrigins={Q9:retainedUpper(nUpper,liveN,"Q9"),Q11:retainedUpper(eUpper,liveE,"Q11"),Q13:retainedUpper(cUpper,liveC,"Q13")};
  const sets={E:new Set(),C:new Set(),D:new Set(),V:new Set(),Q5:new Set(),Q3:new Set(),Q1:new Set(),EP1:new Set()};
  ensure(graph.after&&graph.after.S_by_fourth&&graph.after.retained_association_edges,"Complete predecessor count schema");
  const fourth=Object.fromEntries(Object.keys(graph.after.S_by_fourth).map(k=>[k,0]));
  const edges={S_E:0,S_E_B:0,B_C:0,C_D:0,D_Z_in_B_context:0,Z_V:0,Q7_Q5:0};
  for(const s of extended){ensure(Object.prototype.hasOwnProperty.call(fourth,s.S[3]),"No new root class");fourth[s.S[3]]++;for(const e of s.choices){sets.E.add(key(e.E));edges.S_E++;edges.S_E_B+=e.B.length;}}
  for(const q of tables.queries)for(const c of q.C){sets.C.add(key(c.C));edges.B_C++;edges.C_D+=c.D.length;for(const d of c.D){sets.D.add(key(d.D));edges.D_Z_in_B_context+=d.Z.length;}}
  for(const q of tables.q7_outputs){edges.Z_V+=q.V_links.length;for(const l of q.V_links)sets.V.add(key(l.V));}
  for(const q of tables.q5_outputs){edges.Q7_Q5+=q.Q5_links.length;for(const l of q.Q5_links)sets.Q5.add(key(l.Q5));}
  for(const q of tables.q3_queries)for(const w of q.kept_words)sets.Q3.add(key(w));
  for(const q of tables.q1_queries){for(const w of q.kept_words)sets.Q1.add(key(w));for(const r of q.kept_endpoints)sets.EP1.add(key(r));}
  function frontier(name,set){ensure(Array.isArray(graph[name]),"Original frontier "+name);const xs=graph[name].filter(x=>set.has(key(x)));ensure(xs.length===set.size,"Exact ordered frontier "+name);return xs;}
  const frontiers={unique_V:frontier("unique_V",sets.V),unique_Q5:frontier("unique_Q5",sets.Q5),unique_Q3:frontier("unique_Q3",sets.Q3),unique_Q1:frontier("unique_Q1",sets.Q1),unique_Q1_endpoint_rows:frontier("unique_Q1_endpoint_rows",sets.EP1)};
  const after={S:extended.length,S_by_fourth:fourth,E:sets.E.size,B:liveB.size,C:sets.C.size,D:sets.D.size,Z:live7.size,V:sets.V.size,Q5:sets.Q5.size,Q3:sets.Q3.size,Q1:sets.Q1.size,Q5_queries:live5.size,Q3_queries:live3.size,Q1_queries:retainedQ1.size,Q1_nonempty_queries:retainedQ1.size,
    Q3_word_occurrences:tables.q3_queries.reduce((n,q)=>n+q.kept_words.length,0),Q3_endpoint_occurrences:tables.q3_queries.reduce((n,q)=>n+q.kept_endpoints.length,0),
    Q1_word_occurrences:tables.q1_queries.reduce((n,q)=>n+q.kept_words.length,0),Q1_endpoint_occurrences:tables.q1_queries.reduce((n,q)=>n+q.kept_endpoints.length,0),unique_Q1_endpoint_rows:sets.EP1.size,retained_association_edges:edges};
  const delta={};
  for(const [name,before]of Object.entries(graph.after))if(typeof before==="number"){ensure(nat(before)&&nat(after[name])&&after[name]<=before,"Monotone retained count "+name);delta[name]={before,after:after[name],removed:before-after[name]};}
  for(const [name,count]of Object.entries(edges))ensure(nat(graph.after.retained_association_edges[name])&&count<=graph.after.retained_association_edges[name],"Monotone association count "+name);
  for(const [name,count]of Object.entries(fourth))ensure(count<=graph.after.S_by_fourth[name],"Monotone root class "+name);
  ensure(retainedV.length===liveV.size&&retainedF.length===liveF.size&&retainedT.length===liveT.size&&after.Q3_endpoint_occurrences===liveT.size,"Exact retained original occurrence registries");
  ensure(removed.v_original_origins.length===vGraph.size-liveV.size&&removed.q5_original_origins.length===fGraph.size-liveF.size&&removed.q3_original_origins.length===threeOrigins.size-liveT.size,"Every original occurrence deletion accounted for");
  ensure(delta.Q3_endpoint_occurrences.removed===removed.q3_original_origins.length&&delta.Q3_queries.removed===removed.q3_orphan_queries.length&&delta.Q5_queries.removed===removed.q5_orphan_queries.length&&delta.Z.removed===removed.q7_orphan_queries.length,"Exact orphan query accounting");
  ensure(delta.Q1_queries.removed===removed.q1_orphan_queries.length&&delta.Q1_endpoint_occurrences.removed===removed.q1_orphan_queries.reduce((n,q)=>n+q.endpoint_count,0)&&delta.Q1_word_occurrences.removed===removed.q1_orphan_queries.reduce((n,q)=>n+q.word_count,0),"Q1 removal only through whole true-orphan queries");
  ensure(edges.D_Z_in_B_context===liveContexts.length&&upper.counts.structural_contexts===contextCursor&&upper.counts.supported_contexts===liveContexts.length&&upper.counts.rejected_contexts===deadContexts.length,"Exact saved upper context counts");
  for(const [name,set]of [["V",liveV],["Q9",liveN],["Q11",liveE],["Q13",liveC]])ensure(upper.counts.contextual_support_unions[name]===set.size,"Saved contextual diagnostic union "+name);
  function pairCounts(p){const a=p.rows.filter(r=>r[4]).length;return {complete_candidate_pairs:p.rows.length,allow:a,reject:p.rows.length-a};}
  ensure(same(pairCounts(p79),upper.counts.pair79)&&same(pairCounts(p911),upper.counts.pair911)&&same(pairCounts(p1113),upper.counts.pair1113),"Exact saved pair counts");
  for(const name of ["queries","q9_outputs","q7_outputs","q5_outputs"])ensure(tables[name].length===graph[name].length&&tables[name].every((q,i)=>q.index===graph[name][i].index),"Original primary slots "+name);
  const positionMaps={q3_queries:[],q1_queries:[],extended:[]};
  graph.q3_queries.forEach((q,p)=>{if(live3.has(q.index))positionMaps.q3_queries.push({query:q.index,input_query_position:p,output_query_position:positionMaps.q3_queries.length});});
  graph.q1_queries.forEach((q,p)=>{if(retainedQ1.has(q.index))positionMaps.q1_queries.push({query:q.index,input_query_position:p,output_query_position:positionMaps.q1_queries.length,all_query_contents_unchanged:true});});
  extended.forEach((s,p)=>positionMaps.extended.push({input_position:s.upper_factor_projection.input_extended_position,output_position:p,in_graph88f58:s.factor57_projection.input_extended_position,in_grapha50:s.joint_factor_projection.input_extended_position,in_graphf7cf:s.origin_filter.source_extended_position}));
  const dataFields=new Set([...Object.keys(tables),...Object.keys(frontiers),"retained_q7_origin_records","retained_q5_origin_records","retained_q3_origin_support"]),predecessorMetadata={};
  for(const [name,value]of Object.entries(graph))if(!dataFields.has(name))predecessorMetadata[name]=value;
  const upperRelation=(field,contextField,columns)=>({identity:PIN.upper_result,transport:PIN.upper_result_transport,whole_git_blob_created:false,relation_field:field,context_incidence_field:contextField,contexts_field:"upper_contexts",pair_key_columns:columns,complete_unmodified:true,required:true});
  return {
    schema:"p196-six-factor-contextual-necessary-graph/v1",status:"COMPUTATIONAL_NECESSARY_CONTEXTUAL_GRAPH_WITH_REQUIRED_SIX_FACTORS",common_cut:CUT,
    source_graph:PIN.graph,source_graph_storage:{whole_git_blob_created:false,mode:"ORDERED_TRANSPORT_PARTS",transport:PIN.graph_transport},
    saved_upper_result:PIN.upper_result,saved_upper_storage:{whole_git_blob_created:false,mode:"ORDERED_TRANSPORT_PARTS",transport:PIN.upper_result_transport},
    base_graph:PIN.base_graph,origin_coordinate_graph:PIN.origin_graph,input_identities:inputIds,frozen_invocation:binding,
    factor_constraint_companions:{
      existing_one_three:{...graph.factor_constraint_companions.existing_one_three,identity:PIN.saved13,complete_unmodified:true,required:true},
      existing_three_five_one:{...graph.factor_constraint_companions.existing_three_five_one,identity:PIN.saved35,complete_unmodified:true,required:true},
      existing_five_seven:{...graph.factor_constraint_companions.new_five_seven,identity:PIN.saved57,complete_unmodified:true,required:true},
      upper_seven_nine:upperRelation("new79_pair_decisions","pair79_context_ids",upper.pair79_key_columns),
      upper_nine_eleven:upperRelation("new911_pair_decisions","pair911_context_ids",upper.pair911_key_columns),
      upper_eleven_thirteen:upperRelation("new1113_pair_decisions","pair1113_context_ids",upper.pair1113_key_columns),
      complete_upper_result:{identity:PIN.upper_result,transport:PIN.upper_result_transport,whole_git_blob_created:false,complete_unmodified:true,required:true,includes_all_allowed_and_rejected_pairs:true,includes_all_original_contexts_and_source_inspections:true},
      pre_projection_graph:{identity:PIN.graph,transport:PIN.graph_transport,whole_git_blob_created:false,complete_unmodified:true,required:true},
      original_upper_annotations:upper.required_companions.original_upper_annotations,
      original_lower_annotations:upper.required_companions.original_lower_annotations,
      original_graph_companions:graph.factor_constraint_companions
    },
    predecessor_metadata:predecessorMetadata,before:graph.after,after,delta,...tables,...frontiers,
    retained_upper_contexts:retainedContexts,retained_upper_original_occurrences:retainedUpperOrigins,
    retained_q7_origin_records:retainedV,retained_q5_origin_records:retainedF,retained_q3_origin_support:retainedT,
    removed,position_maps:positionMaps,
    contextual_schema:{
      old_D_Z_equals_canonical_Q9_Z_invariant:false,compatible_with_legacy_complete_cache_consumer:false,
      D_Z:"Each D.Z is its own surviving contextual subset. contextual_Z_mapping gives exact input64710 and output-canonical positions plus immutable upper context IDs.",
      canonical_Q9_Z:"Reachable union only; it cannot replace the contextual subset or authorize another B/C/D path.",
      V_count:"Canonical Q7 word-union count; contextual_V_word_count and contextual_V_original_keys carry the context-specific restriction.",
      context_record:"Each retained context includes its entire unchanged saved upper record, original key/positions, output key and exact canonical index.",
      original_n_and_cuts:"The projection changes no Lean parent, theorem cut or source/image endpoint interpretation."
    },
    path_rule:{
      required_factors:6,
      upper:"Choose one retained original upper context. Its V/Q9/Q11/Q13 keys must belong to that context, and all79/911/1113 pairs must be allowed using the SAME Q9 and SAME Q11 occurrences.",
      shared_V:"That identical V key selects its own inherited_lower_support.v_to_q5 entry in the complete upper result.",
      lower:"Choose SAME Q5 then SAME Q3 then SAME Q1 original occurrences from the exact saved57/35/13 continuation lists and full companion decisions.",
      no_marginal_substitution:true,no_cross_level_endpoint_equality:true,no_cartesian_full_path_expansion:true,
      Q1_orphan_removal_is_not_global_impossibility:true
    },
    index_layout:{
      primary:"Original B/Q9/Q7/Q5 slots and IDs stay fixed, including empty slots.",
      sparse:"Q3/Q1 IDs stay original; position_maps records only current array projection.",
      origin_filter:"Composed original f7cf coordinates.",
      joint_factor_projection:"Composed original a50 coordinates.",
      factor57_projection:"Composed prior88f58 coordinates; its historical input_extended_position remains88f58.",
      upper_factor_projection:"New immediate64710 coordinates.",
      endpoint_registry:"V/Q5 output_link_position addresses this output; position_in_graph64710 and upper_factor_projection.input_link_position preserve the old current link. Older input_link_position remains the inherited88f58 field.",
      upper_origins:"Q9 original kept position remains distinct from Q11/Q13 raw ordinal and retained-array position.",
      Q3_history:"retained_endpoint_indices and retained_word_indices remain their original separate census coordinates.",
      Q1:"All fields, original endpoint pairs, row order and multiplicity in retained queries remain literal."
    },
    counts:{saved_pair79:upper.counts.pair79,saved_pair911:upper.counts.pair911,saved_pair1113:upper.counts.pair1113,
      input_contexts:contextCursor,retained_contexts:liveContexts.length,removed_contexts:deadContexts.length,
      retained_original_occurrences:{V:liveV.size,Q9:liveN.size,Q11:liveE.size,Q13:liveC.size,Q5:liveF.size,Q3:liveT.size}},
    checks:{exact_input_identities:true,all_original_contexts_bound:true,complete_saved_pair_incidence:true,saved_Boolean_support_exact:true,
      same_intermediate_original_keys:true,same_V_lower_continuations:true,all_six_full_relations_required:true,
      contextual_D_Z_explicit:true,legacy_canonical_cache_invariant_not_claimed:true,
      historical_position_domains_distinct:true,original_primary_slots_preserved:true,original_endpoint_rows_preserved:true,
      Q1_whole_query_orphans_only:true,root_reachability_exact:true,monotone_counts_and_complete_removal_accounting:true},
    actions:{new_projection_invocations:1,saved_upper_boolean_pair_rows:p79.rows.length+p911.rows.length+p1113.rows.length,
      old_factor_invocations:0,old_projector_invocations:0,scalar_predicate_evaluations:0,inverse_queries:0,terminal_checker_evaluations:0,census_queries:0,lean_invocations:0,native_actions:0,original_endpoint_calls:0,intake_invocations:0,ref_mutations:0},
    qualification:"This is a necessary contextual graph projection of one already saved upper result. The three lower relations are adopted through that exact result's complete validated inherited support and remain mandatory full companions. No numerical predicate is rerun. Marginal membership does not prove a common full path, physical realization or a Lean finite-cover theorem. Deleted lower nodes are graph orphans, not new global mathematical exclusions."
  };
}