function lookupNew36(inputs, boundary, H) {
  const start=Date.now(), progress={stage:"INPUT_PINS",completed_queries:0,results:[]};
  const fail=m=>{throw new Error(m);};
  const norm=s=>s.replace(/\s+/g,"");
  const budget=()=>{if(Date.now()-start>boundary.limits.wall_ms)fail("WALL_LIMIT");};
  try {
    const docs=new Map(inputs.map(d=>[d.pin.git_blob,d]));
    if(inputs.length!==boundary.inputs.length||docs.size!==inputs.length)fail("INPUT_COUNT_OR_DUPLICATE");
    let bytes=0;
    for(const pin of boundary.inputs) {
      const d=docs.get(pin.git_blob);
      if(!d||JSON.stringify(H.pin(d.text))!==JSON.stringify({git_blob:pin.git_blob,bytes:pin.bytes,sha256:pin.sha256}))fail("INPUT_PIN");
      bytes+=pin.bytes;budget();
    }
    if(bytes>boundary.limits.input_bytes)fail("INPUT_BYTES");
    const data=JSON.parse(docs.get(boundary.data.git_blob).text), api=JSON.parse(docs.get(boundary.lookup_api.git_blob).text);
    if(data.schema!=="p196-code1-third-new-head27-result-v1"||data.status!=="COMPLETE")fail("DATA_IDENTITY");
    if(data.scope.from!==27||data.scope.to!==36||data.scope.initial_depth!==12||data.scope.final_depth!==10)fail("DATA_SCOPE");
    const layers=data.layers.filter(x=>x.phase===36);
    if(layers.length!==1||layers[0].depth!==10||layers[0].rows.length!==36)fail("ENDPOINT_COUNT");
    const rows=layers[0].rows;
    if(new Set(rows.map(q=>JSON.stringify(q))).size!==36||!rows.every(q=>q.length===10&&q.every(n=>Number.isInteger(n)&&n>=0&&n<=18)))fail("ENDPOINT_LITERALS");
    const called=name=>{
      const rs=api.called.filter(r=>r.qualified_name===name);
      if(rs.length!==1)fail("API_UNIQUE:"+name);
      const r=rs[0],d=docs.get(r.source.git_blob);
      if(!d||d.text.indexOf(r.full)<0||d.text.indexOf(r.full,d.text.indexOf(r.full)+1)>=0)fail("API_FULL_TEXT:"+name);
      return {r,d,start:d.text.indexOf(r.full)};
    };
    progress.stage="EXACT_JOIN_BINDINGS";
    for(const join of boundary.joins) {
      const {r}=called(join.qualified_name);
      if(norm(r.full)!==norm(join.expected_full))fail("JOIN_BODY:"+join.qualified_name);
    }
    const memberships=new Map(), leafCounts=[];
    let totalNodes=0,totalTokens=0;
    progress.stage="LITERAL_TREE_PARSE";
    for(const leaf of boundary.leaves) {
      const {r,d,start:declStart}=called(leaf);
      const sep=r.full.indexOf(":=");if(sep<0)fail("TREE_SEPARATOR");
      const body=r.full.slice(sep+2);let at=0,leafNodes=0;
      const skip=()=>{while(at<body.length&&/\s/.test(body[at]))at++;};
      const expect=s=>{skip();if(body.slice(at,at+s.length)!==s)fail("TREE_TOKEN:"+leaf+":"+at);at+=s.length;totalTokens++;if(totalTokens>boundary.limits.tokens)fail("TOKEN_LIMIT");};
      const parseRow=()=>{
        skip();const begin=at;expect("[");const q=[];
        skip();if(body[at]!=="]")while(true) {
          skip();const m=/^\d+/.exec(body.slice(at));if(!m)fail("ROW_DIGIT");
          const n=Number(m[0]);if(n>18)fail("ROW_BOUND");q.push(n);at+=m[0].length;totalTokens++;
          skip();if(body[at]===","){expect(",");continue;}break;
        }
        expect("]");if(q.length!==10)fail("ROW_DEPTH");
        return {q,source_char_start:declStart+sep+2+begin,source_char_end:declStart+sep+2+at};
      };
      const parsed=[];
      const parse=(depth)=>{
        budget();if(depth>boundary.limits.recursion_depth)fail("DEPTH_LIMIT");
        skip();if(body[at]==="("){expect("(");parse(depth+1);expect(")");return;}
        if(body.slice(at,at+6)===".empty"){expect(".empty");return;}
        if(body.slice(at,at+5)!==".node")fail("TREE_CONSTRUCTOR");
        expect(".node");parse(depth+1);const item=parseRow();parsed.push(item);leafNodes++;totalNodes++;
        if(totalNodes>boundary.limits.provider_nodes)fail("NODE_LIMIT");
        parse(depth+1);
      };
      parse(0);skip();if(at!==body.length)fail("TREE_TRAILING_TEXT");
      parsed.forEach((item,ordinal)=>{
        const key=JSON.stringify(item.q),loc={qualified_tree:leaf,member_ordinal:ordinal,source:d.pin,source_char_start:item.source_char_start,source_char_end:item.source_char_end};
        const xs=memberships.get(key)||[];xs.push(loc);memberships.set(key,xs);
      });
      leafCounts.push({qualified_tree:leaf,nodes:leafNodes,source:d.pin});
    }
    progress.stage="FIXED36_LITERAL_LOOKUP";
    for(let i=0;i<36;i++) {
      budget();const row=rows[i],locators=memberships.get(JSON.stringify(row))||[];
      progress.results.push({endpoint_index:i,row,covered:locators.length>0,provider_locators:locators});
      progress.completed_queries++;
    }
    const covered=progress.results.filter(r=>r.covered),missing=progress.results.filter(r=>!r.covered);
    const result={schema:"p196-code1-new36-earlier-provider-lookup-v1",status:"COMPLETE_LITERAL_MEMBERSHIP_ONLY",boundary:boundary.identity,data:boundary.data,lookup_api:boundary.lookup_api,provider:"W20ScalarT240.Terminal22Preimage171Earlier.oneTree36",counts:{endpoints:36,covered:covered.length,missing:missing.length,provider_nodes:totalNodes,distinct_provider_rows:memberships.size,leaf_trees:leafCounts.length,tokens:totalTokens},leaf_counts:leafCounts,results:progress.results,covered_rows:covered.map(r=>r.row),missing_rows:missing.map(r=>r.row),elapsed_ms:Date.now()-start,qualification:{temporal_or_physical_evaluations:0,classifier_calls:0,old_lookups_repeated:0,Lean_or_native_invocations:0,all_misses_retained:true,actual_cap_existence_claim:false}};
    if(H.utf8(JSON.stringify(result)).length>boundary.limits.result_bytes)fail("RESULT_BYTES");
    budget();return result;
  } catch(e) {
    return {schema:"p196-code1-new36-earlier-provider-lookup-v1",status:"FAILED_RETAINED_PARTIAL_NOT_ADOPTED",error:String(e),progress,elapsed_ms:Date.now()-start,complete_membership_claim:false,no_retry:true};
  }
}
