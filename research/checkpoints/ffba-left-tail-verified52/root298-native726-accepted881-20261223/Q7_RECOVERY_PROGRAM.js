(function recoverSavedQ7EndpointOccurrences(I) {
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const key=x=>JSON.stringify(x);
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  const bit=x=>x===0||x===1;
  const word=x=>Array.isArray(x)&&x.length===10&&x.every(y=>nat(y)&&y<=18);
  const checks=[];
  function check(label,value){if(!value)throw Error(label);checks.push(label);}
  const C=I.chunks,Q=I.queries,P=I.original_plan,A=I.carry_index,S=I.parent_q7;
  const Q5=I.q5_annotations.queries,P5=I.q5_plan,G=I.current_q7,O=I.original_q7;
  const G5=I.current_q5,O5=I.original_q5;
  check("exact query counts",Q.length===2580&&P.inputs.length===2580&&S.length===2580&&G.length===2580&&O.length===2580);
  check("exact Q5 counts",Q5.length===1038&&P5.inputs.length===1038&&G5.length===1038&&O5.length===1038);
  check("ten original annotation chunks",C.length===10&&eq(C.map(x=>x.identity),A.chunks));
  let cursor=0,endpointCount=0,wordCount=0,nonempty=0,duplicates=0;
  const ports={"0,0":0,"0,1":0,"1,0":0,"1,1":0};
  const wordMaps=[];
  for(const c of C){
    check("chunk range "+c.identity.query_start,c.identity.query_start===cursor&&c.identity.query_end>cursor);
    check("chunk count "+cursor,c.queries.length===c.identity.query_end-c.identity.query_start);
    check("chunk plan "+cursor,eq(c.plan,I.carry_plan_identity));
    for(let j=0;j<c.queries.length;j++){
      const n=cursor+j,q=Q[n];
      check("literal query copy "+n,eq(c.queries[j],q));
      check("query identity "+n,q.index===n&&word(q.Z)&&eq(q.Z,P.inputs[n])&&nat(q.epoch)&&Array.isArray(q.roots)&&q.roots.length===2&&q.roots.every(nat));
      check("raw metadata "+n,["original_raw_count","original_unique_count","old_word_count","old_endpoint_count"].every(k=>nat(q[k])));
      const wm=new Map(),seenRows=new Set();
      for(let k=0;k<q.kept_endpoints.length;k++){
        const row=q.kept_endpoints[k];
        check("endpoint shape "+n+"/"+k,Array.isArray(row)&&row.length===3&&word(row[0])&&bit(row[1])&&bit(row[2]));
        const wk=key(row[0]);if(!wm.has(wk))wm.set(wk,{word:row[0],positions:[]});
        wm.get(wk).positions.push(k);
        const rk=key(row);if(seenRows.has(rk))duplicates++;seenRows.add(rk);
        ports[row[1]+","+row[2]]++;endpointCount++;
      }
      const projection=[...wm.values()].map(x=>x.word);
      check("literal word projection "+n,eq(projection,q.kept_words));
      check("saved parent query "+n,S[n].index===n&&eq(S[n].Z,q.Z)&&eq(S[n].V,q.kept_words));
      check("filtered count bounds "+n,q.kept_endpoints.length<=q.old_endpoint_count&&q.old_endpoint_count<=q.original_raw_count&&q.kept_words.length<=q.old_word_count&&q.old_word_count<=q.original_unique_count);
      for(let k=0;k<projection.length;k++)wm.get(key(projection[k])).word_position=k;
      wordMaps.push(wm);wordCount+=q.kept_words.length;if(q.kept_words.length)nonempty++;
    }
    cursor=c.identity.query_end;
  }
  check("complete contiguous coverage",cursor===2580);
  check("index counts",A.statistics.queries===Q.length&&A.statistics.kept_word_occurrences===wordCount&&A.statistics.surviving_queries===nonempty);
  const input5=new Map();
  for(let i=0;i<Q5.length;i++){
    const q=Q5[i];check("Q5 identity "+i,q.index===i&&word(q.Q7)&&eq(q.Q7,P5.inputs[i]));
    check("unique Q5 input "+i,!input5.has(key(q.Q7)));input5.set(key(q.Q7),i);
    check("graph Q5 identities "+i,G5[i].index===i&&O5[i].index===i&&eq(G5[i].Q7,q.Q7)&&eq(O5[i].Q7,q.Q7));
    const savedWords=new Set(q.kept_words.map(key));
    check("original/current Q5 source words "+i,O5[i].Q5.every(x=>savedWords.has(key(x)))&&G5[i].Q5.every(x=>savedWords.has(key(x))));
  }
  const originalLinks=[],currentLinks=[];
  let originalEndpointOccurrences=0,currentEndpointOccurrences=0;
  for(let i=0;i<Q.length;i++){
    const og=O[i],cg=G[i],wm=wordMaps[i];
    check("graph Q7 identity "+i,og.index===i&&cg.index===i&&eq(og.Z,Q[i].Z)&&eq(cg.Z,Q[i].Z));
    check("original word/link projection "+i,eq(og.V,og.V_links.map(x=>x.V)));
    check("current word/link projection "+i,eq(cg.V,cg.V_links.map(x=>x.V)));
    const positions=cg.origin_filter.retained_V_link_positions;
    check("current/source position map "+i,Array.isArray(positions)&&positions.length===cg.V_links.length&&positions.every((x,j)=>nat(x)&&x<og.V_links.length&&(j===0||positions[j-1]<x)));
    const originals=[];
    for(let j=0;j<og.V_links.length;j++){
      const l=og.V_links[j],m=wm.get(key(l.V)),expected7=[8,...l.V.slice(0,9)];
      check("original SAME query word "+i+"/"+j,!!m);
      check("original Q7/Q5 binding "+i+"/"+j,eq(l.Q7,expected7)&&input5.get(key(expected7))===l.q5_query&&nat(l.original_link_position));
      check("original Q5 child count "+i+"/"+j,l.Q5_count===O5[l.q5_query].Q5.length);
      originals.push([j,l.original_link_position,m.word_position,l.q5_query,m.positions.slice()]);
      originalEndpointOccurrences+=m.positions.length;
    }
    const currents=[];
    for(let j=0;j<cg.V_links.length;j++){
      const l=cg.V_links[j],p=positions[j],old=og.V_links[p],m=wm.get(key(l.V));
      check("current inherited link "+i+"/"+j,eq(l.V,old.V)&&eq(l.Q7,old.Q7)&&l.q5_query===old.q5_query&&l.original_link_position===old.original_link_position);
      check("current Q5 child count "+i+"/"+j,l.Q5_count===G5[l.q5_query].Q5.length&&l.Q5_count>0);
      currents.push([j,p,l.original_link_position,m.word_position,l.q5_query,m.positions.slice()]);
      currentEndpointOccurrences+=m.positions.length;
    }
    if(originals.length)originalLinks.push({q7_query:i,links:originals});
    if(currents.length)currentLinks.push({q7_query:i,links:currents});
  }
  const projectedInputs=new Map();
  for(const v of I.parent_unique_V)projectedInputs.set(key([8,...v.slice(0,9)]),true);
  check("Q5 input construction from parent unique V",projectedInputs.size===P5.inputs.length&&P5.inputs.every(x=>projectedInputs.has(key(x))));
  const counts={
    queries:Q.length,nonempty_queries:nonempty,endpoint_occurrences:endpointCount,
    word_occurrences:wordCount,duplicate_triple_occurrences:duplicates,endpoint_port_counts:ports,
    original_graph_V_links:originalLinks.reduce((n,x)=>n+x.links.length,0),
    current_graph_V_links:currentLinks.reduce((n,x)=>n+x.links.length,0),
    original_graph_endpoint_occurrences:originalEndpointOccurrences,
    current_graph_endpoint_occurrences:currentEndpointOccurrences,
    q5_inputs:Q5.length,
    q5_saved_endpoint_occurrences:Q5.reduce((n,x)=>n+x.kept_endpoints.length,0)
  };
  return {
    queries:Q,
    graph_join:{
      original_link_columns:["f7cf_link_position","inherited_original_link_position","saved_kept_word_position","q5_query","saved_kept_endpoint_positions"],
      current_link_columns:["a50_link_position","f7cf_link_position","inherited_original_link_position","saved_kept_word_position","q5_query","saved_kept_endpoint_positions"],
      original:originalLinks,current:currentLinks
    },
    counts,
    structural_checks:{count:checks.length,all_pass:true,labels:checks}
  };
})
