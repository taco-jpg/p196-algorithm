function propagateSavedQ1(q1, q3, graph) {
  "use strict";
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const key = w => w.join(",");
  const assert = (ok,msg) => { if (!ok) throw Error(msg); };
  const reverseLex = (a,b) => {
    for (let i=a.length-1;i>=0;i--) if (a[i]!==b[i]) return a[i]-b[i];
    return 0;
  };
  const ordered = m => [...m.values()].sort(reverseLex);
  const rowKey = row => JSON.stringify(row);
  const endpointOrder = (a,b) => reverseLex(a[0],b[0]) || a[1]-b[1] || a[2]-b[2];
  const word = w => Array.isArray(w) && w.length===10 && w.every(x=>Number.isSafeInteger(x)&&x>=0);
  const mapSlots = (a,label) => {
    assert(Array.isArray(a),label+" array");
    const m=new Map();
    a.forEach((q,i)=>{assert(q.index===i,label+" original index "+i);assert(!m.has(q.index),label+" duplicate index");m.set(q.index,q);});
    return m;
  };
  const m1=mapSlots(q1.queries,"Q1"), m3=mapSlots(q3.queries,"Q3");
  const mb=mapSlots(graph.queries,"B"), m9=mapSlots(graph.q9_outputs,"Q9");
  const m7=mapSlots(graph.q7_outputs,"Q7"), m5=mapSlots(graph.q5_outputs,"Q5");
  assert(q1.schema==="p196-q1-complete-saved-row-census/v1","Q1 schema");
  assert(q3.schema==="p196-q3-complete-annotated-census/v1","Q3 schema");
  assert(graph.schema==="p196-q3-q11-q13-downstream-same-word-propagation/v1","Graph schema");
  assert(q1.queries.length===graph.unique_Q3.length,"Complete Q1 input frontier");
  const byQ3=new Map();
  function validateCensus(q,inputName,label) {
    assert(word(q[inputName]),label+" input word");
    assert(Array.isArray(q.kept_words)&&Array.isArray(q.kept_endpoints),label+" saved row fields");
    const ws=new Set(q.kept_words.map(w=>{assert(word(w),label+" output word");return key(w);}));
    assert(ws.size===q.kept_words.length,label+" duplicate kept word");
    const rs=new Set();
    for(const r of q.kept_endpoints) {
      assert(Array.isArray(r)&&r.length===3&&word(r[0])&&(r[1]===0||r[1]===1)&&(r[2]===0||r[2]===1),label+" endpoint shape");
      assert(ws.has(key(r[0])),label+" endpoint word projection");
      rs.add(key(r[0]));
    }
    assert(rs.size===ws.size&&[...ws].every(k=>rs.has(k)),label+" complete word projection");
  }
  q1.queries.forEach((q,i)=>{
    validateCensus(q,"Q3","Q1:"+i);
    assert(eq(q.Q3,graph.unique_Q3[i]),"Original Q1 input order "+i);
    assert(!byQ3.has(key(q.Q3)),"Duplicate SAME Q3 query");
    byQ3.set(key(q.Q3),q);
  });
  q3.queries.forEach(q=>validateCensus(q,"Q5","Q3:"+q.index));
  for(const q of graph.q5_outputs) {
    assert(eq(q.Q5,q.Q5_links.map(l=>l.Q5)),"Q5 word/link projection");
    for(const l of q.Q5_links) {
      const c=m3.get(l.q3_query);
      assert(c&&eq(c.Q5,l.Q5),"Q5 to Q3 input association");
      assert(l.Q3_count===c.kept_words.length,"Prior Q3 link count");
    }
  }
  for(const q of graph.q7_outputs) {
    assert(eq(q.V,q.V_links.map(l=>l.V)),"V word/link projection");
    for(const l of q.V_links) {
      const c=m5.get(l.q5_query);
      assert(c&&eq(c.Q7,l.Q7)&&eq(l.Q7,[8,...l.V.slice(0,9)]),"V to exact Q7/Q5 input association");
      assert(l.Q5_count===c.Q5.length,"Prior Q5 link count");
    }
  }
  for(const q of graph.q9_outputs) for(const z of q.Z) {
    const c=m7.get(z.q7_query);
    assert(c&&eq(c.Z,z.Z),"D to Z input association");
    assert(z.V_count===c.V.length,"Prior V link count");
  }
  for(const b of graph.queries) for(const c of b.C) for(const d of c.D) {
    const p=m9.get(d.q9_query);
    assert(p&&eq(p.D,d.D)&&eq(p.Z,d.Z)&&d.Z_count===p.Z.length,"B/C/D to exact Q9 association");
  }
  for(const s of graph.extended) for(const e of s.choices) for(const b of e.B) {
    const p=mb.get(b.query_index);
    assert(p&&eq(p.B,b.B)&&b.C_count===p.C.length,"Original S/E/B association");
  }
  function reach(tables,table3,requireNonempty) {
    const B=new Set(),C=new Map(),D=new Map(),Z=new Set(),V=new Map(),Q5=new Map(),Q3=new Map(),Q1=new Map(),EP1=new Map();
    const ids9=new Set(),ids5=new Set(),ids3=new Set(),ids1=new Set();
    for(const s of tables.extended) for(const e of s.choices) for(const b of e.B) B.add(b.query_index);
    for(const bi of B) for(const c of tables.queries[bi].C) {
      C.set(key(c.C),c.C);
      for(const d of c.D) {
        D.set(key(d.D),d.D);ids9.add(d.q9_query);
        for(const z of d.Z) Z.add(z.q7_query);
      }
    }
    for(const zi of Z) for(const l of tables.q7_outputs[zi].V_links) {
      V.set(key(l.V),l.V);ids5.add(l.q5_query);
    }
    for(const i of ids5) for(const l of tables.q5_outputs[i].Q5_links) {
      Q5.set(key(l.Q5),l.Q5);ids3.add(l.q3_query);
    }
    for(const i of ids3) for(const w of table3[i].kept_words) {
      Q3.set(key(w),w);
      const c=byQ3.get(key(w));
      assert(c&&eq(c.Q3,w),"Reachable Q3 has exact original Q1 query");
      if(requireNonempty) assert(c.kept_endpoints.length>0,"No empty Q1 query retained");
      ids1.add(c.index);
    }
    for(const i of ids1) {
      const q=m1.get(i);
      for(const w of q.kept_words) Q1.set(key(w),w);
      for(const r of q.kept_endpoints) EP1.set(rowKey(r),r);
    }
    return {B,C,D,Z,V,Q5,Q3,Q1,EP1,ids9,ids5,ids3,ids1};
  }
  function stats(tables,table3,r) {
    const fourth=Object.fromEntries(Object.keys(graph.statistics.S_by_fourth).map(k=>[k,0]));
    const E=new Set();let SE=0,SEB=0,BC=0,CD=0,DZ=0,ZV=0,VQ5=0;
    for(const s of tables.extended) {
      fourth[s.S[3]]=(fourth[s.S[3]]??0)+1;
      for(const e of s.choices){E.add(key(e.E));SE++;SEB+=e.B.length;}
    }
    for(const i of r.B) for(const c of tables.queries[i].C){BC++;CD+=c.D.length;for(const d of c.D)DZ+=d.Z.length;}
    for(const i of r.Z)ZV+=tables.q7_outputs[i].V_links.length;
    for(const i of r.ids5)VQ5+=tables.q5_outputs[i].Q5_links.length;
    return {
      S:tables.extended.length,S_by_fourth:fourth,E:E.size,B:r.B.size,C:r.C.size,D:r.D.size,Z:r.Z.size,V:r.V.size,
      Q5:r.Q5.size,Q3:r.Q3.size,Q1:r.Q1.size,Q5_queries:r.ids5.size,Q3_queries:r.ids3.size,Q1_queries:r.ids1.size,
      Q1_nonempty_queries:[...r.ids1].filter(i=>m1.get(i).kept_endpoints.length).length,
      Q3_word_occurrences:[...r.ids3].reduce((n,i)=>n+table3[i].kept_words.length,0),
      Q3_endpoint_occurrences:[...r.ids3].reduce((n,i)=>n+table3[i].kept_endpoints.length,0),
      Q1_word_occurrences:[...r.ids1].reduce((n,i)=>n+m1.get(i).kept_words.length,0),
      Q1_endpoint_occurrences:[...r.ids1].reduce((n,i)=>n+m1.get(i).kept_endpoints.length,0),
      unique_Q1_endpoint_rows:r.EP1.size,
      retained_association_edges:{S_E:SE,S_E_B:SEB,B_C:BC,C_D:CD,D_Z_in_B_context:DZ,Z_V:ZV,Q7_Q5:VQ5}
    };
  }
  const beforeReach=reach(graph,q3.queries,false),before=stats(graph,q3.queries,beforeReach);
  for(const k of Object.keys(graph.statistics)) assert(eq(before[k],graph.statistics[k]),"Baseline reachable statistics "+k);
  assert(eq(ordered(beforeReach.Q3),graph.unique_Q3),"Baseline exact reverse-lex Q3 frontier");
  const permit=w=>{const q=byQ3.get(key(w));return !!q&&q.kept_endpoints.length>0;};
  const out3=q3.queries.map(q=>{
    const ei=[],wi=[];
    q.kept_endpoints.forEach((r,i)=>{if(permit(r[0]))ei.push(i);});
    q.kept_words.forEach((w,i)=>{if(permit(w))wi.push(i);});
    return {...q,kept_endpoints:ei.map(i=>q.kept_endpoints[i]),kept_words:wi.map(i=>q.kept_words[i]),
      retained_endpoint_indices:ei,retained_word_indices:wi,
      Q1_links:wi.map(i=>{const w=q.kept_words[i],r=byQ3.get(key(w));return{Q3:w,q1_query:r.index,Q1_count:r.kept_words.length,Q1_endpoint_count:r.kept_endpoints.length};})};
  });
  const out5=graph.q5_outputs.map(q=>{
    const links=q.Q5_links.map((l,i)=>({...l,original_link_position:i,Q3_count:out3[l.q3_query].kept_words.length,Q3_endpoint_count:out3[l.q3_query].kept_endpoints.length})).filter(l=>l.Q3_count>0);
    return {...q,Q5:links.map(l=>l.Q5),Q5_links:links};
  });
  const out7=graph.q7_outputs.map(q=>{
    const links=q.V_links.map((l,i)=>({...l,original_link_position:i,Q5_count:out5[l.q5_query].Q5.length})).filter(l=>l.Q5_count>0);
    return {...q,V:links.map(l=>l.V),V_links:links};
  });
  const out9=graph.q9_outputs.map(q=>({...q,Z:q.Z.map((z,i)=>({...z,original_link_position:i,V_count:out7[z.q7_query].V.length})).filter(z=>z.V_count>0)}));
  const outB=graph.queries.map(b=>({...b,C:b.C.map((c,ci)=>({...c,original_C_position:ci,D:c.D.map((d,di)=>({...d,original_D_position:di,Z:out9[d.q9_query].Z,Z_count:out9[d.q9_query].Z.length})).filter(d=>d.Z_count>0)})).filter(c=>c.D.length>0)}));
  const extended=graph.extended.map((s,si)=>({...s,original_extended_position:si,choices:s.choices.map((e,ei)=>({...e,original_choice_position:ei,B:e.B.map((b,bi)=>({...b,original_B_edge_position:bi,C_count:outB[b.query_index].C.length})).filter(b=>b.C_count>0)})).filter(e=>e.B.length>0)})).filter(s=>s.choices.length>0);
  const intermediate={queries:outB,extended,q9_outputs:out9,q7_outputs:out7,q5_outputs:out5};
  const r=reach(intermediate,out3,true);
  const finalTables={
    queries:outB.map(b=>r.B.has(b.index)?b:{...b,C:[]}),extended,
    q9_outputs:out9.map(q=>r.ids9.has(q.index)?q:{...q,Z:[]}),
    q7_outputs:out7.map(q=>r.Z.has(q.index)?q:{...q,V:[],V_links:[]}),
    q5_outputs:out5.map(q=>r.ids5.has(q.index)?q:{...q,Q5:[],Q5_links:[]})
  };
  const final3=[...r.ids3].sort((a,b)=>a-b).map(i=>out3[i]);
  const final1=[...r.ids1].sort((a,b)=>a-b).map(i=>m1.get(i));
  const after=stats(finalTables,out3,r);
  const discarded={Q3_endpoint_rows_after_word_filter:out3.reduce((n,q)=>n+q.kept_endpoints.length,0),Q3_endpoint_rows_reachable:after.Q3_endpoint_occurrences,
    nonempty_B_before_upper_prune:outB.filter(b=>b.C.length).length,nonempty_Q9_before_upper_prune:out9.filter(q=>q.Z.length).length,
    nonempty_Q7_before_upper_prune:out7.filter(q=>q.V_links.length).length,nonempty_Q5_before_upper_prune:out5.filter(q=>q.Q5_links.length).length,
    reachable_Q9_queries:r.ids9.size,reachable_Q7_queries:r.Z.size,reachable_Q5_queries:r.ids5.size,reachable_Q3_queries:r.ids3.size,reachable_Q1_queries:r.ids1.size};
  const delta=Object.fromEntries(Object.entries(before).filter(([,v])=>typeof v==="number").map(([k,v])=>[k,{before:v,after:after[k],removed:v-after[k]}]));
  for(const q of final3) {
    assert(q.kept_endpoints.every((row,i)=>eq(row,m3.get(q.index).kept_endpoints[q.retained_endpoint_indices[i]])),"Ordered Q3 endpoint subsequence");
    assert(q.kept_words.every((w,i)=>eq(w,m3.get(q.index).kept_words[q.retained_word_indices[i]])),"Ordered Q3 word subsequence");
    assert(q.Q1_links.every(l=>eq(l.Q3,m1.get(l.q1_query).Q3)&&m1.get(l.q1_query).kept_endpoints.length>0),"Final exact SAME Q3 to Q1 links");
  }
  assert(final1.every(q=>m1.get(q.index)===q),"Q1 query records unchanged");
  assert(finalTables.queries.every((q,i)=>q.index===i)&&finalTables.q9_outputs.every((q,i)=>q.index===i)&&finalTables.q7_outputs.every((q,i)=>q.index===i)&&finalTables.q5_outputs.every((q,i)=>q.index===i),"Original primary index slots preserved");
  const rer=reach(finalTables,out3,true);
  assert(eq(stats(finalTables,out3,rer),after),"Upper reachability prune is stable");
  return {
    schema:"p196-q1-upstream-saved-word-propagation/v1",
    status:"COMPUTATIONAL_ONLY_FINITE_LEAN_COVERAGE_PENDING",
    before,after,delta,pruning:discarded,
    ...finalTables,
    q3_queries:final3,q1_queries:final1,
    unique_V:ordered(r.V),unique_Q5:ordered(r.Q5),unique_Q3:ordered(r.Q3),
    unique_Q1:ordered(r.Q1),unique_Q1_endpoint_rows:[...r.EP1.values()].sort(endpointOrder),
    index_layout:{primary_query_arrays:"Original positions/indices retained; unreachable child arrays are empty.",q3_queries:"Reachable subset, ordered by original query index; original indices are not renumbered.",q1_queries:"Reachable complete original records, ordered by original index; endpoint lists are unchanged.",nested_positions:"original_*_position records positions in the exact supplied previous graph.",reverse_lex:"Fixed ten-cell words, numeric ascending comparison from cell9 toward cell0; inherited prior comparator."},
    input_statistics:{complete_Q1:q1.stats,complete_Q3:q3.statistics,prior_graph:graph.statistics},
    inherited_graph_authorities:graph.identities,
    checks:{complete_Q1_original_input_frontier:q1.queries.length,complete_Q3_queries:q3.queries.length,all_original_associations_checked:true,baseline_reachable_counts_exact:true,ordered_endpoint_subsequences_preserved:true,original_Q1_endpoint_lists_unchanged:true,upper_pruning_stable:true,unrelated_endpoint_equalities_added:false},
    actions:{saved_data_join_invocations:1,inverse_queries:0,checker_calls:0,census_queries:0,prior_program_execution:0,lean:0,native:0,original_endpoint:0,intake:0},
    qualification:"Only exact SAME-word necessary-condition links are propagated. Q3 endpoints are retained without comparing them to Q1 endpoint carries. Existing Q11/Q13 associations are inherited literally. No globally compatible carry witness, physical realization, Lean finite coverage, or P196 conclusion is claimed."
  };
}
