// Data-only analysis of immutable saved predecessor rows.
// No inverse generator, predecessor query, orbit computation, network, or native process.
// Input rows must come from the four frozen batches and the four-row single ray.
export function analyseSavedRankGraph(input) {
  const key = p => p.join(",");
  const by = new Map(), provenance = new Map(), errors = [];
  for (const batch of input.batches) for (const row of batch.rows) {
    const k = key(row.target);
    if (by.has(k)) errors.push({kind:"duplicate_target",target:k});
    else { by.set(k,row); provenance.set(k,batch.name); }
    const sources = [...new Set(row.rows.map(r=>key(r.source)))];
    if (JSON.stringify(sources)!==JSON.stringify(row.sources))
      errors.push({kind:"deduplicated_sources_mismatch",target:k});
  }
  let portRows = 0, columnChecks = 0;
  for (const [k,row] of by) for (const r of row.rows) {
    portRows++;
    if (r.source.length!==5 || r.low.length!==6 || r.back.length!==6 ||
        r.source[0]===0 || r.source.some(x=>!Number.isInteger(x)||x<0||x>18) ||
        ![0,1].includes(r.carry) || r.low[0]!==0 || r.back[0]!==r.carry ||
        r.low.concat(r.back).some(x=>x!==0 && x!==1)) {
      errors.push({kind:"port_domain",target:k,row:r}); continue;
    }
    for(let i=0;i<5;i++){
      columnChecks++;
      const a=r.source[i], l=r.low[i], b=r.back[i+1];
      const emit = r.carry===0 ? (a+l)%10+(a+b)%10 :
        i===0 ? 1+(a+l)%10 : (a+l)%10+(r.source[i-1]+r.back[i])%10;
      if(Math.floor((a+l)/10)!==r.low[i+1] ||
         Math.floor((a+b)/10)!==r.back[i] || emit!==row.target[i])
        errors.push({kind:"port_equation",target:k,index:i,row:r,emit});
    }
  }
  const closed = new Map();
  for(const r of input.closedRows){
    const k=key(r.word);
    if(closed.has(k) && closed.get(k)!==r.rank)
      errors.push({kind:"closed_rank_conflict",target:k});
    closed.set(k,r.rank);
  }
  let closedEdges=0;
  for(const [k,rank] of closed){
    const row=by.get(k);
    if(!row){errors.push({kind:"closed_target_missing",target:k});continue;}
    const missing=row.sources.filter(s=>!closed.has(s));
    if(missing.length){errors.push({kind:"closed_child_missing",target:k,missing});continue;}
    closedEdges+=row.sources.length;
    const expected=row.sources.length?1+Math.max(...row.sources.map(s=>closed.get(s))):0;
    if(expected!==rank)errors.push({kind:"closed_rank_equation",target:k,rank,expected});
  }
  const memo=new Map(), active=new Set(), stack=[], cycles=[];
  function visit(k){
    if(memo.has(k))return memo.get(k);
    if(active.has(k)){cycles.push([...stack.slice(stack.indexOf(k)),k]);return null;}
    active.add(k);stack.push(k);
    const row=by.get(k);
    let best={length:0,path:[k],termination:row?"known_empty":"unexpanded"};
    for(const s of row?.sources||[]){
      const p=visit(s); if(!p)continue;
      if(p.length+1>best.length)best={length:p.length+1,path:[k,...p.path],termination:p.termination};
    }
    stack.pop();active.delete(k);memo.set(k,best);return best;
  }
  const longest=input.roots.map(p=>{const root=key(p);return{root,...visit(root)};});
  if(cycles.length)errors.push({kind:"saved_graph_cycles",cycles});
  const secondMemo=new Map();
  function withNew(k){
    if(secondMemo.has(k))return secondMemo.get(k);
    const row=by.get(k);
    let best=provenance.get(k)==="fourth"?{length:0,path:[k],termination:row?"known_empty":"unexpanded"}:null;
    for(const s of row?.sources||[]){
      const p=provenance.get(k)==="fourth"?memo.get(s):withNew(s);
      if(p && (!best || p.length+1>best.length))
        best={length:p.length+1,path:[k,...p.path],termination:p.termination};
    }
    secondMemo.set(k,best);return best;
  }
  const longestUsingFourth=cycles.length?[]:input.roots.map(p=>{const root=key(p);return{root,...withNew(root)};});
  const acceptedRanks=new Map(input.acceptedRankNodes.map(r=>[key(r.word),r.rank]));
  const cycleEntries=new Set(input.acceptedCycleEntries.map(key));
  const reachable=input.roots.map(p=>{
    const root=key(p), seen=new Set(), todo=[root];
    while(todo.length){const k=todo.pop();if(seen.has(k))continue;seen.add(k);todo.push(...(by.get(k)?.sources||[]));}
    return {root,known_words:seen.size,expanded_rows:[...seen].filter(k=>by.has(k)).length,
      unexpanded_frontier:[...seen].filter(k=>!by.has(k)),
      accepted_rank_hits:[...seen].filter(k=>acceptedRanks.has(k)).map(k=>({word:k,rank:acceptedRanks.get(k)})),
      accepted_cycle_entry_hits:[...seen].filter(k=>cycleEntries.has(k))};
  });
  function pathRows(p){
    return p.path.slice(0,-1).map((target,i)=>{
      const source=p.path[i+1], row=by.get(target);
      const ports=row.rows.filter(r=>key(r.source)===source);
      if(!ports.length)errors.push({kind:"missing_path_port",target,source});
      return{target:target.split(",").map(Number),source:source.split(",").map(Number),
        origin:provenance.get(target),selected_port:ports[0],all_matching_ports:ports};
    });
  }
  const paths=longest.map(p=>({...p,exact_port_rows:pathRows(p)}));
  const fourthPaths=longestUsingFourth.map(p=>({...p,exact_port_rows:p.path?pathRows(p):[]}));
  const result={schema:"r93-saved-fourth-pass-rank-analysis-v1",
    status:errors.length?"FAILED_DATA_VALIDATION":"PASS_SAVED_DATA_ANALYSIS_NOT_LEAN_VERIFIED",
    execution:{inverse_queries:0,native_processes:0,accepted_proof_replays:0},
    statistics:{expanded_rows:by.size,port_rows:portRows,column_checks:columnChecks,
      closed_rows:closed.size,closed_edge_checks:closedEdges,
      maximum_closed_rank:Math.max(...closed.values()),cycles:cycles.length},
    errors,cycles,roots:reachable,maximum_explicit_paths:paths,
    maximum_explicit_paths_using_fourth:fourthPaths,
    finite110:{anchor:50,Q:{future_gap:4,maximum_usable_rank:56,known_path_lower_bound:longest[1].length},
      S:{future_gap:7,maximum_usable_rank:53,known_path_lower_bound:longest[0].length},
      saved_paths_force_failure:longest[1].length>56||longest[0].length>53,
      limitation:"No upper bound on the complete predecessor graph is established. A finite checked certificate is neither constructed nor ruled out."}};
  return result;
}
export function renderFourthRowResearch(rows) {
  const word=p=>"["+p.join(",")+"]";
  const header="import P196.Agent104P620Witness.PrefixInverse\n\n/-!\nUNCOMPILED research checkpoint, excluded from the verified source tree.\nExactly the 256 new target rows from immutable fourth-pass data\nf19853f426705e644f6c3a6234235b9aa7d51ec8 are represented below.\nEach closed Boolean conjunction checks both inclusions between the original\nprefixPredecessors output and the saved deduplicated source list.\nOrder and duplicate terminal-carry witnesses are deliberately immaterial.\nThe original relation overapproximates physical decimal histories.\nNo root closure, accepted rank, whole-word cycle, or P196 result is asserted.\nNo new predecessor query was made to generate this source.\n-\/\nnamespace P196.Actual196NongrowthAdjacency.TenEightTenFiveRankFourthRowsResearch\nopen SevenColumn\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 20000\nset_option maxHeartbeats 8000000\n\n";
  const parts=rows.map((row,i)=>{
    const target=word(row.target),expected="["+row.sources.map(s=>word(s.split(",").map(Number))).join(",")+"]";
    return "-- Saved target "+target+"; "+row.sources.length+" distinct source words.\n"+
      "private theorem row_"+String(i).padStart(3,"0")+" :\n"+
      "    (prefixPredecessors "+target+").all\n"+
      "      (fun q => ("+expected+" : List (List Nat)).contains q) = true ∧\n"+
      "    ("+expected+" : List (List Nat)).all\n"+
      "      (fun q => (prefixPredecessors "+target+").contains q) = true := by\n"+
      "  decide\n";
  });
  return header+parts.join("\n")+"\nend P196.Actual196NongrowthAdjacency.TenEightTenFiveRankFourthRowsResearch\n";
}
