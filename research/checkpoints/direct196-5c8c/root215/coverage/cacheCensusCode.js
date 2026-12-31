function analyzeCachedCoverage(cacheTexts,runEighth,historyInitial){
 const nodes={},duplicates=[],integrity=[];
 for(const text of cacheTexts){const j=JSON.parse(text),rows=j.nodes??j.added;integrity.push({schema:j.schema,rows:rows.length});for(const n of rows){const k=n.word.join(",");if(nodes[k])duplicates.push(k);nodes[k]=n;}}
 const badRows=[];for(const n of Object.values(nodes)){
  const all=n.all.map(w=>w.join(",")).sort(),parts=[...n.edges,...n.blocked].map(w=>w.join(",")).sort();
  if(n.word.length!==7||n.all.some(w=>w.length!==7)||n.fast_slow_agree!==true||JSON.stringify(all)!==JSON.stringify(parts))badRows.push(n.word);
 }
 const root=[1,7,7,8,14,14,9];let layer=[root],layers=[],missing=[],seen=new Set();
 for(let depth=0;depth<=13;depth++){
  const next=new Map(),miss=[];let known=0,closed=0;
  for(const w of layer){const k=w.join(",");seen.add(k);const n=nodes[k];if(!n){miss.push(w);continue;}known++;if(n.edges.length===0)closed++;for(const e of n.edges)next.set(e.join(","),e);}
  layers.push({depth,words:layer.length,known,missing:miss,closed,next_unique:next.size});
  missing.push(...miss.map(word=>({depth,word})));layer=[...next.values()];
 }
 const unrestricted=runEighth(nodes,root,null,13),added_history=runEighth(nodes,root,historyInitial,13);
 return{schema:"P196_CACHED_EIGHTH_COVERAGE_DIAGNOSTIC_V1",status:"COMPUTATIONAL_ONLY_UNCOMPILED",cache_nodes:Object.keys(nodes).length,duplicates,badRows,original_row_counts:integrity.map(x=>x.rows),raw_coverage:{root,layers,missing,unique_seen:seen.size,complete_depth:6,first_missing_depth:7,later_layers:"Only the slice continuing through cached rows; missing branches remain unresolved."},unrestricted,added_history,qualifications:["Only existing literal seven-key rows are traversed.","The recorded all/edges/blocked partition and fast_slow_agree flags are read, not independently re-proved.","The filter is the existing original4194 head filter; actual-time use requires that invariant at every relevant predecessor time.","Both eighth-state projections require coordinate7 room on every visited physical row; enough actual clock and width must be established before an actual-history conclusion.","No inverse, original invariant, or native proof is replayed. Empty cached continuation atdepth13 does not close the532 or850 missing live frontier words."]};
}
