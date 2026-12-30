function auditSavedZ3(data,H){
 const checks=[],stages=[];
 const yes=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);};
 const key=q=>JSON.stringify(q),bounds=q=>q.every(x=>Number.isInteger(x)&&x>=0&&x<=18);
 const stages0=data.guarded_stages;
 yes("phases_20_through_35_exact",key(stages0.map(x=>x.phase))===key(Array.from({length:16},(_,i)=>20+i)));
 yes("seed_prefix_literal",key(data.source_prefix)===key([12,15,9,3,3,14,2,16,15,15,9,3]));
 yes("seed_all19_values_once",key(stages0[0].states)===key(Array.from({length:19},(_,v)=>data.source_prefix.concat(v))));
 yes("diagnostic_width13",data.width_required===13);
 let edgeCount=0;
 for(let i=0;i<stages0.length;i++){
  const s=stages0[i],rows=s.states,depth=13-Math.floor((s.phase-17)/4);
  const actualDepth=i===0?13:rows[0].length;
  const set=new Set(rows.map(key)),edges=s.edges||[];
  yes("phase"+s.phase+"_unique",set.size===rows.length);
  yes("phase"+s.phase+"_bounded",rows.every(bounds));
  yes("phase"+s.phase+"_same_depth",rows.every(q=>q.length===actualDepth));
  if(i){
   const prevSet=new Set(stages0[i-1].states.map(key));
   yes("phase"+s.phase+"_recorded_edge_source_and_bit",edges.every(e=>prevSet.has(key(e.src))&&(e.c===0||e.c===1)));
   yes("phase"+s.phase+"_recorded_edge_targets_inside",edges.every(e=>set.has(key(e.dst))));
   const reached=new Set(edges.map(e=>key(e.dst)));
   yes("phase"+s.phase+"_all_saved_rows_reached",rows.every(q=>reached.has(key(q))));
  }else yes("phase20_no_incoming_edge_record",edges.length===0);
  stages.push({phase:s.phase,source_count:rows.length,depth:actualDepth,incoming_saved_edge_count:edges.length,rows_identity:H.pin(key(rows)+"\n"),saved_edges_identity:H.pin(key(edges)+"\n")});
  edgeCount+=edges.length;
 }
 const f=data.unfiltered_final,fs=new Set(f.states.map(key)),prev=new Set(stages0[15].states.map(key));
 yes("unfiltered36_740_unique_rows",f.states.length===740&&fs.size===740);
 yes("unfiltered36_depth9_bounded",f.states.every(q=>q.length===9&&bounds(q)));
 const fifths=[...new Set(f.states.map(q=>q[4]))].sort((a,b)=>a-b);
 yes("unfiltered36_fifths_0_9_13",key(fifths)===key([0,9,13])&&key(f.fifths)===key(fifths));
 yes("unfiltered36_754_recorded_edges",f.edges.length===754);
 yes("unfiltered36_recorded_sources_and_bits",f.edges.every(e=>prev.has(key(e.src))&&(e.c===0||e.c===1)));
 yes("unfiltered36_targets_inside",f.edges.every(e=>fs.has(key(e.dst))));
 const reach=new Set(f.edges.map(e=>key(e.dst)));
 yes("unfiltered36_all_rows_reached",f.states.every(q=>reach.has(key(q))));
 yes("guarded36_empty_under_fifth15",f.states.every(q=>q[4]!==15));
 yes("2111_saved_source_rows",stages.reduce((a,s)=>a+s.source_count,0)===2111);
 yes("3468_saved_incoming_edges",edgeCount===3468);
 return {schema:"p196-z3-saved-record-provenance-v1",status:"PASS_SAVED_RECORD_COMPARISON_ONLY",checks,check_count:checks.length,stages,
 unfiltered_final:{phase:36,rows:740,depth:9,saved_edges:754,fifths,rows_identity:H.pin(key(f.states)+"\n"),saved_edges_identity:H.pin(key(f.edges)+"\n")},
 final_finite_tree:{phase:36,rows:0,reason:"The finite target guard retains the original actual phase36 fifth=15 premise. All 740 head-valid rows remain in the original diagnostic; none is relabeled as accepted."},
 transition_recomputations:0,census_executions:0,lean_invocations:0,
 qualification:"This audit compares retained literal rows and previously recorded edge endpoints. It does not evaluate partialRaw, partialEdgeB, or any transition model."};
}
