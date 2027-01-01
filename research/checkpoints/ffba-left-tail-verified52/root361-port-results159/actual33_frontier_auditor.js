function inspectSavedActualFrontier(F,D,input,originalNextWord){
 const next=(0,eval)("("+originalNextWord+")"),checks=[];
 const check=(name,pass,evidence)=>{checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});if(!pass)throw Error(name);};
 const decode=w=>({pairs:[...w.slice(0,-1)].map(c=>c.charCodeAt(0)-97),center:w.endsWith("A")?null:2*(w.charCodeAt(w.length-1)-66)});
 const full=w=>{const d=decode(w);return [...d.pairs,...(d.center===null?[]:[d.center]),...d.pairs.slice().reverse()];};
 const value=w=>full(w).reduceRight((n,x)=>n*10n+BigInt(x),0n);
 const reverse=n=>BigInt([...n.toString()].reverse().join(""));
 const ready=w=>{const q=full(w),d=decode(w);return q.length>0&&q[0]>0&&q.every(x=>x>=0&&x<=18&&Number.isInteger(x))&&q.every((x,i)=>x===q[q.length-1-i])&&(d.center===null||d.center%2===0);};
 const carry8=w=>{let s=input.carry.start;for(const q of decode(w).pairs)s=input.carry.table[s][q<9?0:q===9?1:2];return s;};
 check("exact selected full candidate",F.candidate==="Full six-coordinate depth-two weighted raw-prefix observer times carry8, exact center and pair count");
 check("exact saved complete count",F.fibres.length===41&&F.processed===41);
 check("every saved fibre locally complete",F.fibres.every(x=>x.complete===true));
 const byWord=new Map();
 for(let i=0;i<F.fibres.length;i++){
  const f=F.fibres[i];
  check("fibre "+i+" representative present",f.words.includes(f.representative));
  check("fibre "+i+" exact count and center",f.words.every(w=>w.length-1===f.count&&w.charCodeAt(w.length-1)-65===f.slot));
  for(const w of f.words){check("unique saved class "+w,!byWord.has(w));byWord.set(w,i);}
 }
 let word="hK",n=196n;const trace=[];let missing=null;
 for(let stage=0;stage<=F.fibres.length;stage++){
  check("stage "+stage+" exact full coefficient value",value(word)===n+reverse(n));
  check("stage "+stage+" original admissibility",ready(word));
  const index=byWord.get(word);
  const state={stage,word,pairs:decode(word).pairs,center:decode(word).center,pair_count:word.length-1,slot:word.charCodeAt(word.length-1)-65,carry8:carry8(word),original_numeric_input:n.toString(),full_coefficient_value:value(word).toString()};
  if(index===undefined){missing={...state,predecessor:trace.at(-1)?.word};break;}
  const f=F.fibres[index],out=next(word),edge=F.rows.find(r=>r.input===word);
  check("stage "+stage+" saved exact physical edge",edge&&edge.output===out&&edge.inputCount===f.count&&edge.outputCount===out.length-1);
  trace.push({...state,fibre_index:index,representative:f.representative,full_class_size:f.words.length,full_observer_state:f.full_observer_state,source_cell_key:edge.source,output:out,output_cell_key:edge.target});
  n+=reverse(n);word=out;
 }
 check("a first absent complete class was reached",missing!==null);
 const later=trace.filter(x=>x.stage>32);
 const gapQueue=F.continuation.queue.map((w,i)=>({word:w,index_zero_based:i})).filter(x=>x.word===missing.word);
 const knownEdge=F.rows.find(r=>r.input===missing.predecessor&&r.output===missing.word);
 check("exact first gap at original stage33",missing.stage===33&&missing.word==="holikpljI"&&missing.predecessor==="qqengjchA");
 check("missing word is not any word in a saved complete fibre",!byWord.has(missing.word));
 check("no completed later actual class",later.length===0);
 check("existing queued gap is unique",gapQueue.length===1);
 check("target cell counts preserve center and carry",knownEdge?.target===`${missing.pair_count}/${missing.slot}/${missing.carry8}/23683`);
 check("current queue cursor precedes missing target",gapQueue[0].index_zero_based>=F.continuation.next_index);
 const tenPath=trace.filter(x=>x.stage>=23).map(x=>x.word).concat([missing.word]);
 check("exact ten-step actual H10 witness",tenPath.length===11&&tenPath.slice(0,-1).every((w,i)=>next(w)===tenPath[i+1])&&value(tenPath[0])%11n===0n);
 const firstClass=F.fibres.find(f=>f.representative==="qqengjchA");
 check("first39 kept as existing reviewed fibre",firstClass?.words.length===39);
 const savedH10=D.records.map(r=>({word:r.word,layer:r.layers.find(l=>l.depth===10)}));
 check("saved eight records already include exact complete H10 layer",savedH10.length===8&&savedH10.every(r=>r.layer?.complete===true));
 const laterCompleted=F.fibres.map((f,i)=>({index_zero_based:i,representative:f.representative,words:f.words,size:f.words.length})).filter(x=>x.index_zero_based>32);
 return {
  schema:"B537_SAVED_41_ACTUAL_ORBIT_H10_FRONTIER_AUDIT_V1",
  status:"COMPLETE_BOUNDED_CACHE_ONLY_AUDIT",
  saved_fibre_count:41,actual_complete_classes:trace.length,actual_path:trace,
  first_missing:{...missing,queue_index_zero_based:gapQueue[0].index_zero_based,existing_target_cell_key:knownEdge.target,report_local_full_observer_state:23683},
  later_actual_complete_classes:later,additional_H10_winnowing:[],
  later_saved_classes_outside_this_actual_prefix:laterCompleted,
  H10_existing_evidence:{parent_sets_retained:D.parent_dag.length,parent_edges_retained:D.physical_forward_checks,existing_eight_depth10_results:savedH10.map(r=>({word:r.word,valid_count:r.layer.valid_count,valid_words:r.layer.valid_words})),first39_membership_recomputed:false,new_fibre_H10_membership_classifications:0,new_positive_actual_path_witnesses:1},
  extra_finite_certificate_data:{same_original_ten_step_witness:tenPath,source_stage:23,target_stage:33,source_full_coefficient_value:value(tenPath[0]).toString(),source_mod11:Number(value(tenPath[0])%11n),purpose:"Concrete positive H10 witness for the missing target, using only the saved actual path. Integration belongs to B581's generic H10 certificate."},
  checks,comparisons:checks.length,failures:checks.filter(x=>!x.pass),
  resource_scope:{new_parent_sets:0,new_parent_edges:0,inverse_fibre_calls:0,weighted_observer_runs:0,global_census_runs:0,native_invocations:0},
  qualification:"All results are finite computational evidence. Saved fibre completeness is adopted from the exact Root report. The first39 H10 classification is not recomputed. No later completed actual fibre exists before the new target. No original196 safety or CountEscape conclusion is asserted."
 };
}
