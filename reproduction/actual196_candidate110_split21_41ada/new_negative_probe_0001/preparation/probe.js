function probeUnrecordedCandidateCounterexamples(data,analysis,native,corpus,negativeSources,oldProbes,options){
 const key=w=>JSON.stringify([w.pairs,w.center]),wordSet=new Set(),wordProvenance=new Map();
 function record(w,why){const k=key(w);wordSet.add(k);if(!wordProvenance.has(k))wordProvenance.set(k,why);}
 for(const w of data.allOldWords)record(w,{kind:"retained TwentyState literal"});
 for(const w of native.negatives)record(w,{kind:"retained NativeSamples negative",file:w.source_file,definition:w.definition,git:w.source_git});
 for(const[path,f]of Object.entries(negativeSources)){if(!f.verified)throw Error("unverified retained source");for(const m of f.raw.matchAll(/⟨(\[[^\]]*\]), (none|some \d+)⟩/g))record({pairs:JSON.parse(m[1]),center:m[2]==="none"?null:Number(m[2].slice(5))},{kind:"retained negative-source literal",path,git:f.pin.git_blob});}
 for(const w of corpus.positives.concat(corpus.negatives))record(w,{kind:"retained finite-corpus word"});
 for(const e of corpus.implications){record(e.input,{kind:"retained physical input"});record(e.output,{kind:"retained physical output"});}
 for(const p of oldProbes)for(const w of p.words)record(w,{kind:"retained prior bounded probe",start:p.start});
 const bySource=Array.from({length:data.states.length},()=>[]),terms=Array.from({length:data.states.length},()=>[]);
 data.edges.forEach(e=>bySource[e.source].push(e));data.terminalRows.forEach(t=>terms[t.source].push(t));
 const memo=new Map(),candidateStarts=[],seenStarts=new Set();let savedWitnesses=0;
 function literal(imp){let i=imp.productIndex;const es=[];while(analysis.relation.parent[i]!==-1){es.push(data.edges[analysis.relation.parentEdge[i]]);i=analysis.relation.parent[i];}es.reverse();const t=data.terminalRows[imp.terminalIndex];return{input:{pairs:es.map(e=>e.input),center:t.center},output:{pairs:es.map(e=>e.output).concat(t.extra===null?[]:[t.extra]),center:t.outputCenter}};}
 for(const imp of analysis.relation.implications){const e=literal(imp),k=key(e.input);if(memo.has(k)&&key(memo.get(k).output)!==key(e.output))throw Error("stored physical witness disagreement");if(!memo.has(k)){memo.set(k,{output:e.output,provenance:"retained product witness"});savedWitnesses++;}
  const T=analysis.candidate.terminals;if(!T[Math.floor(imp.from/11)][imp.from%11]||T[Math.floor(imp.to/11)][imp.to%11])continue;
  if(wordSet.has(k)||wordSet.has(key(e.output))||seenStarts.has(k))continue;seenStarts.add(k);candidateStarts.push({...e,productIndex:imp.productIndex,terminalIndex:imp.terminalIndex});
 }
 const starts=candidateStarts.slice(0,options.maxStarts),freshTransitions=[],records=[];let savedStepReuses=0,newStepReuses=0,actualNewSteps=0;
 function next(w){const k=key(w),cached=memo.get(k);if(cached){if(cached.provenance==="retained product witness")savedStepReuses++;else newStepReuses++;return cached.output;}
  let paths=[{state:0,output:[]},{state:1,output:[]}];
  for(const q of w.pairs){const out=[];for(const p of paths)for(const e of bySource[p.state])if(e.input===q)out.push({state:e.target,output:p.output.concat(e.output)});paths=out;if(paths.length>10000)throw Error("explicit path bound exceeded");}
  const finished=[];for(const p of paths)for(const t of terms[p.state])if(t.center===w.center)finished.push({pairs:p.output.concat(t.extra===null?[]:[t.extra]),center:t.outputCenter});
  if(finished.length!==1)throw Error("exact transducer output is not unique");
  const output=finished[0];memo.set(k,{output,provenance:"new bounded probe"});freshTransitions.push({input:w,output});actualNewSteps++;return output;
 }
 function bad(w){const full=w.pairs.concat(w.center===null?[]:[w.center],w.pairs.slice().reverse());return full.every(x=>x<=9)||(full[0]===11&&full.every(x=>x===0||x===11));}
 for(const start of starts){const words=[start.input],seen=new Set();let outcome,prior=null;
  for(let step=0;step<=options.maxSteps;step++){
   const w=words.at(-1),k=key(w);
   if(wordSet.has(k)){outcome="REACHED_RETAINED_WORD_NO_REPLAY";prior=wordProvenance.get(k);break;}
   if(bad(w)){outcome="NEW_FINITE_BAD_CHAIN_FOUND";break;}
   if(seen.has(k)){outcome="NEW_WORD_CYCLE_NOT_A_SAFETY_PROOF";break;}seen.add(k);
   if(step===options.maxSteps){outcome="BOUND_REACHED_NOT_A_SAFETY_PROOF";break;}
   words.push(next(w));
  }
  records.push({start:start.input,selected_saved_witness:start,outcome,prior,steps:words.length-1,words});
 }
 return{schema:"unrecorded-counterexample-negative-probe-v1",options,recorded_literal_words:wordSet.size,saved_product_witnesses:savedWitnesses,eligible_counterexample_starts:candidateStarts.length,selected_starts:starts.length,savedStepReuses,newStepReuses,actualNewSteps,freshTransitions,records,counts:{new_finite_bad_chains:records.filter(x=>x.outcome==="NEW_FINITE_BAD_CHAIN_FOUND").length,retained_word_hits:records.filter(x=>x.outcome==="REACHED_RETAINED_WORD_NO_REPLAY").length,bounded_unresolved:records.filter(x=>x.outcome==="BOUND_REACHED_NOT_A_SAFETY_PROOF").length,cycles:records.filter(x=>x.outcome==="NEW_WORD_CYCLE_NOT_A_SAFETY_PROOF").length},old_physical_or_negative_proof_replays:0,old_probe_replays:0,scope:"Only unrecorded counterexample trajectories. Encountering any retained literal stops that branch. Saved one-step witnesses are reused as data. Computation only until the new Lean source is accepted."};
}