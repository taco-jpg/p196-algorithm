function probeSavedCurrentViolation(data,start,knownPhysical,knownNegatives,knownPositives,retainedWords,options){
 const key=w=>JSON.stringify([w.pairs,w.center]),negative=new Set(knownNegatives.map(key)),positive=new Set(knownPositives.map(key)),old=new Set(retainedWords.map(key)),memo=new Map();
 for(const a of knownPhysical){const input={pairs:a[0],center:a[1]},output={pairs:a[2],center:a[3]};if(memo.has(key(input))&&key(memo.get(key(input)))!==key(output))throw Error("Retained successor disagreement");memo.set(key(input),output);}
 const edges=Array.from({length:data.states.length},()=>[]),terms=Array.from({length:data.states.length},()=>[]);for(const e of data.edges)edges[e.source].push(e);for(const t of data.terminalRows)terms[t.source].push(t);
 const words=[start],newEdges=[],reusedEdges=[],seen=new Set();let outcome=null,hit=null;
 function bad(w){const full=w.pairs.concat(w.center===null?[]:[w.center],w.pairs.slice().reverse());return full.every(x=>x<=9)||(full[0]===11&&full.every(x=>x===0||x===11));}
 function next(w){const k=key(w);if(memo.has(k)){const output=memo.get(k);reusedEdges.push({input:w,output});return output;}
  let paths=[{state:0,output:[]},{state:1,output:[]}];for(const q of w.pairs){const fresh=[];for(const p of paths)for(const e of edges[p.state])if(e.input===q)fresh.push({state:e.target,output:p.output.concat(e.output)});paths=fresh;if(paths.length>10000)throw Error("Explicit transducer branch bound");}
  const finished=[];for(const p of paths)for(const t of terms[p.state])if(t.center===w.center)finished.push({pairs:p.output.concat(t.extra===null?[]:[t.extra]),center:t.outputCenter});
  if(finished.length!==1)throw Error("Successor not uniquely determined");memo.set(k,finished[0]);newEdges.push({input:w,output:finished[0]});return finished[0];
 }
 for(let i=0;i<=options.maxSteps;i++){const w=words.at(-1),k=key(w);if(negative.has(k)||positive.has(k)||(i>0&&old.has(k)&&!memo.has(k))){outcome=negative.has(k)?"REACHED_RETAINED_NEGATIVE":positive.has(k)?"REACHED_RETAINED_POSITIVE":"RETAINED_LEAF_WITHOUT_SAVED_SUCCESSOR";hit=w;break;}
  if(bad(w)){outcome="NEW_FINITE_BAD_CHAIN";break;}if(seen.has(k)){outcome="CYCLE_NOT_A_SAFETY_PROOF";break;}seen.add(k);if(i===options.maxSteps){outcome="BOUND_REACHED_NOT_A_SAFETY_PROOF";break;}words.push(next(w));}
 return{schema:"saved-current-violation-probe-v2",start,options,outcome,hit,steps:words.length-1,words,new_physical_edges:newEdges,reused_physical_edges:reusedEdges,old_proof_calls:0,successor_evaluations:newEdges.length,saved_successor_reuses:reusedEdges.length,scope:"Follow complete retained successor data without reevaluation. Stop at a retained negative, positive, or retained leaf without a saved successor. Only uncached successors of fresh words may be evaluated; bounded non-Bad output is not infinite safety.",p196:"UNRESOLVED"};
}
