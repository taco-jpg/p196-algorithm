function extendSelectedWords(data,starts,maxSteps){
 const edges=Array.from({length:data.states.length},()=>[]),terms=Array.from({length:data.states.length},()=>[]);
 for(const e of data.edges)edges[e.source].push(e);for(const t of data.terminalRows)terms[t.source].push(t);
 function next(w){
  let paths=[{state:0,output:[]},{state:1,output:[]}];
  for(const q of w.pairs){const out=[];for(const p of paths)for(const e of edges[p.state])if(e.input===q)out.push({state:e.target,output:p.output.concat(e.output)});paths=out;if(paths.length>10000)throw Error("Explicit path bound exceeded");}
  const complete=[];for(const p of paths)for(const t of terms[p.state])if(t.center===w.center)complete.push({pairs:p.output.concat(t.extra===null?[]:[t.extra]),center:t.outputCenter});
  if(complete.length!==1)throw Error("Expected one exact complete transducer path");
  return complete[0];
 }
 function bad(w){const q=w.pairs.concat(w.center===null?[]:[w.center],w.pairs.slice().reverse());return q.every(x=>x<=9)||(q[0]===11&&q.every(x=>x===0||x===11));}
 return starts.map(w=>{const words=[w];let found=bad(w),steps=0;while(!found&&steps<maxSteps){words.push(next(words.at(-1)));steps++;found=bad(words.at(-1));}return{start:w,maxSteps,steps,bad_reached:found,words,status:found?"FINITE_BAD_CHAIN_FOUND_COMPUTATION_ONLY":"NO_BAD_WITHIN_BOUND_NOT_A_SAFETY_CLAIM"};});
}