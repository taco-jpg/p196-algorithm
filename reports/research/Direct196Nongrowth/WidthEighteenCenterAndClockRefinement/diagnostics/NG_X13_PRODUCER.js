return function analyzeNGWidth18(keep,quads){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const step=q=>{let c=0;const e=q.map(x=>{const y=x+c;c=Math.floor(y/10);return y%10;});const overflow=c;if(c)e.push(c);return{word:e.map((x,i)=>x+e[e.length-1-i]),overflow};};
 const rows=[];for(const[W,X]of keep){const [M,S,V]=quads.find(q=>eq(q[3],W));for(let z=0;z<=18;z+=2){
  const x=[...X,z,...[...X].reverse()],w=step(x),v=step(w.word),s=step(v.word),m=step(s.word);
  const matches={W:eq(w.word.slice(0,6),W),V:eq(v.word.slice(0,6),V),S:eq(s.word.slice(0,6),S),M:eq(m.word.slice(0,6),M)};
  const valid=Object.values(matches).every(Boolean)&&w.overflow===1&&v.overflow===0&&s.overflow===0&&m.overflow===0;
  rows.push({X,W,V,S,M,center:z,widths:[x.length,w.word.length,v.word.length,s.word.length,m.word.length],clocks:[w.overflow,v.overflow,s.overflow,m.overflow],columns6:[x[6],w.word[6],v.word[6],s.word[6],m.word[6]],prefix_matches:matches,valid});
 }}
 const extended=rows.map(r=>{let word=[...r.X,r.center,...[...r.X].reverse()];const history=[{time:-12,word}];for(let i=0;i<12;i++){const v=step(word);history[history.length-1].outgoing_clock=v.overflow;word=v.word;history.push({time:i-11,word});}const current=word.slice(0,6);return{X:r.X,W:r.W,center:r.center,first_chain_valid:r.valid,current,current_width:word.length,target:word.length===18&&eq(current,[1,7,15,11,6,14]),history};});
 return{schema:"p196-ng-current-width18-center-data-v2",status:"DATA_ONLY_NO_FORMAL_BRIDGE",cases:rows.length,rows,survivors:rows.filter(r=>r.valid),complete_history:extended,current_survivors:extended.filter(r=>r.target),qualification:"Every symmetric width13 X with one of the19 retained prefixes has an even center0..18. Completeness here is finite folded-data only; actual width18 exclusion requires Lean use of accepted actual suppliers and center identities."};
};