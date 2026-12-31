return function(witness,bridge) {
 const low=w=>{const a=[0];for(const q of w)a.push(Math.floor((q+a.at(-1))/10));return a;};
 const all=Array.from({length:19},(_,x)=>x);
 function pred(s,t,allowed) {
  if(s[0]===9)throw Error("ambiguous outer9");
  const l=low(s),g=s[0]>=10;
  return all.filter(x=>[0,1].some(k=>{
   const h=Math.floor((x+k)/10);
   const y6=g?(s[6]+l[6])%10+(s[5]+Math.floor((s[6]+h)/10))%10:(s[6]+l[6])%10+(s[6]+h)%10;
   const y7=g?(x+l[7])%10+(s[6]+h)%10:(x+l[7])%10+(x+k)%10;
   return y6===t[6]&&allowed.includes(y7);
  }));
 }
 function walk(rows) {let a=all;const layers=[a];for(let i=1;i<rows.length;i++){a=pred(rows[i],rows[i-1],a);layers.push(a);}return layers;}
 function minimal(rows){const candidates=[];for(let i=0;i<rows.length-1;i++)for(let j=i+1;j<rows.length;j++){const block=rows.slice(i,j+1),states=walk(block);if(states.at(-1).length===0){candidates.push({start:i,end:j,edges:j-i,rows:block,layers:states});break;}}candidates.sort((a,b)=>a.edges-b.edges||a.start-b.start);return candidates[0]??null;}
 const c=witness.cycle.slice(0,12),b=bridge.entry.slice(0,14),withParents=[[5,9,10,15,9,9,9],[2,14,14,17,9,9,9],...b];
 return{status:"COMPUTATIONAL_NEW_EIGHTH_CELL_PROJECTION_NOT_LEAN_VERIFIED",unrestricted_cycle:{rows:c,layers:walk(c),minimal:minimal(c)},unrestricted_bridge:{rows:b,layers:walk(b),minimal:minimal(b)},with_parents:{rows:withParents,layers:walk(withParents)},inverse_calls:0};
};
