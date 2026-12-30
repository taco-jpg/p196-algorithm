// Pure conversion of the pinned transition matrix, cliques and Lean literal words.
export const generate45 = (orig, cliques, orbit, segments)=>{
let q=[0],rows=[],reps=[""];
for(let p=0;p<q.length;p++){let row=[];for(let a=0;a<19;a++){let r=orig[q[p]][a],i=q.indexOf(r);if(i===-1){i=q.length;q.push(r);reps.push(reps[p]+String.fromCharCode(97+a))}row.push(i)}rows.push(row)}
if(rows.length!==45)throw Error("state count")
let value=w=>[...w].map(c=>c.charCodeAt(0)-97),code=a=>a.map(x=>String.fromCharCode(x+97)).join("");
let parse=s=>Array.from(s.matchAll(/⟨\[([\d, ]+)\], *(some \d+|none)⟩/g),m=>code(m[1].split(',').map(Number))+String.fromCharCode(m[2]==='none'?65:66+Number(m[2].slice(5))/2));
let actual=['hK',...parse(orbit.split('def to95')[1].split('theorem')[0]),...segments.flatMap(s=>parse(s.split('def words')[1].split('theorem')[0]))];if(actual.length!==116)throw Error('positive source indices')
let word=w=>'⟨['+value(w.slice(0,-1)).join(',')+'], '+(w.endsWith("A")?"none":"some "+(2*(w.charCodeAt(w.length-1)-66)))+'⟩';
function succ(w){let d=value(w.slice(0,-1)),xs=[...d,...(w.endsWith("A")?[]:[2*(w.charCodeAt(w.length-1)-66)]),...d.reverse()];let t=String(xs.reduce((s,x)=>s*10n+BigInt(x),0n)),n=t.length;
return code([...t.slice(0,Math.floor(n/2))].map((c,i)=>+c+Number(t[n-i-1])))+(n%2?String.fromCharCode(66+Number(t[(n-1)/2])):"A")}
let cuts=[];
function trace(a,b,s){let w=actual[s.time],ms=[];
 for(let i=0;i<s.inputs.length;i++){
  let v=s.inputs[i];
  if(w!==v){
   let left=w.startsWith(a)&&v.startsWith(b)&&w.slice(a.length)===v.slice(b.length);
   let right=w.startsWith(b)&&v.startsWith(a)&&w.slice(b.length)===v.slice(a.length);
   if(!left&&!right)throw Error([w,v,a,b]);
   ms.push((left?'.l ':'.r ')+word(w.slice((left?a:b).length)))
  }
  if(i+1<s.inputs.length){w=succ(v);ms.push('.f '+word(w))}
 }
 cuts.push([s.time,a,b,actual[s.time],ms]);
 return '('+word(actual[s.time])+', ['+ms.join(', ')+'])'
}
let groups=reps.map((w,i)=>{
 let c=cliques.find(x=>x.state===i),ps=c?c.prefixes:[w],traces=[];
 for(let j=0;j<ps.length;j++){
  if(value(ps[j]).reduce((state,a)=>rows[state][a],0)!==i)throw Error('invalid fiber')
  let tt=[];
  for(let k=j+1;k<ps.length;k++)tt.push(trace(ps[j],ps[k],c.witnesses.find(s=>s.prefixes[0]===ps[j]&&s.prefixes[1]===ps[k])));
  traces.push('['+tt.join(', ')+']')
 }
 return '('+JSON.stringify(ps.map(value))+', ['+traces.join(', ')+'])'
});
return {rows,reps,q,cuts,groups}
}
