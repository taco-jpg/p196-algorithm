// Node.js; pass exact original fifth-graph.json as argv[2]. No solver or graph enumeration.
const fs=require('node:fs');const crypto=require('node:crypto');const raw=fs.readFileSync(process.argv[2]);
const h=crypto.createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex');if(h!=='5a61bf85fde0e94d08f7ebe54dabf4c5e3a8375a')throw Error('source pin');
function compute(g){
 const D=g.stages.at(-1),V=D[0],N=V.length,idx=new Map(V.map((v,i)=>[v,i]));
 if(D.reduce((s,x)=>s+x.length,0)!==2067||g.finalEdges.reduce((s,x)=>s+x.length,0)!==3642||N!==269)throw Error("graph counts");
 const A=g.finalEdges.map((e,t)=>{let m=new Map(D[t].map(v=>[v,[]]));for(let [a,b] of e){if(!m.has(a)||!D[(t+1)%12].includes(b))throw Error("bad edge");m.get(a).push(b)}return m});
 const T=V.map(v=>{let s=new Set([v]);for(let t=0;t<12;t++)s=new Set([...s].flatMap(a=>A[t].get(a)));return [...s].map(b=>idx.get(b)).sort((a,b)=>a-b)});
 let powers=[V.map((_,i)=>new Set([i]))];for(let k=1;k<=20;k++)powers.push(powers[k-1].map(s=>new Set([...s].flatMap(i=>T[i]))));
 let counts=powers.map((M,k)=>{let forward=M.reduce((n,s)=>n+s.size,0),closed=0,diagonal=0;for(let i=0;i<N;i++){diagonal+=Number(M[i].has(i));for(let j of M[i])if(powers[20-k][j].has(i))closed++}return {k,forward,closed,diagonal,excluded:N*N-closed}});
 let rev=new Map(V.map(v=>[v,new Set()]));for(let j=0;j<N;j++)for(let i=0;i<N;i++)if(T[i].includes(j))rev.get(V[j]).add(V[i]);for(let j=0;j<N;j++){let s=new Set([V[j]]);for(let t=11;t>=0;t--){let q=new Set();for(let [a,b] of g.finalEdges[t])if(s.has(b))q.add(a);s=q}if(s.size!==rev.get(V[j]).size||[...s].some(a=>!rev.get(V[j]).has(a)))throw Error("reverse mismatch")}
 // Independent repeated reverse composition validates all powers, not only their totals.
 let R=V.map((v,j)=>new Set([...rev.get(v)].map(a=>idx.get(a))));
 let B=V.map((_,j)=>new Set([j]));
 for(let k=1;k<=20;k++){B=B.map(s=>new Set([...s].flatMap(i=>[...R[i]])));for(let j=0;j<N;j++)for(let i=0;i<N;i++)if(B[j].has(i)!==powers[k][i].has(j))throw Error("power transpose mismatch");}
 const hex=s=>[...s].reduce((m,i)=>m|(1n<<BigInt(i)),0n).toString(16);
 return {classification:"COMPUTED_ONLY; no active cut; not a physical cap theorem",source_blob:"5a61bf85fde0e94d08f7ebe54dabf4c5e3a8375a",N,total:N*N,phase0Codes:V,counts,transferRowMin:Math.min(...T.map(x=>x.length)),transferRowMax:Math.max(...T.map(x=>x.length)),transferRowHex:powers[1].map(hex),transferSquaredRowHex:powers[2].map(hex),controls:"all 269 reverse traversals and 20 transpose powers agree; source/target domains checked"};
}
console.log(JSON.stringify(compute(JSON.parse(raw.toString('utf8'))),null,2));
