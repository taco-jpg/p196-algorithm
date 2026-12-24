'use strict';
// Product of the unchanged odd-row four-state interface with the source-row charge.
// State code = physical + 4*residue; physical = low + 2*high.
// The same actual tuple simultaneously supplies both physical and residue transitions.
const assert=require('assert');
function jointOddSupport(P,d,map,target){
  assert.strictEqual(map.even,false);assert(target>=0&&target<11);
  const n=P.K,table=P.stripTables[0];
  assert.strictEqual(map.cells.length,n);assert.strictEqual(table.length,76);
  const active=map.cells.map(ids=>table.filter(r=>ids.every((v,k)=>d[v]&(1<<r.values[k]))));
  const F=Array.from({length:n+1},()=>new Uint8Array(44)),B=Array.from({length:n+1},()=>new Uint8Array(44));
  for(let p=0;p<4;p++){F[0][p]=1;B[n][p+4*target]=1;}
  for(let i=0;i<n;i++)for(const row of active[i])for(let r=0;r<11;r++){
    const s=row.left+4*r,u=row.right+4*((r+(i%2?10:1)*row.values[0])%11);
    if(F[i][s])F[i+1][u]=1;
  }
  for(let i=n-1;i>=0;i--)for(const row of active[i])for(let r=0;r<11;r++){
    const s=row.left+4*r,u=row.right+4*((r+(i%2?10:1)*row.values[0])%11);
    if(B[i+1][u])B[i][s]=1;
  }
  const encode=a=>{let z=0n;for(let i=0;i<a.length;i++)if(a[i])z|=1n<<BigInt(i);return z.toString(16);};
  const live=Array.from({length:4},(_,p)=>F[n][p+4*target]).some(Boolean);
  const result={status:live?'consistent':'contradiction',forwardHex:F.map(encode),backwardHex:B.map(encode),
    activeTuples:active.map(a=>a.length),supportedTuples:[],supports:[]};
  if(!live)return result;
  for(let i=0;i<n;i++){
    const supports=map.cells[i].map(()=>0);let accepted=0;
    for(const row of active[i]){
      let ok=false;for(let r=0;r<11;r++){
        const s=row.left+4*r,u=row.right+4*((r+(i%2?10:1)*row.values[0])%11);
        if(F[i][s]&&B[i+1][u]){ok=true;break;}
      }
      if(ok){accepted++;row.values.forEach((v,k)=>{supports[k]|=1<<v;});}
    }
    result.supportedTuples.push(accepted);result.supports.push(supports);
  }
  return result;
}
function applySupport(d,map,result){
  if(result.status!=='consistent')return false;
  map.cells.forEach((ids,i)=>ids.forEach((v,k)=>{
    const m=d[v]&result.supports[i][k];assert(m,'unexpected empty projected domain');d[v]=m;
  }));
  return true;
}
module.exports={jointOddSupport,applySupport};
