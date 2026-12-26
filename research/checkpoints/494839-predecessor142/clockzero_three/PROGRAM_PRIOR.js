function threeRowClockZeroSuffixGraph(){
 const stock=[8,16,14,10,2,4],scalar=t=>stock[((t%6)+6)%6],carry=t=>scalar(t)>=10?1:0,digit=t=>(scalar(t)+carry(t))%10;
 const code=(L,H,l,h,a,b,d)=>10*((((((2*L+H)*2+l)*2+h)*2+a)*2+b)+d;
 const decode=v=>{const d=v%10;let u=Math.floor(v/10);const bits=Array(6);for(let k=5;k>=0;k--){bits[k]=u%2;u=Math.floor(u/2);}return [...bits,d];};
 const cells=[],incoming=Array.from({length:640},()=>[]),outgoing=Array.from({length:640},()=>[]);
 for(let q=0;q<=18;q++)for(let L=0;L<2;L++)for(let l=0;l<2;l++)for(let a=0;a<2;a++)for(let Hn=0;Hn<2;Hn++)for(let hn=0;hn<2;hn++)for(let bn=0;bn<2;bn++)for(let d=0;d<10;d++){
  const H=Math.floor((q+Hn)/10),Ln=Math.floor((q+L)/10),R=(q+L)%10+(q+Hn)%10;
  const h=Math.floor((R+hn)/10),ln=Math.floor((R+l)/10),S=(R+l)%10+d,b=Math.floor((S+bn)/10),an=Math.floor((S+a)/10),dn=(R+hn)%10;
  const source=code(L,H,l,h,a,b,d),target=code(Ln,Hn,ln,hn,an,bn,dn);
  if(source<0||source>=640||target<0||target>=640)throw Error("state range");
  const edge={q,L,l,a,Hn,hn,bn,d,source,target,R,S};
  const ei=cells.length;cells.push(edge);incoming[target].push(ei);outgoing[source].push(ei);
 }
 const knownForbidden=[];
 for(let v=0;v<640;v++){const [L,H,l,h,a,b,d]=decode(v);if(l===1&&h===0&&d===9&&b===0||l===0&&h===1&&d===0&&b===1)knownForbidden.push(v);}
 const contexts=[];
 for(const t of [1,3,5,7,9,11]){
  if(2*digit(t)!==scalar(t+1))throw Error("clock-zero scalar alignment");
  const advanceMiddle=(t+1)%4===0?1:0,endpoints=[];
  for(let d=0;d<10;d++)for(let a=0;a<2;a++)for(let b=0;b<2;b++){
   if(!advanceMiddle){
    if(a!==carry(t+2)||b!==carry(t+2)||digit(t+1)+d!==scalar(t+2))continue;
   }else{
    const last=digit(t+1)+d;
    if(Math.floor((last+carry(t+2))/10)!==b||Math.floor((last+a)/10)!==carry(t+2))continue;
   }
   endpoints.push(code(carry(t),carry(t),carry(t+1),carry(t+1),a,b,d));
  }
  const distance=Array(640).fill(null),nextEdge=Array(640).fill(null),queue=[...endpoints];
  for(const v of endpoints)distance[v]=0;
  for(let qi=0;qi<queue.length;qi++){const v=queue[qi];for(const ei of incoming[v]){const u=cells[ei].source;if(distance[u]===null){distance[u]=distance[v]+1;nextEdge[u]=ei;queue.push(u);}}}
  const rejected=Array.from({length:640},(_,v)=>v).filter(v=>distance[v]===null),knownViolation=knownForbidden.filter(v=>distance[v]!==null),newRejected=rejected.filter(v=>!knownForbidden.includes(v));
  for(let v=0;v<640;v++)if(distance[v]!==null){let u=v;for(let k=0;k<distance[v];k++){const ei=nextEdge[u];if(ei===null||cells[ei].source!==u)throw Error("witness");u=cells[ei].target;}if(!endpoints.includes(u))throw Error("endpoint");}
  const exactSets=[endpoints.slice().sort((a,b)=>a-b)],seen=new Map([[exactSets[0].join(","),0]]);let repeat=null;
  for(let n=1;n<=64;n++){const next=new Set();for(const v of exactSets[n-1])for(const ei of incoming[v])next.add(cells[ei].source);const arr=[...next].sort((a,b)=>a-b),key=arr.join(",");exactSets.push(arr);if(seen.has(key)){repeat={first:seen.get(key),again:n,period:n-seen.get(key)};break;}seen.set(key,n);}
  contexts.push({t,scalar:[scalar(t),scalar(t+1),scalar(t+2)],carry:[carry(t),carry(t+1),carry(t+2)],digit:[digit(t),digit(t+1),digit(t+2)],advanceMiddle,endpoints,distance,nextEdge,reachable:queue.length,rejected,knownViolation,newRejected,exactSets,repeat});
 }
 return {schema:"P196.clock-zero-three-row-suffix.graph.v1",status:"COMPUTATIONAL_EVIDENCE_NOT_LEAN_VERIFIED",state_count:640,cell_count:cells.length,encoding:"10*((((((2*Qlow+Qhigh)*2+Rlow)*2+Rhigh)*2+Slow)*2+Shigh)+previous_R_high_digit)",knownForbidden,cells,contexts,qualification:"Necessary local suffix relaxation only; no actual-cap binding, no P196/196 closure."};
}