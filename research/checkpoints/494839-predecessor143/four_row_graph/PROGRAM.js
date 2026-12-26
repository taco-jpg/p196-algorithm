function fourRowLocalSuffixGraph(prior){
 const stock=[8,16,14,10,2,4],scalar=t=>stock[t%6],carry=t=>scalar(t)>=10?1:0,digit=t=>(scalar(t)+carry(t))%10,code=(L,H,l,h,a,b,f,g,d)=>10*(128*L+64*H+32*l+16*h+8*a+4*b+2*f+g)+d;
 const decode=v=>{const d=v%10;let u=Math.floor(v/10);const a=Array(8);for(let i=7;i>=0;i--){a[i]=u%2;u=Math.floor(u/2);}return[...a,d];};
 const cells=[],incoming=Array.from({length:2560},()=>[]),outdegree=Array(2560).fill(0);
 for(let q=0;q<19;q++)for(let L=0;L<2;L++)for(let l=0;l<2;l++)for(let a=0;a<2;a++)for(let f=0;f<2;f++)for(let Hn=0;Hn<2;Hn++)for(let hn=0;hn<2;hn++)for(let bn=0;bn<2;bn++)for(let gn=0;gn<2;gn++)for(let d=0;d<10;d++){
  const H=Math.floor((q+Hn)/10),Ln=Math.floor((q+L)/10),R=(q+L)%10+(q+Hn)%10,h=Math.floor((R+hn)/10),ln=Math.floor((R+l)/10),S=(R+l)%10+d,b=Math.floor((S+bn)/10),an=Math.floor((S+a)/10),T=(S+a)%10+(S+bn)%10,g=Math.floor((T+gn)/10),fn=Math.floor((T+f)/10),dn=(R+hn)%10;
  const source=code(L,H,l,h,a,b,f,g,d),target=code(Ln,Hn,ln,hn,an,bn,fn,gn,dn);
  if(source<0||source>=2560||target<0||target>=2560)throw Error("state range");
  const i=cells.length;cells.push([q,L,l,a,f,Hn,hn,bn,gn,d,source,target,R,S,T]);incoming[target].push(i);outdegree[source]++;
 }
 const priorForbidden=prior.contexts[0].rejected;if(prior.contexts.some(c=>JSON.stringify(c.rejected)!==JSON.stringify(priorForbidden)))throw Error("prior context mismatch");
 const known=[];
 for(let v=0;v<2560;v++){const[L,H,l,h,a,b,f,g,d]=decode(v),p=10*(32*L+16*H+8*l+4*h+2*a+b)+d;if(priorForbidden.includes(p))known.push(v);}
 const contexts=[];
 for(const t of[1,3,5,7,9,11]){
  if(2*digit(t)!==scalar(t+1)||2*digit(t+2)!==scalar(t+3))throw Error("scalar alignment");
  const moving=(t+1)%4===0,endpoints=[];
  for(let d=0;d<10;d++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let f=0;f<2;f++)for(let g=0;g<2;g++){
   if(!moving){if(a!==carry(t+2)||b!==carry(t+2)||f!==carry(t+3)||g!==carry(t+3)||digit(t+1)+d!==scalar(t+2))continue;}
   else{const lastS=digit(t+1)+d,lastT=(lastS+a)%10+(lastS+carry(t+2))%10;if(Math.floor((lastS+carry(t+2))/10)!==b||Math.floor((lastS+a)/10)!==carry(t+2)||Math.floor((lastT+carry(t+3))/10)!==g||Math.floor((lastT+f)/10)!==carry(t+3))continue;}
   endpoints.push(code(carry(t),carry(t),carry(t+1),carry(t+1),a,b,f,g,d));
  }

  const distance=Array(2560).fill(null),nextEdge=Array(2560).fill(null),queue=[...endpoints];for(const v of endpoints)distance[v]=0;
  for(let i=0;i<queue.length;i++){const v=queue[i];for(const ei of incoming[v]){const u=cells[ei][10];if(distance[u]===null){distance[u]=distance[v]+1;nextEdge[u]=ei;queue.push(u);}}}
  for(let v=0;v<2560;v++)if(distance[v]!==null){let u=v;for(let i=0;i<distance[v];i++){const e=cells[nextEdge[u]];if(!e||e[10]!==u)throw Error("witness");u=e[11];}if(!endpoints.includes(u))throw Error("endpoint");}
  const rejected=Array.from({length:2560},(_,i)=>i).filter(i=>distance[i]===null),newRejected=rejected.filter(i=>!known.includes(i)),knownViolation=known.filter(i=>distance[i]!==null);
  const exactSets=[endpoints.slice().sort((a,b)=>a-b)],seen=new Map([[exactSets[0].join(","),0]]);let repeat=null;
  for(let n=1;n<=64;n++){const set=new Set();for(const v of exactSets[n-1])for(const ei of incoming[v])set.add(cells[ei][10]);const arr=[...set].sort((a,b)=>a-b),key=arr.join(",");exactSets.push(arr);if(seen.has(key)){repeat={first:seen.get(key),again:n,period:n-seen.get(key)};break;}seen.set(key,n);}
  contexts.push({t,moving,scalar:[0,1,2,3].map(x=>scalar(t+x)),endpoints,distance,nextEdge,reachable:queue.length,rejected,newRejected,knownViolation,exactSets,repeat});
 }
 return{schema:"P196.clockzero-four-row-suffix.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",state_count:2560,cell_count:cells.length,state_fields:["Qlow","Qhigh","Rlow","Rhigh","Slow","Shigh","Tlow","Thigh","previous_R_high_digit"],cell_fields:["q","Qlow","Rlow","Slow","Tlow","QhighNext","RhighNext","ShighNext","ThighNext","previous_R_high_digit","source","target","Rcoefficient","SrawCoefficient","Tcoefficient"],cells,outdegree,knownForbidden:known,contexts,qualification:"Four consecutive clock0/clock1/clock0 rows. Local necessary relaxation only; moving middle endpoints include final S and T cells. No actual-cap binding or P196 resolution."};
}