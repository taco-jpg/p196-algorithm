function exteriorSearch(limit=500000,maxWidth=12){
 const ck=(b,m)=>{if(!b)throw Error(m)}, logs=[],cycles=[],decode=(code,w)=>{let q=Array(w);for(let i=w-1;i>=0;i--){q[i]=code%19;code=Math.floor(code/19)}return q},encode=q=>q.reduce((a,b)=>19*a+b,0);
 function edges(q){let w=q.length,l=0,A=[],out=[];for(let x of q){let v=x+l;A.push(v%10);l=Math.floor(v/10)}
  for(let h=0;h<2;h++){let v=h,B=Array(w);for(let i=w-1;i>=0;i--){let u=q[i]+v;B[i]=u%10;v=Math.floor(u/10)}let g=v,b=A.map((a,i)=>a+(g?(i?B[i-1]:1):B[i]));if(b[0]>0)out.push({code:encode(b),g,p:l,h,stock:h===1-l&&(!g||B[w-1]===9*l)})}return out}
 function physical(q,e){let k=3,cap=e.p?0:18,a=q.concat(Array(k).fill(9)),Q=a.concat([cap],a.slice().reverse()),d=Array(Q.length);for(let i=0;i<a.length;i++){d[i]=Math.max(0,Q[i]-9);d[Q.length-1-i]=Math.min(9,Q[i])}d[a.length]=cap/2;let N=BigInt(d.slice().reverse().join("")),M=N+BigInt(N.toString().split("").reverse().join("")),dd=M.toString().split("").reverse().map(Number),r=dd.map((v,i)=>v+dd[dd.length-1-i]);ck(dd.length===Q.length+e.g,"growth");ck(encode(r.slice(0,q.length))===e.code,"head");ck(r.slice(q.length,q.length+k).every(x=>x===9),"stock");ck(M.toString()!==M.toString().split("").reverse().join(""),"safe")}
 function live(E){let n=E.length,seen=new Uint8Array(n),order=[],R=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)for(let z of E[i])R[z.j].push(i);
  for(let i=0;i<n;i++)if(!seen[i]){seen[i]=1;let st=[[i,0]];while(st.length){let a=st[st.length-1],v=a[0];if(a[1]<E[v].length){let j=E[v][a[1]++].j;if(!seen[j]){seen[j]=1;st.push([j,0])}}else{order.push(v);st.pop()}}}
  let id=new Int32Array(n).fill(-1),cs=[];for(let k=order.length-1;k>=0;k--){let i=order[k];if(id[i]>=0)continue;let c=cs.length,a=[i];id[i]=c;for(let j=0;j<a.length;j++)for(let v of R[a[j]])if(id[v]<0){id[v]=c;a.push(v)}cs.push(a)}
  return cs.filter((a,c)=>a.some(i=>E[i].some(z=>z.g&&id[z.j]===c))).flat()
 }
 let words=Array.from({length:18},(_,i)=>i+1),controls=0;
 for(let w=1;w<=maxWidth;w++){
  if(words.length>limit){logs.push({width:w,skippedCandidates:words.length});break}let I=new Map(words.map((a,i)=>[a,i])),E=[],F=new Int32Array(words.length).fill(-1),labels=[],edgesN=0,stockN=0;
  for(let i=0;i<words.length;i++){let q=decode(words[i],w),es=[];for(let z of edges(q)){let j=I.get(z.code);if(j===undefined)continue;es.push({...z,j});edgesN++;if(z.stock){ck(F[i]===-1,"unique stock");F[i]=j;labels[i]=z;stockN++;if(stockN%37===1){physical(q,z);controls++}}}E.push(es)}
  let mark=new Int32Array(words.length),done=new Uint8Array(words.length),nc=0;
  for(let i=0;i<words.length;i++){if(done[i])continue;let j=i,path=[];while(j>=0&&!done[j]&&!mark[j]){mark[j]=path.length+1;path.push(j);j=F[j]}
   if(j>=0&&!done[j]&&mark[j]){let c=path.slice(mark[j]-1);if(c.some(v=>labels[v].g)){nc++;cycles.push({w,head:c.map(v=>decode(words[v],w)),g:c.map(v=>labels[v].g),p:c.map(v=>labels[v].p)})}}
   for(let v of path){done[v]=1;mark[v]=0}
  }
  let keep=live(E);logs.push({width:w,candidates:words.length,edges:edgesN,stockEdges:stockN,live:keep.length,growingStockCycles:nc});if(w===maxWidth||!keep.length)break;
  if(keep.length*19>limit){logs.push({width:w+1,skippedCandidates:keep.length*19});break}
  words=keep.flatMap(i=>Array.from({length:19},(_,a)=>words[i]*19+a));
 }
 return {logs,controls,cycles}
}
console.log(JSON.stringify(exteriorSearch(Number(process.argv[2]||500000),Number(process.argv[3]||12)),null,2));
