function experiment(K=5,limit=300000,depth=12){
 const ck=(x,m)=>{if(!x)throw Error(m)},key=s=>s.e+":"+s.a.join(","),C=[-1,0,2,4,6,8,10,12,14,16,18];
 function step(s,g){
  let w=s.a.length-s.e,n=2*w+s.e;if(!n)return null;let p=+(s.a[0]<9),c=p,d=[];
  for(let i=0;i<n;i++){let q=s.a[i<w?i:i===w&&s.e?w:n-1-i],v=q+c;d.push(v%10);c=Math.floor(v/10)}if(c!==1-p)return null;
  if(g)d.push(9*p);let e=s.e^g,a=d.slice(0,Math.ceil(d.length/2)).map((x,i)=>x+d[d.length-1-i]);let r=0;while(r<a.length-e&&a[r]===9)r++;return {s:{a:a.slice(r),e},p,r};
 }
 let S=[],index=new Map(),E=[],trunc=0;
 function add(s){let k=key(s);if(index.has(k))return index.get(k);if(S.length>=limit){trunc++;return -1}let i=S.length;S.push(s);index.set(k,i);return i}
 for(let c of C){let e=+(c>=0);if(e)add({a:[c],e});for(let a=0;a<19;a++)if(a!==9)add({a:e?[a,c]:[a],e})}
 let controls=0,capEdges=0;
 for(let i=0;i<S.length;i++){let s=S[i],es=[];for(let g of [0,1]){let z=step(s,g);if(!z||z.s.a.length-z.s.e>K)continue;let j=add(z.s);if(j<0)continue;es.push({j,g,p:z.p,r:z.r});capEdges++; // exact width identity
  ck(2*(z.s.a.length-z.s.e)+z.s.e===2*(s.a.length-s.e)+s.e+g-2*z.r,"width");
  // independent symmetric sentinel normalization
  let w=s.a.length-s.e,A=[9,...s.a.slice(0,w)],q=A.concat(s.e?[s.a[w]]:[],A.slice().reverse()),d=[],c=z.p;for(let v of q){d.push((v+c)%10);c=Math.floor((v+c)/10)}ck(c===1-z.p,"sentinel carry");if(g)d.push(d[d.length-1]);let b=d.slice(0,Math.ceil(d.length/2)).map((v,i)=>v+d[d.length-1-i]),r=0;while(r<b.length-z.s.e&&b[r]===9)r++;ck(r===z.r+1&&b.slice(r).join(",")===z.s.a.join(","),"sentinel");controls++;
 }E[i]=es}
 // Transition-vertices preserve all cap states and chosen growth flags.
 let N=[],V=S.map(()=>[]);for(let i=0;i<S.length;i++)for(let e of E[i]){V[i].push(N.length);N.push({root:i,end:e.j,g:e.g,l:e.p,h:1-e.p,d:e.g?9*e.p:-1,q:[],r:e.r})}
 let H=N.map(n=>V[n.end].slice()),logs=[],witness=null;
 function scc(H,allow){let n=H.length,seen=new Uint8Array(n),order=[],rev=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)if(!allow||allow[i])for(let j of H[i])if(!allow||allow[j])rev[j].push(i);
  for(let i=0;i<n;i++)if((!allow||allow[i])&&!seen[i]){seen[i]=1;let stack=[[i,0]];while(stack.length){let a=stack[stack.length-1],v=a[0];if(a[1]<H[v].length){let j=H[v][a[1]++];if((!allow||allow[j])&&!seen[j]){seen[j]=1;stack.push([j,0])}}else{order.push(v);stack.pop()}}}
  let id=new Int32Array(n).fill(-1),groups=[];for(let k=order.length-1;k>=0;k--){let i=order[k];if(id[i]>=0)continue;let c=groups.length,a=[i];id[i]=c;for(let j=0;j<a.length;j++)for(let v of rev[a[j]])if(id[v]<0){id[v]=c;a.push(v)}groups.push(a)}return {id,groups}}
 function live(N,H,allow){let {id,groups}=scc(H,allow),good=groups.filter(c=>(c.length>1||H[c[0]].includes(c[0]))&&c.some(i=>N[i].g));return {id,good}}
 function prune(N,H){let {id,good}=live(N,H),keep=good.flat(),I=new Int32Array(N.length).fill(-1);keep.forEach((v,i)=>I[v]=i);return [keep.map(i=>N[i]),keep.map(i=>H[i].filter(j=>I[j]>=0&&id[i]===id[j]).map(j=>I[j])),good.map(c=>c.length)]}
 let sizes;[N,H,sizes]=prune(N,H);logs.push({layer:0,live:N.length,edges:H.reduce((s,e)=>s+e.length,0),scc:sizes});
 for(let k=1;k<=depth&&N.length;k++){
  let M=[],B=N.map(()=>new Map()),cut=false;
  outer:for(let i=0;i<N.length;i++){let n=N[i];for(let x=0;x<19;x++){let hi=(x+n.h)%10,h=Math.floor((x+n.h)/10);if(n.g&&hi!==n.d)continue;for(let l=0;l<2;l++){if(Math.floor((x+l)/10)!==n.l)continue;for(let d of n.g?[0,1,2,3,4,5,6,7,8,9]:[-1]){let y=(x+l)%10+(n.g?d:hi);if(M.length>=limit){cut=true;break outer}let z=M.length;M.push({...n,l,h,d,q:[x,...n.q],old:i,x,y});if(!B[i].has(x))B[i].set(x,[]);B[i].get(x).push(z)}}}}
  // When truncated the graph is still a sound underapproximation.
  let J=M.map(n=>H[n.old].flatMap(j=>B[j].get(n.y)||[])),allow=M.map(n=>n.q[0]>0&&n.l===0&&n.h===n.g&&(!n.g||n.d===1)),{good}=live(M,J,allow);
  if(good.length){let c=good[0],set=new Set(c),i=c.find(i=>M[i].g),j=J[i].find(j=>set.has(j)),parent=new Map([[j,-1]]),Q=[j];for(let a=0;a<Q.length&&!parent.has(i);a++)for(let b of J[Q[a]])if(set.has(b)&&!parent.has(b)){parent.set(b,Q[a]);Q.push(b)}ck(parent.has(i),"cycle");let path=[];for(let a=i;a>=0;a=parent.get(a))path.push(a);path.reverse();path.pop();path.unshift(i);
   witness=path.map(a=>({head:M[a].q,cap:S[M[a].root],g:M[a].g,p:E[M[a].root].find(z=>z.g===M[a].g).p,r:M[a].r}));break}
  let raw=M.length,edges=J.reduce((s,e)=>s+e.length,0);[N,H,sizes]=prune(M,J);logs.push({layer:k,raw,edges,cut,gate:allow.filter(Boolean).length,live:N.length,scc:sizes.slice(0,30)});if(cut)break;
 }
 return {K,limit,depth,capStates:S.length,capEdges,trunc,controls,logs,witness}
}
console.log(JSON.stringify(experiment(Number(process.argv[2]||5),Number(process.argv[3]||300000),Number(process.argv[4]||12)),null,2));
