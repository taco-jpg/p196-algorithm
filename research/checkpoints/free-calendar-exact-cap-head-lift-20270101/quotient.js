function quotientRun(K=4,limit=500000,depth=30){
 const key=s=>s.e+":"+s.a.join(","), C=[-1,0,2,4,6,8,10,12,14,16,18];
 function step(s,g){let w=s.a.length-s.e,n=2*w+s.e;if(!n)return null;let p=+(s.a[0]<9),c=p,d=[];for(let i=0;i<n;i++){let q=s.a[i<w?i:i===w&&s.e?w:n-1-i],v=q+c;d.push(v%10);c=Math.floor(v/10)}if(c!==1-p)return null;if(g)d.push(9*p);let e=s.e^g,a=d.slice(0,Math.ceil(d.length/2)).map((v,i)=>v+d[d.length-1-i]),r=0;while(r<a.length-e&&a[r]===9)r++;return {s:{a:a.slice(r),e},p,r}}
 let S=[],I=new Map(),E=[],trunc=0;
 function add(s){let k=key(s);if(I.has(k))return I.get(k);if(S.length>=limit){trunc++;return -1}let i=S.length;S.push(s);I.set(k,i);return i}
 for(let c of C){let e=+(c>=0);if(e)add({a:[c],e});for(let a=0;a<19;a++)if(a!==9)add({a:e?[a,c]:[a],e})}
 for(let i=0;i<S.length;i++){let a=[];for(let g of [0,1]){let z=step(S[i],g);if(!z||z.s.a.length-z.s.e>K)continue;let j=add(z.s);if(j>=0)a.push({j,g,p:z.p})}E.push(a)}
 let N=[],V=S.map(()=>[]);for(let i=0;i<S.length;i++)for(let e of E[i]){V[i].push(N.length);N.push({g:e.g,l:e.p,h:1-e.p,d:e.g?9*e.p:-1,end:e.j})}
 let H=N.map(n=>V[n.end].slice()),capEdges=N.length,logs=[],gate=null;
 function scc(H,allow){let n=H.length,seen=new Uint8Array(n),order=[],rev=Array.from({length:n},()=>[]);for(let i=0;i<n;i++)if(!allow||allow[i])for(let j of H[i])if(!allow||allow[j])rev[j].push(i);for(let i=0;i<n;i++)if((!allow||allow[i])&&!seen[i]){seen[i]=1;let stack=[[i,0]];while(stack.length){let a=stack[stack.length-1],v=a[0];if(a[1]<H[v].length){let j=H[v][a[1]++];if((!allow||allow[j])&&!seen[j]){seen[j]=1;stack.push([j,0])}}else{order.push(v);stack.pop()}}}let id=new Int32Array(n).fill(-1),groups=[];for(let k=order.length-1;k>=0;k--){let i=order[k];if(id[i]>=0)continue;let c=groups.length,a=[i];id[i]=c;for(let j=0;j<a.length;j++)for(let v of rev[a[j]])if(id[v]<0){id[v]=c;a.push(v)}groups.push(a)}return {id,groups}}
 function live(N,H,allow){let {id,groups}=scc(H,allow);return {id,good:groups.filter(c=>(c.length>1||H[c[0]].includes(c[0]))&&c.some(i=>N[i].g))}}
 function prune(N,H){let {id,good}=live(N,H),keep=good.flat(),I=new Int32Array(N.length).fill(-1);keep.forEach((v,i)=>I[v]=i);return [keep.map(i=>N[i]),keep.map(i=>H[i].filter(j=>I[j]>=0&&id[i]===id[j]).map(j=>I[j]))]}
 function quotient(N,H){let ids=new Map(),part=N.map(n=>{let s=[n.g,n.l,n.h,n.d].join();if(!ids.has(s))ids.set(s,ids.size);return ids.get(s)}),rounds=0;
  for(;;){let m=new Map(),next=part.map((c,i)=>{let s=c+":"+Array.from(new Set(H[i].map(j=>part[j]))).sort((a,b)=>a-b).join();if(!m.has(s))m.set(s,m.size);return m.get(s)});rounds++;if(m.size===ids.size){part=next;ids=m;break}part=next;ids=m}
  let A=Array(ids.size),B=Array(ids.size);for(let i=0;i<N.length;i++){let c=part[i],n=N[i],e=Array.from(new Set(H[i].map(j=>part[j]))).sort((a,b)=>a-b);if(A[c]){if(e.join()!==B[c].join())throw Error("not bisimulation")}else{A[c]={g:n.g,l:n.l,h:n.h,d:n.d};B[c]=e}}
  return [A,B,rounds]
 }
 let rounds;[N,H]=prune(N,H);let pre=N.length;[N,H,rounds]=quotient(N,H);logs.push({layer:0,pre,quotient:N.length,edges:H.reduce((a,b)=>a+b.length,0),rounds});
 for(let k=1;k<=depth&&N.length;k++){let M=[],B=N.map(()=>new Map()),cut=false;outer:for(let i=0;i<N.length;i++){let n=N[i];for(let x=0;x<19;x++){let hi=(x+n.h)%10,h=Math.floor((x+n.h)/10);if(n.g&&hi!==n.d)continue;for(let l=0;l<2;l++){if(Math.floor((x+l)/10)!==n.l)continue;for(let d of n.g?[0,1,2,3,4,5,6,7,8,9]:[-1]){let y=(x+l)%10+(n.g?d:hi);if(M.length>=limit){cut=true;break outer}let z=M.length;M.push({g:n.g,l,h,d,old:i,x,y});if(!B[i].has(x))B[i].set(x,[]);B[i].get(x).push(z)}}}}
  let J=M.map(n=>H[n.old].flatMap(j=>B[j].get(n.y)||[])),allow=M.map(n=>n.x>0&&n.l===0&&n.h===n.g&&(!n.g||n.d===1)),{good}=live(M,J,allow);
  if(good.length){gate={width:k,components:good.map(c=>c.length),sample:good[0].slice(0,10).map(i=>M[i])};break}
  let raw=M.length,edges=J.reduce((a,b)=>a+b.length,0);[N,H]=prune(M,J);let pre=N.length;[N,H,rounds]=quotient(N,H);logs.push({layer:k,raw,edges,cut,gate:allow.filter(Boolean).length,pre,quotient:N.length,quotientEdges:H.reduce((a,b)=>a+b.length,0),rounds});if(cut)break;
 }
 return {K,limit,depth,capStates:S.length,capEdges,trunc,logs,gate}
}
console.log(JSON.stringify(quotientRun(Number(process.argv[2]||3),Number(process.argv[3]||500000),Number(process.argv[4]||30)),null,2));
