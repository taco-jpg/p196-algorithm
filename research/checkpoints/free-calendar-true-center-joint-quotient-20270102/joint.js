'use strict';
// Exact fixed-exterior-width growing periodic tile quotient, all growth calendars.
// m>=2p, residue m mod 2p (true center, not both modular fixed points).
function build(p){
 const N=[],M=new Map(),code=(r,q)=>q.reduce((a,b)=>19*a+b,r);
 const enc=(l,h,z)=>22*l+11*h+z+1;
 for(let r=0;r<2*p;r++){
  let seen=new Set(),pairs=[],q=Array(p),center=r%2?(r-1)/2:-1;
  for(let j=0;j<p;j++){if(seen.has(j))continue;let k=(r-1-j+2*p)%p;pairs.push([j,k]);seen.add(j);seen.add(k)}
  function gen(i){if(i<pairs.length){let [j,k]=pairs[i];for(let a=0;a<=18;a+=j===center?2:1){q[j]=q[k]=a;gen(i+1)}return;}if(q.every(v=>v===q[0]))return;
   let c0=+(q.findLast(v=>v!==9)>9),c=c0,d=[],cs=[c];for(let v of q){let y=v+c;d.push(y%10);c=+(y>=10);cs.push(c)}if(c!==c0)throw Error('carry');let id=code(r,q);M.set(id,N.length);N.push({r,q:q.slice(),d,cs,edges:[],ports:[],safe:[]});}
  gen(0);
 }
 for(let n of N)for(let g=0;g<2;g++){let rr=(n.r+g)%(2*p),qq=n.d.map((v,j)=>v+n.d[(rr-1-j+2*p)%p]);n.edges[g]=M.get(code(rr,qq))??-1;n.ports[g]=enc(n.cs[0],n.cs[n.r%p],g?n.d[n.r%p]:-1);n.safe[g]=n.d.some((v,j)=>v!==n.d[(rr-1-j+2*p)%p]);}
 return N;
}
function run(p,w,N){
 const count=w?18*19**(w-1):1,B=19**Math.max(w-1,0),E=44,enc=(l,h,z)=>22*l+11*h+z+1,ext=new Int32Array(count*E).fill(-1),mismatch=new Uint8Array(count*E);
 const decode=h=>{if(!w)return [];let H=[1+Math.floor(h/B)],x=h%B;for(let j=1;j<w;j++){let b=19**(w-j-1);H.push(Math.floor(x/b));x%=b;}return H},encode=H=>w?H.reduce((a,b,i)=>i===0?b-1:19*a+b,0):0;
 for(let h=0;h<count;h++){let H=decode(h),low=[],c=0;for(let x of H){let y=x+c;low.push(y%10);c=+(y>=10)}for(let h0=0;h0<2;h0++){let high=[],v=h0;for(let x of H.slice().reverse()){let y=x+v;high.push(y%10);v=+(y>=10)}let g=v,z=g?(w?high[0]:1):-1,j=h*E+enc(c,h0,z);let other=high.slice().reverse();if(g)other.unshift(1);let K=low.map((d,i)=>d+other[i]);if(w&&K[0]===0)continue;ext[j]=encode(K);mismatch[j]=+low.some((d,i)=>d!==other[i]);}}
 let size=N.length*count;if(size>180e6)return {p,w,skipped:size};let state=new Uint8Array(size),visits=0,edges=0,starts=0,maxPath=0,controls=0;
 function next(id){let i=Math.floor(id/count),h=id%count,n=N[i];if(!w&&n.q[0]===0)return -1;let out=-1;for(let g=0;g<2;g++){let j=h*E+n.ports[g],h1=ext[j],i1=n.edges[g];if(h1<0||i1<0||(!n.safe[g]&&!mismatch[j]))continue;if(out>=0)throw Error('nonunique');out=i1*count+h1;}return out;}
 function check(id,id1){let n=N[Math.floor(id/count)],h=decode(id%count),n1=N[Math.floor(id1/count)],h1=decode(id1%count),m=2*p+n.r;for(let k of [0,2]){let mm=m+2*p*k,Q=h.concat(Array.from({length:mm},(_,j)=>n.q[j%p]),h.slice().reverse());if(!Q[0]||Q.some((v,j)=>v!==Q[Q.length-1-j])||(Q.length%2&&Q[(Q.length-1)/2]%2))throw Error('source center');let d=[],c=0;for(let x of Q){let y=x+c;d.push(y%10);c=+(y>=10)}if(c)d.push(1);let v=BigInt(d.slice().reverse().join('')),r=BigInt(v.toString().split('').reverse().join(''));if(v===r||v.toString().length!==d.length)throw Error('safety or width');let R=h1.concat(Array.from({length:mm+c},(_,j)=>n1.q[j%p]),h1.slice().reverse());if((mm+c)%(2*p)!==n1.r||d.length!==R.length||R.some((x,j)=>x!==d[j]+d[d.length-1-j])||v+r!==R.reduceRight((s,x)=>10n*s+BigInt(x),0n))throw Error('physical edge');controls++;}}
 let seed=791837;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 // Every ID denotes a finite initial integer when its first coefficient is positive.
 // Deterministic quotient: any infinite admissible path has a cycle.
 for(let id=0;id<size;id++){if(state[id])continue;starts++;let path=[],x=id;while(x>=0&&!state[x]){state[x]=1;path.push(x);visits++;let y=next(x);if(y>=0){edges++;if(controls<2000&&(rnd()%97===0))check(x,y);}x=y;}maxPath=Math.max(maxPath,path.length);if(x>=0&&state[x]===1){let cycle=path.slice(path.indexOf(x));for(let j=0;j<cycle.length;j++)check(cycle[j],cycle[(j+1)%cycle.length]);return{p,w,nodes:N.length,size,visits,edges,starts,maxPath,controls,witness:cycle.map(id=>({head:decode(id%count),r:N[Math.floor(id/count)].r,q:N[Math.floor(id/count)].q}))};}for(let j of path)state[j]=2;}
 return {p,w,nodes:N.length,size,visits,edges,starts,maxPath,controls,witness:null};
}
if(require.main===module){let specs=process.argv.slice(2).map(x=>x.split(':').map(Number));for(let [p,maxW] of specs){let N=build(p);for(let w=0;w<=maxW;w++){let r=run(p,w,N);console.log(JSON.stringify(r));if(r.witness)process.exit(0);}}}
module.exports={build,run};
