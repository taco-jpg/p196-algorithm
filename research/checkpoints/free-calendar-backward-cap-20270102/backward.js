// Node 22; exact backwards physical single-tile cap synthesis.
const key=(q,r,c)=>q.join(',')+'|'+r+'|'+c;
const nk=(i,H)=>i+':'+H.join(',');
function norm(q,c=0){let d=[],C=[];for(let x of q){C.push(c);let z=x+c;d.push(z%10);c=z>=10?1:0}return [d,c,C]}
function build(p){
 let S=[],ix=new Map();
 for(let r=0;r<2*p;r++){
  let q=Array(p).fill(-1);
  function rec(){let i=q.indexOf(-1);if(i<0){for(let c=0;c<2;c++){let [d,h,C]=norm(q,c);if(h===c){let id=S.length;ix.set(key(q,r,c),id);S.push({q:q.slice(),r,c,d,C,in:[],out:[]})}}return}
   let j=(r-1-i+2*p)%p, center=r%2?((r-1)/2)%p:-1;
   for(let v=0;v<=18;v+=i===center||j===center?2:1){q[i]=q[j]=v;rec()}q[i]=q[j]=-1;
  }rec()
 }
 for(let i=0;i<S.length;i++){let s=S[i];for(let g=0;g<=1;g++){let R=(s.r+g)%(2*p),Q=s.d.map((d,j)=>d+s.d[(R-1-j+2*p)%p]);for(let c=0;c<2;c++){let id=ix.get(key(Q,R,c));if(id!==undefined){S[id].in.push([i,g]);s.out.push([id,g])}}}}
 return S
}
function expand(s,H,p,extra=0){let a=H.length,L=2*a+4*p+(s.r-2*a+4*p)%(2*p)+extra*2*p;return H.concat(Array.from({length:L-2*a},(_,i)=>s.q[(a+i)%p]),H.slice().reverse())}
function exact(s,H,t,K,g,p,extra=0){
 let a=H.length,b=K.length,Q=expand(s,H,p,extra),L=Q.length;
 if(!Q[0]||norm(H)[1]!==s.C[a%p])return false;
 let [D,h]=norm(Q);if(h!==g)return false;if(g)D.push(1);
 if(D.every((x,i)=>x===D[D.length-1-i]))return false;
 let R=D.length;if(R%(2*p)!==t.r||R-2*b<2*p)return false;
 let T=D.map((x,i)=>x+D[R-1-i]),E=K.concat(Array.from({length:R-2*b},(_,i)=>t.q[(b+i)%p]),K.slice().reverse());
 if(E[0]===0||T.some((x,i)=>x!==E[i])||norm(K)[1]!==t.C[b%p])return false;
 if(R%2&&T[(R-1)/2]%2)return false;
 if(extra===0){let n=BigInt(D.slice().reverse().join('')),v=BigInt(D.join(''));let [dd,gg]=norm(T);if(gg)dd.push(gg);if(BigInt(dd.reverse().join(''))!==n+v)throw Error('integer control')}
 return true
}
function parents(S,j,K,p,W,stats,emit){
 let t=S[j],b=K.length;
 for(let [i,g] of t.in){let s=S[i];for(let a=Math.max(0,b-g);a<=W;a++){
  // Source head is canonical: its innermost coefficient differs from the global tile.
  // Given actual overflow g, initial outside port is (0,g,1 if growth).
  let H=[],R=t.r, L=s.r;
  function visit(k,l,h,z){
   stats.prefix++;
   if(k===a){
    if(l!==s.C[a%p]||h!==s.C[(L-a+2*p)%p])return;
    if(a&&H[a-1]===s.q[(a-1)%p])return;
    if(!exact(s,H,t,K,g,p))return;
    if(!exact(s,H,t,K,g,p,1))throw Error('expansion disagreement');
    stats.edges++;if(a>b)stats.shrink++;emit(i,H.slice(),g);return
   }
   let y=k<b?K[k]:t.q[k%p];
   for(let x=k===0?1:0;x<=18;x++){
    let u=(x+l)>=10?1:0,A=(x+l)%10;
    if(g&&A+z!==y)continue;
    for(let v=0;v<=1;v++){
      let B=x+v-10*h;if(B<0||B>9||(!g&&A+B!==y))continue;
      H.push(x);visit(k+1,u,v,B);H.pop()
    }
   }
  }
  visit(0,0,g,g?1:-1)
 }}
}
function run(p,W,rootW,limit){
 const S=build(p),nodes=new Map(),queue=[],stats={p,W,rootW,tiles:S.length,roots:0,prefix:0,edges:0,shrink:0,expanded:0,cycle:0,limit:false};
 function add(i,H,next=null,g=0){
  let k=nk(i,H);if(nodes.has(k))return nodes.get(k);
  let n={i,H,k,next,g};nodes.set(k,n);queue.push(n);return n
 }
 for(let i=0;i<S.length;i++){let s=S[i];if(new Set(s.q).size===1)continue;for(let a=0;a<=rootW;a++){
  function r(H){if(H.length===a){if(a&&H[a-1]===s.q[(a-1)%p])return;if(norm(H)[1]!==s.C[a%p])return;let Q=expand(s,H,p);if(!Q[0])return;add(i,H);return}for(let x=H.length?0:1;x<=18;x++)r(H.concat(x))}r([])
 }}stats.roots=queue.length;
 // Each state has a unique forward physical successor; track it and detect cycles
 // by following stored pointers. Roots initially lack pointers, filled when discovered.
 for(let k=0;k<queue.length;k++){
  if(k>=limit){stats.limit=true;break}let n=queue[k];stats.expanded++;
  parents(S,n.i,n.H,p,W,stats,(i,H,g)=>{
   let v=add(i,H,n,g);
   if(v.next&&v.next!==n)throw Error('nondeterministic canonical successor');
   v.next=n;v.g=g;
   let x=n,seen=new Set([v.k]),gain=g;
   while(x){if(seen.has(x.k)){stats.cycle++;throw Error('candidate cycle '+JSON.stringify({i,H,gain,at:x.k}))}seen.add(x.k);gain+=x.g;x=x.next}
  });
 }
 stats.states=nodes.size;return stats
}
const results=[run(3,8,1,200000),run(4,7,0,200000),run(5,6,0,200000)];
console.log(JSON.stringify(results));
