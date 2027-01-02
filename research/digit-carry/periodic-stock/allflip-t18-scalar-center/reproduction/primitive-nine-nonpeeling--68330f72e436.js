// Corrected exact all-time nonpeeling obstruction for primitive9 w2.
// Special K outer sum s0 unique recurrent waveform (see bounded-cap-obstruction.js).
// For k ordinary layers, incoming units carry propagates inward from e1=0:
// e_next=floor((s+e)/10). High carry c propagates outward from arbitrary
// deeper d in {0,1}: c=floor((s+c_next)/10). Complemented digits
// aa=9-(s+c_next)%10, bb=9-(s+e)%10.
// F pair sum aa+bb. G starts deeper prepend p=9-s0-c1, then pair sum p+bb,
// passing aa as the next layer's prepend. No temporal periodicity assumed.
// A path infinite in time on any deeper word projects into the recurrent
// trim of every finite vector graph. Exact staged product preserves only
// coaccessible/live prefix vectors when adding one deeper sum 0..18.
// If widths grow without bound and no peel, k=3 layers eventually exist,
// so empty recurrence excludes any indefinitely nonpeeling core for w2.
// No claim about recurrent peels, actual exterior, or general allflip clocks.
const w="001010101",T=w.length,s0=[4,8,0,8,1,7,2,6,4];
function extend(L,k){let nodes=[],ix=new Map;for(let a of L)for(let x=0;x<=18;x++){let b=[...a,x],key=b.join(",");ix.set(key,nodes.length);nodes.push(b)}let E=[],A=Array.from({length:nodes.length},()=>[]),R=Array.from({length:nodes.length},()=>[]);
for(let i=0;i<nodes.length;i++){let [t,...s]=nodes[i],g=w[t]==="1",j=(t+1)%T;for(let d=0;d<2;d++){let c=Array(k+1);c[k]=d;for(let a=k-1;a>=0;a--)c[a]=Math.floor((s[a]+c[a+1])/10);if(!g&&c[0]!==17-2*s0[t]-s0[j])continue;let p=9-s0[t]-c[0],e=0,u=[];for(let a=0;a<k;a++){let aa=9-(s[a]+c[a+1])%10,bb=9-(s[a]+e)%10;u.push((g?p:aa)+bb);p=aa;e=Math.floor((s[a]+e)/10)}let ii=ix.get([j,...u].join(","));if(ii!==undefined){E.push([i,ii,d]);A[i].push(ii);R[ii].push(i)}}}
let n=nodes.length,l=new Uint8Array(n);l.fill(1);let Q=[],ind=R.map(x=>x.length),out=A.map(x=>x.length);for(let i=0;i<n;i++)if(!ind[i]||!out[i]){l[i]=0;Q.push(i)}for(let i of Q){for(let a of R[i])if(l[a]&&!--out[a]){l[a]=0;Q.push(a)}for(let a of A[i])if(l[a]&&!--ind[a]){l[a]=0;Q.push(a)}}let live=nodes.filter((x,i)=>l[i]),es=E.filter(([a,b])=>l[a]&&l[b]);return{n,all:E.length,live,es:es.map(([a,b,d])=>[nodes[a],nodes[b],d])}}
function solve(){let L=Array.from({length:T},(_,i)=>[i]),hist=[];for(let k=1;k<=3;k++){let r=extend(L,k);L=r.live;hist.push({k,n:r.n,all:r.all,live:L.length,e:r.es.length,phases:Array.from({length:T},(_,i)=>L.filter(x=>x[0]===i).length)});if(!L.length||L.length>10000)break}return{hist,L}}

let result=solve();console.log(JSON.stringify(result));let h=result.hist;if(h.length!==3||h[0].n!==171||h[0].all!==247||h[0].live!==14||h[0].e!==20||h[1].n!==266||h[1].all!==380||h[1].live!==9||h[1].e!==10||h[2].n!==171||h[2].all!==190||h[2].live!==0)throw Error("unexpected exact graph");console.log("PASS corrected primitive9 nonpeeling obstruction");
