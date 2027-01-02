function run(){
const P=[1,0,1,0,0,1,0,1,0,1,1,0],G=[0,0,1,0,0,0,1,0,0,0,1,0],rev=a=>a.slice().reverse(),eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
function norm(a,c){let d=[];for(let q of a){let x=q+c;d.push(x%10);c=x>=10?1:0}return[d,c]}
let H=[],h=[2,11,1,1,11,17,14,3,9,3,0,0,12,13,16,4,9,6,6,4,6,4,8,14,12,18,14,0,12,11,0,16,14,12,7,4,2,0,0,12,3,11,11,3,6,6,14,12,14,12,12,11,14],h0=h;
for(let t=0;t<12;t++){H.push(h);let [d,p]=norm(h,0),[e,g]=norm(rev(h),1-p);if(p!==P[t]||g!==G[t])throw Error("calendar");e.reverse();if(g){d.push(9*(1-p));e.unshift(1)}h=d.map((x,i)=>x+e[i]);while(h.at(-1)===9)h.pop()}if(!eq(h,h0))throw Error("head");
function bridge(a,t,q){let p=P[t],g=G[t],b=+(q>=10),s=q-9*b,Q=2*s,[d,bb]=norm(a,p),[e,c]=norm(rev(a),b);if(bb!==b||c!==1-p)return null;e.reverse();if(g){d.push(s);e.unshift(9*p)}let z=d.map((x,i)=>x+e[i]),l=0,r=0;while(l<z.length&&z[l]===9)l++;while(z.length-r>l&&z[z.length-r-1]===Q)r++;return[z.slice(l,z.length-r),Q,l,r]}
const fill=(n,x)=>Array(n).fill(x);
function full(t,a,q,k,m){let h=H[t];return h.concat(fill(k,9),a,fill(m,q),rev(a),fill(k,9),rev(h))}
function check(t,a,q,v){let [z,Q,l,r]=v,g=G[t],u=(t+1)%12,k=8,m=9,k2=k+H[t].length-H[u].length+l,m2=m-g+2*r;let old=full(t,a,q,k,m),[d,c]=norm(old,0);if(c)d.push(1);let target=full(u,z,Q,k2,m2),actual=d.map((x,i)=>x+d[d.length-1-i]);let n=BigInt(rev(d).join("")),rn=BigInt(rev(n.toString().split("")).join(""));if(c!==g||!eq(actual,target)||n===rn||n+rn!==target.reduceRight((s,x)=>10n*s+BigInt(x),0n))throw Error("physical "+JSON.stringify({t,a,q,v,k2,m2}));}
let stats={roots:0,clocks:0,failed:0,empty:0,cutoff:0,cycles:0,nondepleting:0,controls:0,max:0},best=null,witness=null,seed=927173;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)}
function trial(a,t,q){stats.roots++;let orig={a:a.slice(),t,q},seen=new Map(),K=0,M=0;for(let i=0;i<160;i++){if(!a.length){stats.empty++;return}if(a.length>256){stats.cutoff++;return}let key=t+":"+q+":"+a.join(",");if(seen.has(key)){stats.cycles++;let [k,m]=seen.get(key);if(K>=k&&M>=m){stats.nondepleting++;witness={orig,a,t,q,gains:[K-k,M-m]}}return}seen.set(key,[K,M]);let v=bridge(a,t,q);if(!v){stats.failed++;if(i>stats.max){stats.max=i;best={orig,a,t,q,K,M}}return}if(stats.controls<24000&&v[0].length){check(t,a,q,v);stats.controls++}let [z,Q,l,r]=v,u=(t+1)%12;K+=H[t].length-H[u].length+l;M+=-G[t]+2*r;a=z;q=Q;t=u;stats.clocks++}stats.cutoff++}
for(let t=0;t<12&&!witness;t++)for(let q=0;q<=18&&!witness;q+=2){for(let n=1;n<=(t===0?4:3)&&!witness;n++)for(let x=0;x<19**n&&!witness;x++){let a=[],v=x;for(let i=0;i<n;i++){a.push(v%19);v=Math.floor(v/19)}if(a[0]===9||a.at(-1)===q)continue;trial(a,t,q)}for(let i=0;i<2500&&!witness;i++){let n=4+rnd(64),a=Array.from({length:n},()=>rnd(19));if(a[0]===9||a.at(-1)===q)continue;trial(a,t,q)}}
return {stats,best,witness}
}
console.log(JSON.stringify(run(),null,2));
