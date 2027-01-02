function outerSearch(){
const G=[0,0,1,0,0,0,1,0,0,0,1,0],rev=a=>a.slice().reverse(),eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]),stock=k=>Array(k).fill(9);
function norm(a,c){let d=[];for(let q of a){let x=q+c;d.push(x%10);c=x>=10?1:0}return[d,c]}
const roots=[[17,12,14,14,12,17],[0,3,15,9,14,9,15,3,0],[12,9,1,10,14,14,10,1,9,12]];
function cap(a,t){let b=+(a[0]<9),[d,c]=norm(a,b);if(c!==1-b)throw Error("core");if(G[t%12])d.push(9*b);let z=d.map((x,i)=>x+d[d.length-1-i]),r=0;while(z.length>=2&&z[0]===9){z=z.slice(1,-1);r++}return[z,b,r]}
let cores=roots.map(root=>{let rows=[],p=[],r=[],a=root,t=0;do{rows.push(a);let [z,b,s]=cap(a,t++);p.push(b);r.push(s);a=z;if(t>48)throw Error("cycle")}while(t%12||!eq(a,root));return{rows,p,r}});
function head(a,t,p){let g=G[t%12],[d,b]=norm(a,0),[e,c]=norm(rev(a),1-p);if(b!==p||c!==g)return null;e.reverse();if(g){d.push(9*(1-p));e.unshift(1)}let z=d.map((x,i)=>x+e[i]);while(z.at(-1)===9)z.pop();if(!z.length||z[0]===0)return null;return z}
function check(a,z,t,core){let c=core.rows[t],c2=core.rows[(t+1)%core.p.length],k=20,k2=k+a.length-z.length+core.r[t],Q=a.concat(stock(k),c,stock(k),rev(a)),[d,g]=norm(Q,0);if(g)d.push(1);let expected=z.concat(stock(k2),c2,stock(k2),rev(z)),actual=d.map((x,i)=>x+d[d.length-1-i]),n=BigInt(rev(d).join("")),rn=BigInt(n.toString().split("").reverse().join(""));if(!eq(expected,actual)||g!==G[t%12]||n===rn||n+rn!==expected.reduceRight((s,x)=>s*10n+BigInt(x),0n))throw Error("check")}
let stats={roots:0,clocks:0,failures:0,cutoffs:0,cycles:0,physicalChecks:0,maxClocks:0},best=null,witness=null,rng=196196;function rnd(n){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return(rng>>>0)%n}
function trial(a,core,o){let T=core.p.length,seen=new Map(),hist=[],orig=a.slice();stats.roots++;for(let u=0;u<256;u++){let t=(o+u)%T,key=t+":"+a.join(",");if(seen.has(key)){stats.cycles++;witness={core,phase:t,head:a,history:hist.slice(seen.get(key))};return}if(a.length>256){stats.cutoffs++;return}seen.set(key,u);hist.push(a);let z=head(a,t,core.p[t]);if(!z){stats.failures++;if(u>stats.maxClocks){stats.maxClocks=u;best={orig,a,phase:t,o,period:T}}return}if(stats.physicalChecks<12000&&Math.abs(a.length-z.length)<10){check(a,z,t,core);stats.physicalChecks++}stats.clocks++;a=z}stats.cutoffs++}
for(let c of cores){for(let o=0;o<c.p.length;o+=12){for(let n=1;n<=4&&!witness;n++)for(let x=0;x<19**n&&!witness;x++){let a=[],v=x;for(let i=0;i<n;i++){a.push(v%19);v=Math.floor(v/19)}if(a[0]===0||a[0]>=10||a.at(-1)===9||+(a.at(-1)>9)!==c.p[o])continue;trial(a,c,o)}for(let i=0;i<100000&&!witness;i++){let n=5+rnd(100),a=Array.from({length:n},()=>rnd(19));a[0]=1+rnd(9);a[n-1]=c.p[o]?10+rnd(9):rnd(9);trial(a,c,o)}}}
return {stats,best,witness}
}
console.log(JSON.stringify(outerSearch(),null,2));
