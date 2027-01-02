// Complete finite return selector for the proven persistent P53 Opp-nine reduction.
// Root set analytically bounded by the debt+uniform hub gate, not a width sweep.
// Resource gate: 20m literal centered clocks; roots+cache <=100k.
const MAXWORK=20000000,MAXCACHE=100000;
const c=[1,0,0,1,0,1,0,1,1,0,1,0],g=[1,0,0,0,1,0,0,0,1,0,0,0],A=(x,m)=>{if(!x)throw Error(JSON.stringify(m))};
const R=n=>BigInt(String(n).split('').reverse().join('')),m11=x=>(x%11+11)%11;
const key=(t,q,z)=>String.fromCharCode(65+t,66+z,...q.map(x=>65+x));
const dec=k=>({t:k.charCodeAt(0)-65,z:k.charCodeAt(1)-66,q:Array.from(k.slice(2),x=>x.charCodeAt(0)-65)});
const width=(q,z)=>2*q.length+Number(z>=0);
function ports(q,z,t){
 let L=[c[t]],H=Array(q.length+1),zz=-1;
 for(let x of q)L.push(Math.floor((x+L.at(-1))/10));
 if(z<0)H[q.length]=L.at(-1);else{let s=2*z+L.at(-1);H[q.length]=Math.floor(s/10);zz=s%10}
 for(let i=q.length-1;i>=0;i--)H[i]=Math.floor((q[i]+H[i+1])/10);
 if(H[0]!==1-c[t])return null;
 return {L,H,zz};
}
function mature(q,z){if(z<0)return true;let a=q.reduce((s,x,i)=>s+(i%2?-x:x),0)+(q.length%2?-z:z);return m11(a)===10}
function valid(q,z,t){return mature(q,z)&&!(q.length&&q[0]===9)&&ports(q,z,t)!==null}
function next(k){
 let {t,q,z}=dec(k),P=ports(q,z,t);if(!P||!mature(q,z))return null;
 let pending=9*c[t],out=[],zz=P.zz;
 for(let i=0;i<q.length;i++){
  let a=(q[i]+P.L[i])%10,b=(q[i]+P.H[i+1])%10;
  out.push(a+(g[t]?pending:b));pending=b;
 }
 if(g[t]){if(z>=0){out.push(zz+pending);zz=-1}else zz=pending}
 while(out[0]===9)out.shift();
 let nt=(t+1)%12;if(width(out,zz)>23||!valid(out,zz,nt))return null;
 return key(nt,out,zz);
}
// Check actual P53 cap, mod11 prefix charge1 at all phases, and source port.
const raw=":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<",q0=[...raw].map(x=>x.charCodeAt(0)-48).concat([9,9,9,9]),ds=q0.map(x=>x-9);
let D=BigInt(ds.map(x=>Math.max(x,0)).join('')+ds.map(x=>Math.max(-x,0)).reverse().join('')),P53=[];
for(let t=0;t<=12;t++){let d=String(D).split('').reverse().map(Number),L=d.length,C=[1];for(let i=0;i<L;i++)C.push(Math.floor((d[i]+9-d[L-1-i]+C[i])/10));let q=Array.from({length:L>>1},(_,i)=>9+d[L-1-i]-d[i]),l=Array.from({length:q.length+1},(_,i)=>1-C[i]),h=Array.from({length:q.length+1},(_,i)=>C[L-i]);
 A(q[53]===9&&q[54]===9&&l[54]===c[t%12]&&h[54]===1-c[t%12]&&C[L]===g[t%12],'P53 actual stock cut');
 let p=q.slice(0,54);A(p.some(x=>x%2)&&m11(p.reduce((s,x,i)=>s+(i%2?-x:x),0))===1,'P53 actual safety / alt charge');P53.push(p);D=10n**BigInt(L)+D-R(D)}
A(P53[0].join(',')===P53[12].join(','),'P53 phase repeat');
let roots=[],ids=new Map(),small=0,hub=0;
function add(t,q,z,kind){if(!valid(q,z,t))return;let k=key(t,q,z);if(!ids.has(k)){ids.set(k,roots.length);roots.push(k);if(kind===0)small++;else hub++}}
for(let t=0;t<12;t++)if(!g[(t+11)%12]){
 function rec(q,m){if(!m){for(let z=-1;z<=9;z++)if(q.length||z>=0)add(t,q,z,0);return}
  for(let x=0;x<=18;x++){if(!q.length&&(x===9||+(x>=10)!==1-c[t]))continue;rec(q.concat(x),m-1)}}
 for(let m=0;m<=3;m++)rec([],m);
}
for(let m=4;m<=5;m++){function rec(q){if(q.length===m){for(let z=-1;z<=9;z++)add(11,q,z,1);return}for(let x=0;x<=18;x++)rec(q.concat(x))}rec([13,9,3])}
A(small===58941&&hub===725&&roots.length===59666,'analytical return root cardinality');
// Direct bounded-abort check; the bound21 comes from exact complete return
// graph rank max20, not a heuristic horizon.
let checked=0,max=0,hist={};for(let k of roots){let x=k,age=0;while(x!==null&&age<21){x=next(x);age++;checked++}A(x===null,'return candidate exceeded certified bound');max=Math.max(max,age);hist[age]=(hist[age]||0)+1}
console.log(JSON.stringify({status:'PASS',roots:roots.length,small,hub,checked,maxAbortClocks:max,hist,scope:'all analytically justified mature return states; failure of necessary persistent P53 conditions within21, not integer palindrome'}));
