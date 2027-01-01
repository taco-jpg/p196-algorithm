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
let out=new Int32Array(roots.length).fill(-2),memo=new Map(),work=0,complete=0,positive=null,error=null;
function advance(i){
 if(out[i]!==-2)return out[i];let k=roots[i],path=[],seen=new Map([[k,0]]),result=-1;
 for(;;){
  if(++work>MAXWORK)throw Error('clock cap');
  let n=next(k);if(n===null){result=-1;break}
  if(ids.has(n)){result=ids.get(n);break}
  if(memo.has(n)){result=memo.get(n);break}
  if(seen.has(n)){positive={start:n,cycleLength:path.length+1-seen.get(n),internal:true};result=-1;break}
  seen.set(n,path.length+1);path.push(n);k=n;
 }
 for(let p of path){if(memo.size+roots.length>=MAXCACHE)break;memo.set(p,result)}
 out[i]=result;complete++;return result;
}
let color=new Uint8Array(roots.length),rootIndex=0;
try{
 for(;rootIndex<roots.length&&!positive;rootIndex++){
  if(color[rootIndex])continue;
  let path=[],ix=new Map(),i=rootIndex;
  while(i>=0&&!color[i]&&!positive){ix.set(i,path.length);path.push(i);color[i]=1;i=advance(i)}
  if(!positive&&i>=0&&color[i]===1&&ix.has(i))positive={start:roots[i],rootCycle:path.slice(ix.get(i)).map(j=>roots[j])};
  for(let j of path)color[j]=2;
 }
}catch(e){error=String(e)}
function verify(p){
 let start=p.start,k=start,local=[],stock=20,{t,q,z}=dec(start),full=P53[t].concat(Array(stock).fill(9),q),high=full.map(x=>Math.min(x,9)),low=full.map((x,i)=>x-high[i]),n=BigInt(high.join('')+(z<0?'':z)+low.reverse().join('')),seed=n,cycled=false;
 for(let t0=0;t0<MAXWORK;t0++){
  let d=String(n).split('').map(Number),qs=Array.from({length:d.length>>1},(_,i)=>d[i]+d[d.length-1-i]),st=dec(k);
  A(qs.slice(0,54).join(',')===P53[st.t].join(',')&&n!==R(n),'literal P53 actual safe prefix');
  let rest=qs.slice(54),m=0;while(rest[0]===9){rest.shift();m++}
  A(rest.join(',')===st.q.join(',')&&(d.length%2?d[d.length>>1]:-1)===st.z,'literal normalized actual row');
  local.push({t:st.t,stock:m,q:st.q,z:st.z});let n1=n+R(n);
  A(String(n1).length-String(n).length===g[st.t],'literal true growth');
  n=n1;k=next(k);A(k!==null,'actual cycle next missing');
  if(k===start){let d1=String(n).split('').map(Number),qs1=Array.from({length:d1.length>>1},(_,i)=>d1[i]+d1[d1.length-1-i]),r1=qs1.slice(54),s1=0;while(r1[0]===9){r1.shift();s1++}
    A(s1>stock&&r1.join(',')===q.join(',')&&(d1.length%2?d1[d1.length>>1]:-1)===z&&qs1.slice(0,54).join(',')===P53[t].join(','),'literal nondepleting return');
    return {seed:String(seed),cycleClocks:t0+1,stockGain:s1-stock,local,final:String(n)};
  }
 }
 throw Error('cycle verification clock cap');
}
let physical=null;if(positive){try{physical=verify(positive)}catch(e){error=String(e);positive=null}}
console.log(JSON.stringify({status:physical?'PROVED_LITERAL_PERSISTENT_CYCLE':error?'UNKNOWN':'COMPLETE_NO_PERSISTENT_P53',error,small,hub,roots:roots.length,rootIndex,complete,work,cache:memo.size,positive:physical,scope:'persistent exact P53 Opp-nine exterior; conditional finite-return reduction'}));
