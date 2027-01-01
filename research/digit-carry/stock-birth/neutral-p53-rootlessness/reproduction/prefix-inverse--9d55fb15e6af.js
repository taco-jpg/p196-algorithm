(flags,P,W,{cap=1e6,minNine=1}={})=>{
function inv(g){function dec(p){return g?{l:Math.floor(p/20),h:Math.floor(p/10)%2,d:p%10}:{l:p>>1,h:p&1,d:0}}function enc(l,h,d){return g?20*l+10*h+d:2*l+h}return Array.from({length:g?40:4},(_,p)=>{let {l,h,d}=dec(p),T=Array.from({length:19},()=>[]);for(let x=0;x<=18;x++)for(let H=0;H<=1;H++){let L=+(x+l>=10),D=(x+H)%10;if(h===+(x+H>=10))T[(x+l)%10+(g?d:D)].push([x,enc(L,H,D)])}return T})}
let h=flags.length,F=inv(0),G=inv(1),T=flags.map(g=>g?G:F),pow=flags.map((_,i)=>40**i),init=flags.reduce((s,g,i)=>s+(g?11:0)*pow[i],0),C=new Map;
function nxt(k,y){let key=k*19+y,v=C.get(key);if(v!==undefined)return v;let p=pow.map(a=>Math.floor(k/a)%40),R=[];function loop(i,y,s){if(i<0){R.push(s);return}for(let [x,z] of T[i][p[i]][y])loop(i-1,x,s+z*pow[i])}loop(h-1,y,0);v=[...new Set(R)];C.set(key,v);return v}
function step(A,y){let B=new Set;for(let k of A){for(let v of nxt(k,y))B.add(v);if(B.size>cap)return null}return B}
function run(A,w){for(let y of w){A=step(A,y);if(!A)return null;if(!A.size)break}return A}
let A=run(new Set([init]),P);if(!A)return {flags,status:'capPrefix'};let pn=A.size;
for(let i=0;i<minNine;i++){A=step(A,9);if(!A)return {flags,status:'capNine'}}
let Q=[...A],I=new Set(Q);for(let i=0;i<Q.length;i++){for(let z of nxt(Q[i],9))if(!I.has(z)){I.add(z);Q.push(z);if(Q.length>cap)return{flags,status:'capNineClosure',pn,n:Q.length}}}
let B=run(I,W);if(!B)return{flags,status:'capWall',pn,nine:Q.length};
let target=flags.reduce((s,g,i)=>s+(i===0?(g?9:0):(g?39:3))*pow[i],0),R=[...B],J=new Set(R);
let first=J.has(target)?0:null,dep=new Map(R.map(x=>[x,0]));
for(let i=0;i<R.length;i++){for(let z of nxt(R[i],18))if(!J.has(z)){J.add(z);R.push(z);dep.set(z,dep.get(R[i])+1);if(z===target)first=dep.get(z);if(R.length>cap)return{flags,status:'cap18',pn,nine:Q.length,wall:B.size,n:R.length}}}
return {flags,status:'full',pn,nine:Q.length,wall:B.size,closure:R.length,target,hit:first,cache:C.size}
}