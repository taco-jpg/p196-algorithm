(row,flags,markKinds,cap=2e6)=>{
function inv(g){function dec(p){return g?{l:Math.floor(p/20),h:Math.floor(p/10)%2,d:p%10}:{l:p>>1,h:p&1,d:0}}function enc(l,h,d){return g?20*l+10*h+d:2*l+h}return Array.from({length:g?40:4},(_,p)=>{let {l,h,d}=dec(p),T=Array.from({length:19},()=>[]);for(let x=0;x<=18;x++)for(let H=0;H<=1;H++){let L=+(x+l>=10),D=(x+H)%10;if(h===+(x+H>=10))T[(x+l)%10+(g?d:D)].push([x,enc(L,H,D)])}return T})}
let h=flags.length,F=inv(0),G=inv(1),T=flags.map(g=>g?G:F),pow=flags.map((_,i)=>40**i),init=flags.reduce((s,g,i)=>s+(g?11:0)*pow[i],0),C=new Map;
function nxt(k,y){let key=k*19+y,v=C.get(key);if(v!==undefined)return v;let p=pow.map(a=>Math.floor(k/a)%40),R=[];function loop(i,y,s,Q){if(i<0){R.push({v:s,q:Q.slice().reverse()});return}for(let [x,z] of T[i][p[i]][y])loop(i-1,x,s+z*pow[i],Q.concat(x))}loop(h-1,y,0,[]);C.set(key,R);return R}
let q=row.q,A=[];for(let i=0;i<q.length;){let j=i+1;while(j<q.length&&q[j]===q[i])j++;if(j-i>=8&&[0,9,18].includes(q[i]))A.push([i,j,q[i]]);i=j}
let M=new Map([[init,{w:[],qs:[],marks:[]}]]),logs=[],off=0;
function step(B,y){let D=new Map;for(let [p,u] of B)for(let e of nxt(p,y))if(!D.has(e.v))D.set(e.v,{w:u.w.concat(y),qs:u.qs.concat([e.q]),marks:u.marks});return D}
function run(B,w){for(let y of w){B=step(B,y);if(B.size>cap)throw Error('cap');if(!B.size)break}return B}
function closure(B,y){let Q=[...B.keys()],D=new Map(B);for(let i=0;i<Q.length;i++){let p=Q[i],u=D.get(p);for(let e of nxt(p,y))if(!D.has(e.v)){D.set(e.v,{w:u.w.concat(y),qs:u.qs.concat([e.q]),marks:u.marks});Q.push(e.v);if(Q.length>cap)throw Error('capClosure')}}return D}
for(let k=0;k<A.length;k++){let [a,b,y]=A[k];M=run(M,q.slice(off,a));logs.push({phase:'cap',k,n:M.size});let kind=markKinds[k];if(kind){M=closure(M,y);let D=new Map;for(let [p,u] of M)for(let e of nxt(p,y))if(kind.every((x,j)=>x<0||e.q[j]===x&&Math.floor(e.v/pow[j])%40===Math.floor(p/pow[j])%40)){if(!D.has(e.v))D.set(e.v,{w:u.w.concat(y),qs:u.qs.concat([e.q]),marks:u.marks.concat([{k,i:u.w.length,p,v:e.v,q:e.q}])})}logs.push({phase:'marked',k,n:D.size});M=closure(D,y)}else{M=run(M,new Array(16).fill(y));M=closure(M,y)}logs.push({phase:'closure',k,n:M.size});if(!M.size)return{status:'empty',logs};off=b}
M=run(M,q.slice(off));
function terminal(k){let cs=[null];for(let i=0;i<h;i++){let g=flags[i],p=Math.floor(k/pow[i])%40,l=g?Math.floor(p/20):p>>1,b=g?Math.floor(p/10)%2:p&1,d=g?p%10:0,c=cs.at(-1);if(c===null){if(l!==b)return null;cs.push(g?2*d:null)}else{if(b!==+(c+l>=10)||g)return null;cs.push(2*((c+l)%10))}}return cs.at(-1)===row.c?cs:null}
let N=[];for(let [p,u] of M){let c=terminal(p);if(c)N.push({p,c,...u})}
return{status:N.length?'positive':'noTerminal',logs,ends:M.size,good:N.length,witness:N[0]}
}