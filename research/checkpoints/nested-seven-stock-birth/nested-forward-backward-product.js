(starts,caps,D,{cap=500000,mark18=true}={})=>{
let PP=[1,0,0,0],FP=[1,0,0,0,1],P=40**4,pp=PP.map((_,i)=>40**i),fp=FP.map((_,i)=>40**i);
function inv(g){function dec(p){return g?{l:Math.floor(p/20),h:Math.floor(p/10)%2,d:p%10}:{l:p>>1,h:p&1,d:0}}function enc(l,h,d){return g?20*l+10*h+d:2*l+h}return Array.from({length:g?40:4},(_,p)=>{let {l,h,d}=dec(p),T=Array.from({length:19},()=>[]);for(let x=0;x<=18;x++)for(let H=0;H<=1;H++){let L=+(x+l>=10),Z=(x+H)%10;if(h===+(x+H>=10))T[(x+l)%10+(g?d:Z)].push([x,enc(L,H,Z)])}return T})}
let T=[inv(0),inv(1)],CI=new Map,CF=new Map,logs=[];
function invStack(k,y,flags,pow,cache,keepInput){let id=k*19+y,v=cache.get(id);if(v!==undefined)return v;let p=pow.map(a=>Math.floor(k/a)%40),M=new Map;function go(i,y,s,Q){if(i<0){let id=keepInput?s*19+y:s;if(!M.has(id))M.set(id,{v:s,q:Q.slice().reverse(),x:y});return}for(let [x,z] of T[flags[i]][p[i]][y])go(i-1,x,s+z*pow[i],Q.concat(x))}go(flags.length-1,y,0,[]);v=[...M.values()];cache.set(id,v);return v}
function F(k,y){return invStack(k,y,FP,fp,CF,true)}
function I(k,y){return invStack(k,y,PP,pp,CI,false)}
function edges(k,y,allow){let p=k%P,f=Math.floor(k/P),R=[];for(let b of F(f,y))if(allow===null||allow.has(b.v))for(let a of I(p,b.x))R.push({v:a.v+P*b.v,a:a.q,b:b.q});return R}
function step(A,y,allow){let B=new Set;for(let k of A){for(let e of edges(k,y,allow))B.add(e.v);if(B.size>cap)throw Error('capStep:'+B.size)}return B}
function run(A,w,k){for(let i=0;i<w.length;i++){A=step(A,w[i],new Set(D.capSets[k][i+1]));if(!A.size){logs.push({emptyAt:i,k});break}}return A}
function closure(A,y,allow){let Q=[...A],B=new Set(Q);for(let i=0;i<Q.length;i++){for(let e of edges(Q[i],y,allow))if(!B.has(e.v)){B.add(e.v);Q.push(e.v);if(Q.length>cap)throw Error('capClosure:'+Q.length)}}return B}
function terminal(k){let flags=PP.concat(FP),pow=flags.map((_,i)=>40**i),c=null,cs=[null],x=null;for(let i=0;i<9;i++){let g=flags[i],p=Math.floor(k/pow[i])%40,l=g?Math.floor(p/20):p>>1,b=g?Math.floor(p/10)%2:p&1,d=g?p%10:0;
if(i<4){if(c===null){if(l!==b)return null;c=g?2*d:null}else{if(b!==+(c+l>=10)||g)return null;c=2*((c+l)%10)}cs.push(c)}
else if(i===4){if(c===null||b!==+(c+l>=10))return null;x=(c+l)%10+d;c=null;cs.push(null)}
else{let L=+(x+l>=10),H=L;if(b!==+(x+H>=10))return null;let y=(x+l)%10+(g?d:(x+H)%10);if(g)c=2*((x+H)%10);x=y;cs.push(c)}
}return x===0&&c===0?cs:null}
function marker(A,y,k){let B=new Set,byF=new Map,allowed=new Set(D.stockSets[k].mark);for(let v of A){let f=Math.floor(v/P);if(!allowed.has(f))continue;let p=v%P,L=byF.get(f)||[];L.push(p);byF.set(f,L)}
let loopCounts={one:0,two:0,more:0};
for(let [f,ps] of byF){let Floops=F(f,y).filter(e=>e.v===f&&(!mark18||k!==1||e.q[4]===9)),X=[...new Set(Floops.map(e=>e.x))],Q=ps.slice(),Iset=new Set(Q),E=new Map;
for(let t=0;t<Q.length;t++){let p=Q[t],S=new Set;for(let x of X)for(let e of I(p,x)){S.add(e.v);if(!Iset.has(e.v)){Iset.add(e.v);Q.push(e.v)}}E.set(p,[...S])}
let live=new Set(Q),old=-1;while(old!==live.size){old=live.size;live=new Set([...live].filter(p=>E.get(p).some(v=>live.has(v))))}
// Nodes surviving recurrent reach may be transient; compute cyclic SCC exactly
let rev=new Map(Q.map(p=>[p,[]]));for(let p of live)for(let q of E.get(p))if(live.has(q))rev.get(q).push(p);
let seen=new Set,ord=[];for(let p of live)if(!seen.has(p)){let S=[p],J=[0];seen.add(p);while(S.length){let a=S.at(-1),j=J.at(-1);if(j===E.get(a).length){ord.push(a);S.pop();J.pop();continue}J[J.length-1]++;let v=E.get(a)[j];if(live.has(v)&&!seen.has(v)){seen.add(v);S.push(v);J.push(0)}}}
let used=new Set;for(let i=ord.length-1;i>=0;i--){let p=ord[i];if(used.has(p))continue;let S=[p];used.add(p);for(let j=0;j<S.length;j++)for(let q of rev.get(S[j]))if(!used.has(q)){used.add(q);S.push(q)}if(S.length===1&&!E.get(p).includes(p))continue;for(let q of S){B.add(q+P*f);if(E.get(q).includes(q))loopCounts.one++;else if(E.get(q).some(v=>E.get(v).includes(q)))loopCounts.two++;else loopCounts.more++}}
}return {B,loopCounts}
}
let A=new Set(starts);try{for(let k=0;k<4;k++){let y=[9,18,9,0][k],S=D.stockSets[k];A=run(A,caps[k],k);logs.push({part:'cap',k,n:A.size,cache:[CI.size,CF.size]});if(!A.size)return{status:'empty',logs};A=closure(A,y,new Set(S.pre));logs.push({part:'preClosure',k,n:A.size,cache:[CI.size,CF.size]});let {B,loopCounts}=marker(A,y,k);logs.push({part:'mark',k,n:B.size,loopCounts});if(!B.size)return{status:'noLoop',logs};A=closure(B,y,new Set(S.post));let ends=new Set(S.end);logs.push({part:'postClosure',k,n:A.size});A=new Set([...A].filter(v=>ends.has(Math.floor(v/P))));logs.push({part:'stockEnd',k,n:A.size});if(!A.size)return{status:'empty',logs}}A=run(A,caps[4],4);let good=[...A].filter(k=>terminal(k));return{status:good.length?'positive':'noTerminal',logs,ends:A.size,good:good.slice(0,5),cache:[CI.size,CF.size]}}catch(e){return{status:String(e),logs,cache:[CI.size,CF.size]}}
}