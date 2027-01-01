(caps,{cap=102400,mark18=true}={})=>{
let flags=[1,0,0,0,1],h=flags.length,pow=flags.map((_,i)=>40**i),states=[];
for(let a=0;a<40;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++)for(let e=0;e<40;e++)states.push(a+40*b+1600*c+64000*d+2560000*e);
function inv(g){function dec(p){return g?{l:Math.floor(p/20),h:Math.floor(p/10)%2,d:p%10}:{l:p>>1,h:p&1,d:0}}function enc(l,h,d){return g?20*l+10*h+d:2*l+h}let T=Array.from({length:g?40:4},()=>Array.from({length:19},()=>[]));for(let p=0;p<T.length;p++){let {l,h,d}=dec(p);for(let x=0;x<=18;x++)for(let H=0;H<=1;H++){let L=+(x+l>=10),D=(x+H)%10;if(h===+(x+H>=10)){let z=enc(L,H,D),y=(x+l)%10+(g?d:D);T[z][y].push([x,p])}}}return T}
let F=inv(0),G=inv(1),T=flags.map(g=>g?G:F),C=new Map,logs=[];
function prev(k,y){let id=k*19+y,v=C.get(id);if(v!==undefined)return v;let p=pow.map(a=>Math.floor(k/a)%40),R=new Map;function go(i,y,s,Q){if(i<0){if(!R.has(s))R.set(s,Q.slice().reverse());return}for(let [x,z] of T[i][p[i]][y])go(i-1,x,s+z*pow[i],Q.concat(x))}go(h-1,y,0,[]);v=[...R].map(([v,q])=>({v,q}));if(C.size<150000)C.set(id,v);return v}
function step(A,y){let B=new Set;for(let p of A){for(let e of prev(p,y))B.add(e.v);if(B.size>cap)throw Error('capStep:'+B.size)}return B}
function run(A,w){for(let i=w.length-1;i>=0;i--){A=step(A,w[i]);if(!A.size){logs.push({emptyAt:i});break}}return A}
function closure(A,y){let Q=[...A],B=new Set(Q);for(let i=0;i<Q.length;i++){for(let e of prev(Q[i],y))if(!B.has(e.v)){B.add(e.v);Q.push(e.v);if(Q.length>cap)throw Error('capClosure:'+Q.length)}}return B}
function terminal(k){let C=[];for(let c0=0;c0<=18;c0+=2){let c=c0,x=null,ok=true;
for(let i=0;i<h;i++){let g=flags[i],p=Math.floor(k/pow[i])%40,l=g?Math.floor(p/20):p>>1,b=g?Math.floor(p/10)%2:p&1,d=g?p%10:0;
if(i===0){if(b!==+(c+l>=10)){ok=false;break}x=(c+l)%10+d;c=null}else{let L=+(x+l>=10),H=L;if(b!==+(x+H>=10)){ok=false;break}let y=(x+l)%10+(g?d:(x+H)%10);if(g)c=2*((x+H)%10);x=y}
}if(ok&&x===0&&c===0)C.push(c0)}return C}
let A=new Set(states.filter(k=>terminal(k).length>0));logs.push({part:'terminal',n:A.size});
try{A=run(A,caps[4]);for(let k=3;k>=0;k--){let y=[9,18,9,0][k];A=closure(A,y);logs.push({part:'preClosure',k,n:A.size,cache:C.size});let B=new Set;for(let p of A)for(let e of prev(p,y))if(e.v===p&&(!mark18||k!==1||e.q[4]===9))B.add(p);logs.push({part:'mark',k,n:B.size});if(!B.size)return{status:'noLoop',logs};A=closure(B,y);logs.push({part:'stock',k,n:A.size});A=run(A,caps[k]);logs.push({part:'cap',k,n:A.size,cache:C.size});if(!A.size)return{status:'empty',logs}}return{status:'positive',logs,starts:[...A],cache:C.size}}catch(e){return{status:String(e),logs,cache:C.size}}
}