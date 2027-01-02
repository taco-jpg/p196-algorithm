'use strict';
function check(){

const SS=[];for(let p=0;p<=18;p++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(a===0?p<=9:p>=9)SS.push([p,a,b]);
const sk=s=>s.join(','),idx=new Map(SS.map((s,i)=>[sk(s),i])),Gtab=[],Btab=[];
for(let i=0;i<SS.length;i++){Gtab[i]=Array.from({length:19},()=>[]);Btab[i]=Array.from({length:19},()=>[])}
for(let i=0;i<SS.length;i++){let [p,a,b]=SS[i];for(let j=0;j<SS.length;j++){let[r,c,d]=SS[j];if(c!==Math.floor((r+a)/10)||Math.floor((p+d)/10)!==b)continue;let l=r+a-10*c,h=p+d-10*b,v=l+h;if(v<0||v>18)throw Error('digit');let e={j,l,h};Gtab[i][v].push(e);Btab[j][v].push({j:i,l,h})}}
const P=[[10,4,0],[0,4,0],[4,10,0],[3,1,0],[3,11,0],[3,10,1],[4,10,0]],U=[[4,9,1],[4,10,0],[4,0,0],[4,10,0]],V=[[4,9,1],[4,10,0],[3,1,0],[10,4,0],[9,4,1],[11,3,0],[10,3,1],[10,4,0],[9,4,1],[10,4,0],[10,3,1],[10,4,0],[10,3,1]];
const okc=c=>Number.isInteger(c)&&c>=1&&c<=3;
const key=s=>s.join(',');
let initial=new Map(),nf=0,rankf=0;
function frame(path,eds,depth){if(depth===5){
 nf++;let [e0,e1,e2,e3,e4]=eds,lo=path[0],o=path.at(-1);
 let t0=9+e4.l+e1.h,tref=18-t0,tA=e2.l+e3.h,tB=e3.l+e2.h;
 for(let cA=1;cA<=3;cA++){let cB=(tA+cA)/10,cC=(tB+cB)/10,c0=(t0+cC)/10,r0=10*cA-tref;
 if(![cB,cC,c0,r0].every(okc))continue;rankf++;let st=[idx.get('9,0,1'),lo,o,e0.h,c0,r0];initial.set(key(st),{st,frame:{path,eds,cA,cB,cC,c0,r0},hist:[]})}
 return}
 let v=[4,4,14,4,4][depth];for(let ed of Gtab[path.at(-1)][v])frame([...path,ed.j],[...eds,ed],depth+1)}
for(let i=0;i<SS.length;i++)frame([i],[],0);
function advance(map,prev,label,center=false){let [A,B,E]=label,out=new Map(),a=prev[0],b=prev[1],v=a+B,Q=A+v+b;
 for(let rec of map.values()){let [hi,lo,o,bh,c,r]=rec.st;for(let e1 of Gtab[hi][A]){if(center&&e1.j!==lo)continue;for(let e2 of Btab[lo][B]){if(center&&e2.j!==hi)continue;for(let e3 of Gtab[o][v]){let t=e1.l+e3.l+bh,nc=(t+c)/10,nr=10*r-(Q-t);if(!okc(nc)||!okc(nr))continue;if(center&&(nc!==nr||SS[e3.j][0]%2||SS[e3.j][1]!==SS[e3.j][2]))continue;let st=[e1.j,e2.j,e3.j,e2.h,nc,nr];let k=key(st);if(!out.has(k))out.set(k,{st,frame:rec.frame,hist:[...rec.hist,{hi:e1,lo:e2,o:e3,t,nt:Q-t,st}]});}}}}
 return out}
function word(map,prev,labels){let counts=[];for(let lab of labels){map=advance(map,prev,lab);counts.push(map.size);prev=lab}return {map,counts,last:prev}}
let p=word(initial,P[0],P.slice(1)),seen=new Map(),cur=p.map,k=0,reports=[];
let hit=null,terminalCounts=null,repeat=null;
while(true){
 let marker=Array.from(cur.keys()).sort().join(';');if(seen.has(marker)){repeat={from:seen.get(marker),to:k};break}seen.set(marker,k);
 let v=word(cur,P.at(-1),V);let t=advance(v.map,V.at(-1),[7,7,0],true);reports.push({k,boundary:cur.size,terminal:v.map.size,accepted:t.size});
 if(t.size){hit=t.values().next().value;terminalCounts=v.counts;break}
 if(!cur.size){repeat={empty:k};break}
 cur=word(cur,P.at(-1),U).map;k++;
 if(k>10000)throw Error('fixed relation bound budget');
}

let labels=P.concat(V),h=labels.length,s=2*h+4,u=s+1,L=3*s-2;
let a=labels.map(x=>x[0]).concat([7],labels.map(x=>x[1]).reverse()),pol=a.concat([4,14,4],a.slice().reverse()),q=Array(L).fill(0);for(let i=0;i<pol.length;i++){q[i]+=pol[i];q[i+u]+=pol[i]}
let gcur=new Map([[idx.get('9,0,1'),{st:idx.get('9,0,1'),path:[idx.get('9,0,1')],eds:[]}]]);for(let i=1;i<L/2;i++){let nxt=new Map();for(let r of gcur.values())for(let ed of Gtab[r.st][q[i]])if(!nxt.has(ed.j))nxt.set(ed.j,{st:ed.j,path:[...r.path,ed.j],eds:[...r.eds,ed]});gcur=nxt}
let witness=Array.from(gcur.values()).find(r=>SS[r.st][0]%2===0&&SS[r.st][1]===SS[r.st][2]);if(!witness)throw Error('no original growing path');
let raw=witness.path.map(i=>SS[i][0]);raw=raw.concat(raw.slice(0,-1).reverse());let dx=Array(raw.length).fill(0);for(let i=0;i<raw.length/2-0.5;i++){dx[i]=Math.min(9,raw[i]);dx[raw.length-1-i]=raw[i]-dx[i]}dx[(raw.length-1)/2]=raw[(raw.length-1)/2]/2;if(dx.at(-1)===0){dx[dx.length-1]=1;dx[0]-=1}
let X=BigInt(dx.slice().reverse().join('')),N2=X+BigInt(X.toString().split('').reverse().join(''));
let digits=Array.from(N2.toString(),Number).reverse(),td=Array(s).fill(0);if(digits.length!==L)throw Error('width');
for(let i=0;i<L;i++){if(digits[i]+digits[L-1-i]!==q[i])throw Error('raw mismatch');td[i%s]+=digits[i]}
for(let j=1;j<=h;j++){let a_i=witness.eds[j-1].l,o_i=witness.eds[s+j-1].l,b_i=witness.eds[s-3-j-1].h;if(a_i+o_i+b_i!==td[j])throw Error('traversal indexing '+j)}
let b0high=witness.eds[s-4-1].h,framePath=witness.path.slice(s-4-1,s+1);
let t0=9+witness.eds[s-1].l+witness.eds[s-3-1].h;
let tA=witness.eds[s-2-1].l+witness.eds[s-1-1].h,tB=witness.eds[s-1-1].l+witness.eds[s-2-1].h;
if(t0!==td[0]||tA!==td[s-2]||tB!==td[s-1])throw Error('frame indexing');
let Y=N2+BigInt(N2.toString().split('').reverse().join('')),M=10n**BigInt(s)-1n;
let actual={s,h,L,X:String(X),N2:String(N2),Y:String(Y),rankRemainder:String(N2%M),tdPrefix:td.slice(0,7),tdFrame:[td[s-3],td[s-2],td[s-1],td[0]],framePath:framePath.map(i=>SS[i]),safe:[X,N2,Y].every(n=>n.toString()!==n.toString().split('').reverse().join(''))}

return {actual,stateCount:SS.length,frames:nf,rankFrames:rankf,initial:initial.size,prefix:p.counts,reports,repeat,k,hit,terminalCounts,SS,P,U,V}

}
const r=check();if(r.frames!==6||r.rankFrames!==2||r.initial!==2||r.prefix.join()!=='4,8,2,4,0,0'||r.hit!==null||!r.actual.safe)throw Error('exact rank prefix certificate mismatch');
if(typeof console!=='undefined')console.log(JSON.stringify({frames:r.frames,rankFrames:r.rankFrames,initial:r.initial,prefix:r.prefix,actual:r.actual,reports:r.reports}));
r
