'use strict';
const assert=(p,s)=>{if(!p)throw Error(s)};
const P=['1147667','8','887412321122280877887678521','1','123325889988523321','1','125876788777092221123214788','8','7667411'];
const pc=(a,b=0)=>[a,b], ap=(x,y)=>[x[0]+y[0],x[1]+y[1]],sp=(x,y)=>[x[0]-y[0],x[1]-y[1]], at=(x,k=2)=>x[0]+k*x[1],eq=(x,y)=>x[0]===y[0]&&x[1]===y[1],le=(x,y)=>at(sp(y,x))>=0&&y[1]>=x[1];
const zero=pc(0),one=pc(1),lg=x=>x.length?x.at(-1).r:zero;
function compact(T){let R=[];for(let t of T){assert(le(t.l,t.r),'ordered affine interval');if(eq(t.l,t.r))continue;assert(at(sp(t.r,t.l))>0,'nonempty for every k≥2');let z=R.at(-1);if(z&&z.v===t.v&&eq(z.r,t.l))z.r=t.r;else R.push({...t})}return R}
function base(){let T=[],l=zero;for(let j=0;j<P.length;j++){for(let x of P[j]){let len=j%2?pc(0,4):one,r=ap(l,len);T.push({l,r,v:Number(x)});l=r}}assert(eq(l,pc(86,16)),'Pprime width');return compact(T)}
function shift(T,a){return T.map(t=>({l:ap(t.l,a),r:ap(t.r,a),v:t.v}))}
function reflected(T,L){return T.slice().reverse().map(t=>({l:sp(L,t.r),r:sp(L,t.l),v:t.v}))}
function linear(terms,L){
 let points=[zero,L,...terms.flatMap(([T])=>T.flatMap(z=>[z.l,z.r]))];let U=[...new Map(points.map(x=>[x.join(','),x])).values()].sort((a,b)=>at(a)-at(b)||a[1]-b[1]);let result=[];
 for(let j=0;j<U.length-1;j++){let l=U[j],r=U[j+1];assert(le(l,r),'affine order for every k>=2');assert(at(sp(r,l))>0,'no moving zero interval');
 let v=0;for(let [T,c] of terms){let t=T.find(x=>le(x.l,l)&&le(r,x.r));if(t)v+=c*t.v;else assert(T.every(x=>le(r,x.l)||le(x.r,l)),'wholly outside or whole piece')}
 result.push({l,r,v})}
 assert(eq(U[0],zero)&&eq(U.at(-1),L),'full width');return compact(result)
}
function normalize(T,L){
 let D=[],C=[],b=0;
 for(let {l,r,v} of T){assert(v>=0&&v<=18,'actual raw bounds');let c=Math.floor((v+b)/10),u=(v+b)%10;
 // With binary carry, a constant nonnegative raw digit interval has stable outgoing carry after its first column.
 assert(Math.floor((v+c)/10)===c,'idempotent carry');if(u===(v+c)%10)D.push({l,r,v:u});else {let a=ap(l,one);assert(le(a,r),'first digit exists'); D.push({l,r:a,v:u}); if(!eq(a,r))D.push({l:a,r,v:(v+c)%10})}
 C.push({l,r,v:c});b=c}
 assert(b===0,'no overflow');assert(D.at(-1).v>0,'true leading digit');return {D:compact(D),C:compact(C)}
}
const d=pc(86,16),u=pc(45,8),L=pc(131,24),c=pc(65,12),Pp=base();
const Qn=normalize(linear([[Pp,1],[reflected(Pp,d),1]],d),d);
const Zn=normalize(linear([[Pp,1],[shift(Pp,u),1]],L),L);
const Vn=normalize(linear([[Qn.D,1],[shift(Qn.D,u),1]],L),L);
const Wn=normalize(linear([[Zn.D,1],[reflected(Zn.D,L),1]],L),L);
const K=linear([[Zn.C,2],[Wn.C,1],[Qn.C,-1],[shift(Qn.C,u),-1],[Vn.C,-1]],L);
const kg=K.filter(z=>z.v).map(z=>[sp(z.l,c),sp(z.r,c),z.v]);
assert(JSON.stringify(kg)===JSON.stringify([[[-2,0],[-1,0],-1],[[2,0],[4,0],1]]),'exact K support');
const qq=T=>linear([[T,1],[reflected(T,L),1]],L);
const qdiff=linear([[qq(Wn.D),1],[qq(Vn.D),-1]],L).filter(z=>z.v).map(z=>[sp(z.l,c),sp(z.r,c),z.v]);
const qwant=[[-4,1],[-3,-9],[-1,-1],[1,-1],[3,-9],[4,1]].map(([i,v])=>[[i,0],[i+1,0],v]);
assert(JSON.stringify(qdiff)===JSON.stringify(qwant),'actual six centered raw changes');
const dig=(T,x)=>{let t=T.find(z=>le(z.l,x)&&le(ap(x,one),z.r));assert(t,'literal digit');return t.v}
assert(Array.from({length:9},(_,j)=>dig(Vn.D,ap(c,pc(j-4)))).join('')==='890647997','literal center block');
assert([0,1,2].map(i=>dig(Vn.D,pc(i))).join('')==='228'&&[0,1,2].map(i=>dig(Vn.D,sp(L,pc(i+1)))).join('')==='229','nonpal exterior');
const val=w=>w.reduce((a,x,i)=>a+BigInt(x)*10n**BigInt(i),0n), rev=n=>BigInt(String(n).split('').reverse().join('')),step=n=>n+rev(n),raw=n=>String(n).split('').map((x,i,a)=>Number(x)+Number(a[a.length-1-i])).join(',');
function literal(k){let p=P.flatMap((s,j)=>Array.from(j%2?s.repeat(4*k):s,Number)),pp=val(p),S=10n**BigInt(44+8*k),v=(10n*S+1n)*step(pp),w=step((10n*S+1n)*pp),mid=BigInt(65+12*k-4),a=v-1089n*10n**mid;
 assert(raw(a)===raw(w)&&step(a)===step(w),'original same next');assert([w,v,a].every(n=>String(n).length===131+24*k&&rev(n)!==n),'true width and nonpal');
 return {k,head:[w,a].map(n=>String(n).slice(0,8)),width:String(w).length,patch:String(v-a)}}
const report={symbolic:'all k>=2',kg,qdiff,literal:[0,1,2].map(literal)};
if(typeof console!=='undefined')console.log(JSON.stringify(report));
