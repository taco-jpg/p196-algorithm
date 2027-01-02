'use strict';
const assert=(p,s)=>{if(!p)throw Error(s)};
const P=[[10,4,0],[0,4,0],[4,10,0],[3,1,0],[3,11,0],[3,10,1],[4,10,0]];
const U=[[4,9,1],[4,10,0],[4,0,0],[4,10,0]];
const V=[[4,9,1],[4,10,0],[3,1,0],[10,4,0],[9,4,1],[11,3,0],[10,3,1],[10,4,0],[9,4,1],[10,4,0],[10,3,1],[10,4,0],[10,3,1]];
const a=[{id:'aP',w:P.map(x=>x[0])},{id:'aU',w:U.map(x=>x[0]),rep:true},{id:'aV',w:V.map(x=>x[0])},{id:'center',w:[7]},{id:'bVr',w:V.map(x=>x[1]).reverse()},{id:'bUr',w:U.map(x=>x[1]).reverse(),rep:true},{id:'bPr',w:P.map(x=>x[1]).reverse()}];
const raw=[...a,{id:'triple',w:[4,14,4]},...a.slice().reverse().map(z=>({...z,id:z.id+'R',w:z.w.slice().reverse()}))];
function norm(w,c){const d=[],b=[];for(const x of w){let y=x+c;d.push(y%10);c=Math.floor(y/10);b.push(c)}return{d,b,c}}
function normalizedP(){
 let c=0,out=[];for(const seg of raw){const n=norm(seg.w,c);if(seg.rep)assert(n.c===c,'raw pump carries fixed');out.push({...seg,w:n.d});c=n.c}assert(c===1,'one extra leading digit');out.push({id:'extra',w:[1]});return out;
}
const digits=normalizedP();
function normalizedPprime(){
 let c=0,out=[],ones=[];
 for(let i=0;i<15;i++){let l=digits[i],r=digits[14-i],first=digits[15-i].w[0];
   let q=l.w.map((x,j)=>x+(j===0?first:r.w[r.w.length-j]));
   if(l.rep)assert(q.join()===l.w.map((x,j)=>x+r.w[(r.w.length-j)%r.w.length]).join(),'first/interior repeated q');
   let n=norm(q,c);if(l.rep)assert(n.c===c,'Pprime pump carries fixed');
   if(n.b.some(b=>b))ones.push([l.id,...n.b.map((b,i)=>b?i:-1).filter(i=>i>=0)]);
   out.push({...l,w:n.d});c=n.c;
 }
 let ext=norm([1],c);assert(ext.c===0,'Pprime no growth');out.push({id:'extra',w:ext.d});
 assert(JSON.stringify(ones)===JSON.stringify([['bVr',0],['centerR',0]]),'two isolated carries');
 return out;
}
const prime=normalizedPprime();
const den=9999n;
const val=w=>w.reduce((a,x,i)=>a+BigInt(x)*10n**BigInt(i),0n);
function poly(s){let a=Array(5).fill(0n),j=0,c=1n;for(let z of s){let v=val(z.w)*c;if(z.rep){a[j]-=v;a[j+1]+=v;j++}else{a[j]+=den*v;c*=10n**BigInt(z.w.length)}}return a}
const Pp=poly(digits),Rp=poly(digits.slice().reverse().map(z=>({...z,w:z.w.slice().reverse()}))),Tp=Pp.map((v,i)=>v+Rp[i]);
assert(Tp.every((x,i)=>x===poly(prime)[i]),'symbolic independent normalized T');
const t=10n**44n,H=[12213557411n,-1476420109821451190110246741n*10n**9n,11475531221n*10n**35n],pulse=den*99n*10n**20n;
assert(Tp[0]===-H[0]&&Tp[1]===pulse-H[1]&&Tp[2]===t*H[0]-H[2]&&Tp[3]===t*H[1]&&Tp[4]===t*H[2],'exact centered identity coefficients');
assert(H.reduce((a,b)=>a+b,0n)%den===0n,'H integral by z=1 mod9999');
function overlap(segments){
 let out=[],c=0;const low=segments.slice(0,7),high=segments.slice(8,15);
 for(let i=0;i<7;i++){const l=low[i],r=high[i],after=segments[9+i].w[0];
   const q=l.w.map((x,j)=>x+(j<l.w.length-1?r.w[j+1]:after));
   if(l.rep)assert(q.join()===l.w.map((x,j)=>x+r.w[(j+1)%r.w.length]).join(),'overlap repeat/terminal equality');
   const n=norm(q,c);if(l.rep)assert(n.c===c,'overlap repeat carry fixed');out.push({...l,w:n.b,q});c=n.c;
 }
 assert(c===0,'no tail carry');return out;
}
const Yb=overlap(digits),Zb=overlap(prime);
assert(Yb.every(z=>z.w.every(x=>x===0)),'true initial plus multiplication carry-free');
assert(Zb.some(z=>z.w.some(x=>x===1)),'next plus overlap nonzero');
const expand=(s,k)=>s.flatMap(z=>Array.from({length:z.rep?k:1},()=>z.w).flat());
const zipRev=a=>a.map((x,i)=>x+a[a.length-1-i]);
const rev=n=>BigInt(String(n).split('').reverse().join(''));
const step=n=>n+rev(n);
const powEval=(a,z)=>a.reduce((v,x,i)=>v+x*z**BigInt(i),0n);
const result=[];
for(let k of [0,1,2]){
 const h=20+4*k,s=2*h+4,u=s+1,z=10n**BigInt(4*k),S=10n**BigInt(s),U10=10n*S;
 const p=val(expand(digits,k)),pp=val(expand(prime,k));
 assert(p*den===powEval(Pp,z)&&rev(p)*den===powEval(Rp,z)&&pp===step(p),'P exact');
 const Hq=powEval(H,z)/den;
 assert(Hq*den===powEval(H,z)&&pp===(S-1n)*Hq+99n*10n**BigInt(h),'centered quotient');
 assert(pp-rev(pp)===99n*10n**BigInt(h)*(1n+S/10n),'two-site skew');
 const Y=(U10+1n)*p,Z=(U10+1n)*pp,WW=step(Z);
 assert(step(Y)===Z,'actual source plus retention');
 const b=expand(Zb,k),C=BigInt(b.join(''));
 assert(b.length===s-3&&C>0n,'binary overlap carry length');
 assert(WW===(U10+1n)*step(pp)-99n*S*C,'actual next overlap debt');
 assert(WW%(U10+1n)!==0n&&WW%(S-1n)!==0n,'both old factors lost');
 const endpoints=[Y,Z,WW].map(x=>String(x)[0]+String(x).at(-1));
 assert([Y,Z,WW].every(x=>x!==rev(x)),'literal safety');
 assert([Y,Z,WW].every(x=>String(x).length===3*s-1),'true width');
 result.push({k,s,head:[Y,Z,WW].map(x=>String(x).slice(0,8)),width:3*s-1,endpoints,C:String(C),oldMinusResidue:String(WW%(S-1n)),oldPlusResidue:String(WW%(U10+1n))});
}
if(typeof console!=='undefined')console.log(JSON.stringify(result));
