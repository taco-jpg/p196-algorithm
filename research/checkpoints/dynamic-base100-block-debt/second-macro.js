'use strict';
const assert=require('node:assert/strict');
const rev=x=>10*(x%10)+Math.floor(x/10);
const tab=(lo,hi,fn)=>({lo,hi,v:Array.from({length:2**(hi-lo+1)},(_,w)=>fn(i=>(w>>(i-lo))&1))});
const get=(f,G)=>f.v[Array.from({length:f.hi-f.lo+1},(_,j)=>G(f.lo+j)<<j).reduce((a,b)=>a+b,0)];
function shrink(f){let lo=f.lo,hi=f.hi;
 while(lo<hi&&Array.from({length:2**(hi-lo)},(_,w)=>w).every(w=>get(f,i=>i===lo?0:(i<lo||i>hi?0:(w>>(i-lo-1))&1))===get(f,i=>i===lo?1:(i<lo||i>hi?0:(w>>(i-lo-1))&1))))lo++;
 while(lo<hi&&Array.from({length:2**(hi-lo)},(_,w)=>w).every(w=>get(f,i=>i===hi?0:(i<lo||i>hi?0:(w>>(i-lo))&1))===get(f,i=>i===hi?1:(i<lo||i>hi?0:(w>>(i-lo))&1))))hi--;
 return tab(lo,hi,G=>get(f,i=>i<lo||i>hi?0:G(i)))
}
// Verify the first macro's exact triple encoding independently.
const all=k=>Array.from({length:2**k},(_,w)=>Array.from({length:k},(_,j)=>(w>>j)&1));
const z3=(p,b,n)=>55+15*b-16*p-10*n;
const raw4=(p,b,n)=>z3(p,b,n)+10*rev(z3(n,b,p)),c4=(...w)=>Math.floor(raw4(...w)/100);
const z4=(a,p,b,n)=>raw4(p,b,n)%100+c4(a,p,b);
const raw5=(a,p,b,n,d)=>z4(a,p,b,n)+10*rev(z4(d,n,b,p)),c5=(...w)=>Math.floor(raw5(...w)/100);
const z5=(x,a,p,b,n,d)=>raw5(a,p,b,n,d)%100+c5(x,a,p,b,n);
const filter=(p,b,n)=>(22+47*p+68*b+39*n)%99;
for(let w of all(6))assert.equal(z5(...w),filter(...w.slice(2,5)));
let f=tab(-1,1,G=>filter(G(-1),G(0),G(1))),rs=[];
for(let t=0;t<5;t++){
 let old=f,mult=t===0?1:10,max=t===0?1:10,shift=-1,ql=Math.min(f.lo,shift-f.hi),qh=Math.max(f.hi,shift-f.lo),Q=G=>get(old,G)+mult*rev(get(old,i=>G(shift-i))),C=null,attempt=[];
 // Each incoming grouped carry is within [0,max]. The map is monotone in
 // that carry; equality of extreme propagations proves the exact value.
 for(let k=0;k<=1;k++){
  let lo=ql-k,hi=qh,amb=0,cf=tab(lo,hi,G=>{let l=0,h=max;for(let j=-k;j<=0;j++){let q=Q(i=>G(i+j));l=Math.floor((q+l)/100);h=Math.floor((q+h)/100)}if(l!==h)amb++;return l});
  attempt.push({k,amb,windows:cf.v.length});if(amb===0){C=shrink(cf);break}
 }
 assert(C!==null);
 let nf=shrink(tab(Math.min(ql,C.lo-1),Math.max(qh,C.hi-1),G=>Q(G)+get(C,i=>G(i-1))-100*get(C,G)));
 assert(nf.v.every(x=>x>=0&&x<=99));
 let base=nf.v[0],weights=Array.from({length:nf.hi-nf.lo+1},(_,j)=>(nf.v[1<<j]-base+99)%99),linear=nf.v.every((v,w)=>(base+weights.reduce((s,b,j)=>s+b*((w>>j)&1),0))%99===v%99);
 rs.push({t,attempt,carry:[C.lo,C.hi],next:[nf.lo,nf.hi],range:[Math.min(...nf.v),Math.max(...nf.v)],linear,base,weights,distinct:new Set(nf.v).size});
 if(t===0){assert.deepEqual(C,{lo:0,hi:0,v:[0,1]});assert.deepEqual(weights,[93,35,42,39]);assert(linear)}
 f=nf;
}
assert.deepEqual(rs.map(r=>r.attempt.map(a=>a.amb)),[[0],[4,0],[16,0],[16,0],[48,0]]);
const shift=-2,lo=Math.min(f.lo,shift-f.hi),hi=Math.max(f.hi,shift-f.lo),allowed=[],allEq=[];
const e=x=>x%10-Math.floor(x/10);
for(let w=0;w<2**(hi-lo+1);w++){
 let b=Array.from({length:hi-lo+1},(_,j)=>(w>>j)&1),G=i=>b[i-lo],x=get(f,G),y=get(f,i=>G(shift-i)),q=(x+rev(y))/11;
 if(e(x)===e(y)){let a={w:b.join(''),x,y,q};allEq.push(a);if(q===8||q===10)allowed.push(a)}
}
assert.equal(hi-lo+1,9);assert.equal(allEq.length,84);assert.equal(allowed.length,8);
assert(!allowed.some(a=>allowed.some(b=>a.w.slice(1)===b.w.slice(0,-1))));
console.log(JSON.stringify({stages:rs,windows:512,equalE:84,allowed,adjacentPair:false,scope:'One exact second GFFFG bulk macro and no two neighboring original-palette target blocks. No true head/center or general Lychrel conclusion.'}));
