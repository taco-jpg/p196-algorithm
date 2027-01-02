'use strict';
const assert=require('node:assert/strict');
const digits=[0,1,8,9],sets=[[0,1],[-1],[1],[0,-1]];
const compat=(lp,hp,l,h)=>sets[2*hp+h].some(x=>sets[2*l+lp].includes(-x));
const key=S=>S.join(',');
const rev=n=>BigInt([...String(n)].reverse().join(''));
const pal=n=>String(n)===[...String(n)].reverse().join('');
const f=n=>n+rev(n);
function align(lp,hp,np,l,h){
 if(lp===-1){if(l!==1||h!==1)return null}
 else if(!compat(lp,hp,l,h))return null;
 return [l,h,np||+(l!==h)];
}
function finishMask(lp,hp,np,buf){
 let a=buf.split('').map(Number),i=0,j=a.length-1;
 while(i<j){let z=align(lp,hp,np,a[i++],a[j--]);if(!z)return null;[lp,hp,np]=z}
 if(i===j){let z=align(lp,hp,np,a[i],a[i]);if(!z)return null;[lp,hp,np]=z}
 else if(lp!==hp)return null;
 return np;
}
function verifyMask(E){
 const bs=[...E].map(Number),d=bs.length;
 assert(bs[0]===1&&bs[d-1]===1);
 let allowed=Array.from({length:d+1},(_,i)=>sets[2*(bs[i-1]??0)+(bs[i]??0)]);
 let a=Array(d+1).fill(0);
 for(let i=0;i<=Math.floor(d/2);i++){
  const j=d-i;
  if(i===j){assert(allowed[i].includes(0));a[i]=0;continue}
  let possible=allowed[i].filter(x=>allowed[j].includes(-x));assert(possible.length);
  a[i]=possible[0];a[j]=-a[i];
 }
 assert.equal(a[0],-1);assert.equal(a[d],1);
 let b=0;for(let i=0;i<=d;i++){b=+(a[i]-b<0);assert.equal(b,bs[i]??0)}
 return a;
}
function search(sig){
 const seen=new Map(),Q=[],terms=[];let arc=0;
 // State: low/high reverse-add carry; forward/backward multiplication-by-nine
 // carry; required next high/low Y emissions; N nonpal flag; first pair flag;
 // forward/backward multiplication-by-99 carry; high E padding phase;
 // unmatched low E digit queue; last aligned true E low/high bits; E nonpal.
 for(let q of [0,8]){
  let S=[0,1,0,q,1,q,0,1,0,0,0,"",-1,-1,0],k=key(S);
  seen.set(k,{s:S,parent:null,pair:null});Q.push(k);
 }
 for(let z=0;z<Q.length;z++){
  let id=Q[z],T=seen.get(id),[l,h,p,q,al,be,np,first,u,v,phase,buf,lp,hp,mp]=T.s;
  if(!first&&phase>=sig){
   if(l===h&&p===q&&al===be&&u===v){
    let b=finishMask(lp,hp,mp,buf);
    if(b!==null)terms.push({id,center:null,ec:null,np,mp:b});
   }
   for(let c of digits){
    let w=9*c+p;
    if(w%10===al&&Math.floor(w/10)===q&&Math.floor((2*c+l)/10)===h&&(2*c+l)%10===be)
     for(let ec=0;ec<=1;ec++)if(99*ec+u===c+10*v){
      let b=finishMask(lp,hp,mp,buf+ec);
      if(b!==null)terms.push({id,center:c,ec,np,mp:b});
     }
   }
  }
  for(let L of (first?[9]:digits)){
   let a=L*9+p;if(a%10!==al)continue;let P=Math.floor(a/10);
   let x=-1,U=-1;
   for(let z=0;z<=1;z++){let w=99*z+u;if(w%10===L){x=z;U=Math.floor(w/10);break}}
   if(x<0)continue;
   for(let H of (first?[1,9]:digits)){
    let b=H+L+l;if(b%10!==be)continue;let ell=Math.floor(b/10);
    let ys=phase<sig?[0]:phase===sig?[1]:[0,1];
    for(let y of ys){
     let V=H+10*v-99*y;if(V<0||V>98)continue;
     let PH=Math.min(phase+1,sig+1),BUF=buf+x,LP=lp,HP=hp,MP=mp;
     if(phase>=sig){
      let z=align(lp,hp,mp,Number(BUF[0]),y);if(!z)continue;
      [LP,HP,MP]=z;BUF=BUF.slice(1);
     }
     for(let hh=0;hh<=1;hh++){
      let c=H+L+hh;if(Math.floor(c/10)!==h)continue;let AL=c%10;
      for(let qq=0;qq<=8;qq++){
       let d=9*H+qq;if(Math.floor(d/10)!==q)continue;let BE=d%10;
       let S=[ell,hh,P,qq,AL,BE,np||+(H!==L),0,U,V,PH,BUF,LP,HP,MP],k=key(S);
       arc++;
       if(!seen.has(k)){seen.set(k,{s:S,parent:id,pair:[H,L,y,x]});Q.push(k)}
      }
     }
    }
   }
  }
 }
 function word(t){
  let a=[],b=[],e=[],g=[],id=t.id;
  while(seen.get(id).parent!==null){
   let R=seen.get(id);a.unshift(R.pair[0]);b.push(R.pair[1]);e.unshift(R.pair[2]);g.push(R.pair[3]);id=R.parent;
  }
  return [a.join('')+(t.center??'')+b.join(''),e.join('')+(t.ec??'')+g.join('')];
 }
 const examples=[];
 for(let t of terms){
  const [ns,ep]=word(t),E=ep.replace(/^0+/,''),n=BigInt(ns),e=BigInt(E);
  assert.equal(ep, '0'.repeat(sig)+E);assert(/^[01]+$/.test(E));
  assert.equal(ns.length,E.length+sig);assert.equal(n,99n*e);
  assert.equal(rev(f(n)),9n*n);assert.equal(f(f(n)),f(10n*n));
  assert.equal(+(ns!==[...ns].reverse().join('')),t.np);
  assert.equal(+(E!==[...E].reverse().join('')),t.mp);
  verifyMask(E);
  assert(!pal(f(n)));assert(!pal(10n*n));
  examples.push({N:ns,E,nonpalN:!!t.np,nonpalE:!!t.mp});
 }
 return {sig,states:Q.length,arc,terms:terms.length,nonpalE:terms.filter(t=>t.mp).length,protectedNonpalE:terms.filter(t=>t.mp&&t.np).length,examples};
}
const result=[search(1),search(2)];
assert.deepEqual(result.map(({sig,states,arc,terms,nonpalE,protectedNonpalE})=>[sig,states,arc,terms,nonpalE,protectedNonpalE]),[[1,112,200,6,0,0],[2,310,524,10,0,0]]);
console.log('PASS '+JSON.stringify(result));
