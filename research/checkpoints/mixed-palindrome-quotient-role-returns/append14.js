'use strict';
const assert=require('node:assert/strict');
const gg=[0,0,1,0,1,0,1,0,0,1,0,1,0,1], masks=[1,2,0,0,0,0,0,4,8,0,0,0,0,0], heads=[4,7,6,4,7,6,4], secs=[[0],[7,9],[4,8],[0],[7,9],[4,8],[0]], cps=[0,3,5,7,10,12,14], cj=new Map(cps.map((x,i)=>[x,i]));
const enc=(l,h,d)=>20*l+10*h+d, dec=x=>[x/20|0,(x/10|0)%2,x%10];
const cap=120000, workCap=25000000;
let work=0,cutoff=false,edges=0,terminals=0,loopWork=0;
function init(){return {po:gg.map(g=>enc(0,g,g)),p:[0,0,0,0,0,0,0],flag:0,k:0}}
function key(s){return [s.k,s.flag,...s.po,...s.p].join(",")}
function forward(s,cb,forced=null){let k=s.k,p0s=forced!==null?[forced]:k===0?[4]:k===1?[0]:k===2?[0,2]:[0,1,2,3,4,5,6,7,8,9];for(let p0 of p0s){if(cutoff)return;let q=s.p[0]+p0,o=[],ps=[p0];function rec(t,q,flag){
 if(cutoff)return;if(++work>workCap){cutoff=true;return}
 if(cj.has(t)&&t){let j=cj.get(t),p=q-s.p[j];if(p<0||p>9)return;
 if(k===0&&p!==heads[j])return;if(k===1&&!secs[j].includes(p))return;if(k===2&&j===3&&p!==0&&p!==2)return;if(t===14&&p!==p0)return;ps[j]=p}
 if(t===14){cb({po:o.slice(),p:ps.slice(),flag,k:Math.min(3,k+1)},p0);return}
 if(q>9)flag|=masks[t];let[l,h,d]=dec(s.po[t]),L=(q+l)>=10?1:0,lo=(q+l)%10;
 for(let H=0;H<2;H++){let x=q+H;if((x>=10?1:0)!==h)continue;let hi=x%10;o[t]=enc(L,H,gg[t]?hi:0);rec(t+1,lo+(gg[t]?d:hi),flag)}
 }rec(0,q,s.flag)}}
function terminal(s,odd){let local=odd?[2*s.p[0]]:[];let f=s.flag;for(let t=0;t<=14;t++){
 if(cj.has(t)&&t){let j=cj.get(t),p=s.p[j],xs=[];for(let i=0;i<local.length>>1;i++){p=local[i]-p;if(p<0||p>9)return null;xs.push(p)}if(local.length%2&&local[local.length>>1]!==2*p)return null;
 if(t===14)return f===15&&xs.length===3?xs:null}
 if(local.some(x=>x>9))f|=masks[t];let [l,h,d]=dec(s.po[t]),z=[];for(let q of local){let a=q+l;z.push(a%10);l=a>=10?1:0}if(l!==h)return null;if(gg[t])z.push(d);local=z.map((v,i)=>v+z.at(-1-i))
 }return null}
function loop(s,x){let target=key(s),states=[s];for(let p of x){let nex=new Map;for(let u of states){loopWork++;forward(u,v=>{let z=key(v);if(!nex.has(z))nex.set(z,v)},p);if(cutoff)return false}states=[...nex.values()];if(!states.length)return false}return states.some(v=>key(v)===target)}
const start=init(),seen=new Map([[key(start),{s:start,parent:null,p:null}]]),Q=[key(start)];let found=null,processed=0;
for(let i=0;i<Q.length&&!cutoff;i++){processed=i+1;let xid=Q[i],x=seen.get(xid);
 if(x.s.k===3)for(let odd of [false,true]){let X=terminal(x.s,odd);if(X){terminals++;if(loop(x.s,X)){found={xid,odd,X};break}}}if(found)break;
 forward(x.s,(y,p)=>{edges++;let z=key(y);if(!seen.has(z)){if(seen.size>=cap){cutoff=true;return}seen.set(z,{s:y,parent:xid,p});Q.push(z)}});
}
let out={states:seen.size,processed,edges,work,terminals,loopWork,found,cutoff,scope:"fixed 14-clock palindrome half append of one 3-digit block"};
if(found){let h=[],z=found.xid;while(seen.get(z).parent!==null){let n=seen.get(z);h.push(n.p);z=n.parent}h.reverse();out.h=h;
 const rs=s=>s.split('').reverse().join(''),rev=n=>BigInt(rs(n.toString())),raw=n=>[...n.toString()].map((a,i)=>+a+ +n.toString().at(-1-i));
 function N(h,o){return BigInt(h+rs(o?h:h.slice(0,-1))+'0')}
 for(let k of [0,1,2,5,10]){let a=h.join('')+found.X.join('').repeat(k),b=a+found.X.join(''),n=N(a,found.odd);for(let t=0;t<14;t++){assert.notEqual(n,rev(n));let y=n+rev(n);assert.equal(y.toString().length-n.toString().length,gg[t]);n=y}assert.notEqual(n,rev(n));assert.deepEqual(raw(n),raw(N(b,found.odd)));assert.equal(n+rev(n),N(b,found.odd)+rev(N(b,found.odd)))}
 out.literalPass=true;
}
console.log(JSON.stringify(out));
