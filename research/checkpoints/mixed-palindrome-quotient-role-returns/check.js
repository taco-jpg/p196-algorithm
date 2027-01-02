'use strict';
const assert=require('node:assert/strict');
const gg=[0,0,1,0,1,0,1], masks=[1,2,0,0,0,0,0];
const enc=(l,h,d)=>20*l+10*h+d, dec=x=>[x/20|0,(x/10|0)%2,x%10];
function init(){return {po:gg.map(g=>enc(0,g,g)),p:[0,0,0,0],flag:0,k:0}}
function key(s){return [s.k,s.flag,...s.po,...s.p].join(",")}
function forward(s,cb){let k=s.k,p0s=k===0?[4]:k===1?[0]:k===2?[0,2]:[0,1,2,3,4,5,6,7,8,9];for(let p0 of p0s){let q=s.p[0]+p0,o=[],ps=[p0];function rec(t,q,flag){if(t===3||t===5||t===7){let j=t===3?1:t===5?2:3,p=q-s.p[j];if(p<0||p>9)return;
if(k===0&&p!==[4,7,6,4][j])return;if(k===1&&![[0],[7,9],[4,8],[0]][j].includes(p))return;
if(k===2&&t===7&&p!==0&&p!==2)return;ps[j]=p}
if(t===7){cb({po:o.slice(),p:ps.slice(),flag,k:Math.min(3,k+1)},p0);return}
if(q>9)flag|=masks[t];let[l,h,d]=dec(s.po[t]),L=(q+l)>=10?1:0,lo=(q+l)%10;
for(let H=0;H<2;H++){let x=q+H;if((x>=10?1:0)!==h)continue;let hi=x%10;o[t]=enc(L,H,gg[t]?hi:0);rec(t+1,lo+(gg[t]?d:hi),flag)}
}rec(0,q,s.flag)}}
// True center: normalize the middle raw palindrome with incoming l and required outgoing h.
// On G append the saved preceding high digit to the normalized middle before reflection.
function term(s,odd){let local=odd?[2*s.p[0]]:[];let f=s.flag;for(let t=0;t<=7;t++){if(t===3||t===5||t===7){let j=t===3?1:t===5?2:3,p=s.p[j];for(let i=0;i<local.length>>1;i++){p=local[i]-p;if(p<0||p>9)return false}if(local.length%2&&local[local.length>>1]!==2*p)return false}
if(t===7)return f===3;
if(local.some(x=>x>9))f|=masks[t];let [l,h,d]=dec(s.po[t]),z=[];for(let q of local){let a=q+l;z.push(a%10);l=a>=10?1:0}if(l!==h)return false;if(gg[t])z.push(d);local=z.map((v,i)=>v+z.at(-1-i))}return false}
const start=init(),seen=new Map([[key(start),{s:start,parent:null,p:null}]]),Q=[key(start)];let E=0,found=null,cap=100000;
for(let i=0;i<Q.length;i++){let xid=Q[i],x=seen.get(xid);if(x.s.k===3&&(term(x.s,0)||term(x.s,1))){found={xid,even:term(x.s,0),odd:term(x.s,1)};break}
forward(x.s,(y,p)=>{E++;let z=key(y);if(!seen.has(z)&&seen.size<cap){seen.set(z,{s:y,parent:xid,p});Q.push(z)}});if(seen.size>=cap)break}
assert(found);assert.equal(seen.size,3167);assert.equal(E,3166);assert.equal(found.odd,true);assert.equal(found.even,false);
let path=[],z=found.xid;while(seen.get(z).parent!==null){let n=seen.get(z);path.push(n.p);z=n.parent}path.reverse();assert.deepEqual(path,[4,0,2,5]);
// Actual independent integer verification, not just symbolic graph.
const rs=s=>s.split('').reverse().join(''),rev=n=>BigInt(rs(n.toString()));
const raw=n=>{let s=n.toString();return [...s].map((a,i)=>+a+ +s.at(-1-i))};
function palN(h,odd){return BigInt(h+rs(odd?h:h.slice(0,-1))+'0')}
let n=palN(path.join(''),true),calendar="",rows=[],roles=[];
const expected={0:['4025',true],3:['77012',false],5:['68626',true],7:['400884',false],10:['771674',true],12:['6886739',false],14:['4051826',true]};
for(let t=0;t<=14;t++){assert.notEqual(n,rev(n));rows.push(n.toString());
 if(expected[t]){let [h,odd]=expected[t],m=palN(h,odd);assert.deepEqual(raw(n),raw(m));assert.equal(n+rev(n),m+rev(m));roles.push([t,h,odd])}
 if(t<14){let y=n+rev(n);calendar+=y.toString().length-n.toString().length;n=y}}
assert.equal(calendar,"00101010010101");assert.equal(rows[7],"140087588003");assert.equal(rows[14],"140508266291503");
console.log(JSON.stringify({states:seen.size,edges:E,found,path,calendar,rows,roles,scope:"two actual finite returns; third digit5 blocks repeating same recurrent head class"}))
