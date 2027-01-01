// Reproduce the finite-block phase-switch potential overlay.
// Run at repository root: node research/checkpoints/robust-chiral-body-and-center/phase_slip_overlay.js
// Arithmetic audit, not a Lean certificate.
const fs=require("fs");
const assert=require("assert");
const P=[];
for(const [D,n,M,den] of [[11,3,50,11],[12,13,193,96]]){
 const s=fs.readFileSync(`lean/P196/MovingWall/P${D}WireNoGo.lean`,"utf8");
 const G=JSON.parse(s.match(/def wireG : List Nat := (\[[^\]]+\])/)[1]),E=JSON.parse(s.match(/def wireE : List Nat := (\[[^\]]+\])/)[1]);
 const all=[...s.matchAll(/def trie(\d+) : WTrie :=\s*([\s\S]*?)(?=\ndef |\ntheorem )/g)];
 const R=Math.max(...all.flatMap(a=>[...a[2].matchAll(/\.dead (\d+)/g)].map(x=>+x[1])));
 assert.equal(R,D===11?24:17);
 const scale=1056/den;let H=0;
 for(const a of all){
  let toks=a[2].match(/\.node|\.dead|\.live|true|false|\d+|\[|\]|,/g),i=0,leaves=[];
  const read=(pre)=>{
   const kind=toks[i++];
   if(kind===".dead"||kind===".live"){
    let v=+toks[i++];let p=(kind===".live"?v:M+n*(R+1-v))*scale+H;
    let leaf={pre,p,kind,v};leaves.push(leaf);return {p,leaf};
   }
   assert.equal(kind,".node");i+=3;assert.equal(toks[i++],"[");
   let kids=[];for(let k=0;k<19;k++){kids.push(read([...pre,k]));if(k<18)assert.equal(toks[i++],",")}
   assert.equal(toks[i++],"]");return {kids,p:Math.min(...kids.map(k=>k.p))};
  };
  const tree=read([]);let phase=+a[1];assert.equal(i,toks.length);
  P.push({D,phase,g:G[phase],e:E[phase],tree,leaves,H,R});
  H+=528*G[phase]-528*G.reduce((a,b)=>a+b,0)/D;
 }
 assert.equal(H,0);
}
function valid(e,x){return e===0?x>=10&&x<=18:x>=0&&x<=8}
function lookup(t,p){for(const x of p){if(!t.kids)break;t=t.kids[x]}return t.p}
function outs(e,g,en,w){
 if(w.length&&!valid(e,w[0]))return [];
 let out=[];
 for(let h=0;h<2;h++){
  let a=[],b=[],l=e,hc=h;
  for(let i=0;i<w.length;i++){a.push((w[i]+l)%10);l=Math.floor((w[i]+l)/10)}
  for(let i=w.length-1;i>=0;i--){b[i]=(w[i]+hc)%10;hc=Math.floor((w[i]+hc)/10)}
  if(hc!==1-e)continue;
  let y=a.map((x,i)=>x+(g?(i?b[i-1]:9*e):b[i]));
  let dx=0;while(y[dx]===9)dx++;
  let p=y.slice(dx);if(p.length&&!valid(en,p[0]))continue;
  out.push({dx,p});
 }
 return out;
}
const W=P.map(a=>P.map(b=>{
 let min=Infinity;
 for(const v of a.leaves)for(const o of outs(a.e,a.g,b.e,v.pre)){
  min=Math.min(min,1056*o.dx-528*a.g+lookup(b.tree,o.p)-v.p);
 }
 return min;
}));
const regular=(a,b)=>a.D===b.D&&b.phase===(a.phase+1)%a.D;
let m11=Infinity,m12=Infinity,mAll=Infinity;
for(let i=0;i<P.length;i++)for(let j=0;j<P.length;j++){
 let a=P[i],b=P[j],v=W[i][j];
 if(regular(a,b))assert.equal(v,a.D===11?96:11);
 else{
  mAll=Math.min(mAll,v);
  if(a.D===11&&b.D===11)m11=Math.min(m11,v);
  if(a.D===12&&b.D===12)m12=Math.min(m12,v);
 }
}
assert.deepStrictEqual([m11,m12,mAll],[-12480,-4697,-12480]);
let lo=Math.min(...P.map(a=>a.tree.p));
let hi=Math.max(...P.map(a=>Math.max(...a.leaves.map(v=>v.p))));
assert.deepStrictEqual([lo,hi],[-432,12240]);
console.log(JSON.stringify({names:P.map(a=>a.D+":"+a.phase),matrix:W,minP11:m11,minP12:m12,minMixed:mAll,potentialRange:[lo,hi]},null,2));
