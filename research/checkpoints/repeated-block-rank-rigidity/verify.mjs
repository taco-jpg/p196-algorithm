import fs from "node:fs";
import crypto from "node:crypto";
const source = fs.readFileSync(process.argv[2], "utf8");
const bytes = Buffer.from(source);
const blob = crypto.createHash("sha1").update(`blob ${bytes.length}\0`).update(bytes).digest("hex");
if (blob !== "9cca2efbb94612e9b05d5249522a943a6d75a254") throw Error("wrong frozen source: "+blob);
function run(source) {
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const p=[...source.matchAll(/⟨"([^"]+)",(some (\d+)|none),"([^"]*)",([01])⟩/g)].map(m=>({q:m[1],c:m[3]==null?null:+m[3],ports:m[4],g:+m[5]}));
  assert(p.length===14,"phase count");
  const cuts=[53,110,170,225,285,340,400,455],er=s=>s.replace(/[09B]/g,"");
  const stats=p.map(({q,c,g,ports},t)=>{
    assert([...q].every(x=>x.charCodeAt(0)>=48&&x.charCodeAt(0)<=66),"raw range");
    assert(c===null||c>=0&&c<=18&&c%2===0,"center");
    assert(cuts.every(i=>[0,9,18].includes(q.charCodeAt(i)-48)),"nonneutral stock");
    assert(cuts.every((i,j)=>er(q.slice(j===0?0:cuts[j-1],i)).length>0),"unseparated cuts");
    if(t<13)assert(ports[110]===ports[340],"full join encoding");
    const a=[...q.slice(0,53)].map(x=>x.charCodeAt(0)-48);
    const headers=[0,1].map(cin=>{let d=[],carry=cin;for(let i=a.length-1;i>=0;i--){let v=a[i]+carry;d.push(v%10);carry=Math.floor(v/10)}if(carry)d.push(carry);return d.reverse().slice(0,2).join("")});
    assert(headers[0]===headers[1],"header depends on incoming carry");
    assert((g===1)===(headers[0]==="10"),"growth header");
    return {t,head:headers[0],pre:er(q.slice(0,110)),base:er(q.slice(0,110)+q.slice(340)).length,block:er(q.slice(110,340)).length,columns:q.length,center:c};
  });
  let mismatch=0;
  for(let i=0;i<14;i++)for(let j=i+1;j<14;j++){let x=stats[i].pre,y=stats[j].pre;let k=0;while(k<Math.min(x.length,y.length)&&x[k]===y[k])k++;assert(k<Math.min(x.length,y.length),"phase prefixes comparable");mismatch=Math.max(mismatch,k)}
  assert(stats.every(x=>x.block>0),"rank slope");
  const esc=s=>s.replace(/[.*+?^${}()|[\]\\]/g,"\\$&"),seg=(q,i,j)=>esc(q[i])+"*"+esc(q.slice(i,j));
  const pats=p.map(({q,c},t)=>({t,c,head:q.slice(0,4),pre:stats[t].pre,b:stats[t].block,base:stats[t].base,re:new RegExp("^"+esc(q.slice(0,53))+seg(q,53,110)+"(?:"+seg(q,110,170)+seg(q,170,225)+seg(q,225,285)+seg(q,285,340)+")*"+seg(q,340,400)+seg(q,400,455)+seg(q,455,q.length)+"$")}));
  function row(t,a,xs,b,c,d){const q=p[t].q,pc=(i,j,k)=>q[i].repeat(k)+q.slice(i,j);return q.slice(0,53)+pc(53,110,a)+xs.map(x=>pc(110,170,x[0])+pc(170,225,x[1])+pc(225,285,x[2])+pc(285,340,x[3])).join("")+pc(340,400,b)+pc(400,455,c)+pc(455,q.length,d)}
  function realize(q,c){let l=[],r=[];for(let i=0;i<q.length;i++){let x=q.charCodeAt(i)-48,y=Math.max(i===0?1:0,x-9);l.push(y);r.push(x-y)}return BigInt(l.join("")+(c===null?"":c/2)+r.reverse().join(""))}
  function fold(n){let s=n.toString(),q="";for(let i=0;i<(s.length>>1);i++)q+=String.fromCharCode(s.charCodeAt(i)+s.charCodeAt(s.length-1-i)-48);return [q,s.length%2?2*(s.charCodeAt(s.length>>1)-48):null]}
  function f(n){return n+BigInt([...n.toString()].reverse().join(""))}
  let checked=0;
  for(let r=0;r<=6;r++)for(let j=0;j<4;j++){
    const a=j,b=j+1,c=j+2,d=j+3,xs=Array.from({length:r},(_,i)=>[i+j,i+1,j+2,i%3]);
    let n=realize(row(0,a,xs,b,c,d),p[0].c),w=n.toString().length;
    for(let t=0;t<=13;t++){let [q,cc]=fold(n);assert(q===row(t,a,xs,b,c,d)&&cc===p[t].c,"original orbit mismatch");assert(q.split("").some(x=>(x.charCodeAt(0)-48)%2===1),"safety");if(t<13){n=f(n);checked++}}
    assert(n.toString().length===w+4,"width delta");
  }
  let hits=[],pal=[],steps=0;
  for(let r=0;r<=3;r++)for(const x of [[0,0,0,0],[0,1,0,1],[1,0,1,0],[6,0,6,0],[0,6,0,6],[6,6,6,6],[20,0,20,0],[0,20,0,20]]){
    let n=realize(row(13,x[3],Array.from({length:r},()=>x),x[0],x[1],x[2]),p[13].c),w=n.toString().length;
    for(let k=1;k<=400;k++){n=f(n);steps++;let ns=n.toString();if(ns===[...ns].reverse().join("")){pal.push({r,x,k});break}let [q,c]=fold(n);for(const a of pats){if(c!==a.c||!q.startsWith(a.head))continue;let e=er(q);if(!e.startsWith(a.pre)||(e.length-a.base)%a.b!==0)continue;if(a.re.test(q))hits.push({r,x,k,t:a.t,rank:(e.length-a.base)/a.b,delta:ns.length-w});}}
  }
  return {phaseCertificate:stats.map(({pre,...rest})=>rest),maxCommonPrefix:mismatch,physicalMacroChecks:checked,contactProbe:{steps,pal,hits,rankChanges:hits.filter(h=>h.r!==h.rank)}};
}
console.log(JSON.stringify(run(source), null, 2));
