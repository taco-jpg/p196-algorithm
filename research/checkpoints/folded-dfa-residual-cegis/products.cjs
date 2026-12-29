// Synchronous products with the archived transition table k45p72/000.
"use strict";
const {restore,conflict,lateConflict,forwards,pair,step,end,bad,Learner}=require("./search.cjs");
const {replay,ensure,loopCheck,real,plus,pal,folded}=require("./verify.cjs");
function pairProduct(M,E) {
  const a=E.length, rows=M.rows.flatMap(row=>E.map(other=>row.map((q,x)=>a*q+other[x])));
  return {rows,cell:Learner.prototype.cell};
}
function trial(lines,E,n,cap,after=0,prime=false) {
  const M=restore(lines.trim().split("\n").slice(0,n-2).join("\n")).M;
  const P=pairProduct(M,E);
  const positive=forwards(Math.max(190,after+126)),pairs=positive[after].length-1;
  const c=after?lateConflict(P,positive,after,pairs,cap,prime):conflict(P,positive,new Map(),cap);
  return {n,states:P.rows.length,after,pairs,...c};
}
function sameWidth(P,first=64,last=190,tail=3,reverse=false) {
  const positive=forwards(last), low=new Map();
  let examined=0;
  function prepare(l) {
    if (low.has(l)) return low.get(l);
    const bank=new Map();
    for (let i=1;i<=9;i++) {
      const head=pair(i).repeat(l-tail);
      let q=0;
      for (let j=0;j<l-tail;j++) q=P.rows[q][i];
      function record(s,t) {
        if (t.length===tail) {
          if (!bank.has(s)) bank.set(s,head+t);
          return;
        }
        for (let x=0;x<=9;x++) record(P.rows[s][x],t+pair(x));
      }
      record(q,"");
    }
    low.set(l,bank);
    return bank;
  }
  for (let t=first;t<=last;t++) {
    const a=positive[t], l=a.length-1, target=(P.cell(a)-end(a))/11;
    const incoming=new Map();
    if (reverse) for(let q=0;q<P.rows.length;q++)for(let x=0;x<19;x++)if(P.rows[q][x]===target){
      if(!incoming.has(q))incoming.set(q,[]);
      incoming.get(q).push(x);
    }
    for (let i=1;i<=18;i++) {
      const head=pair(i).repeat(l-tail);
      let q=0;
      for (let j=0;j<l-tail;j++) q=P.rows[q][i];
      function test(s,x) {
        if (x.length===tail) {
          examined++;
          if (s!==target) return;
          const w=head+x+a.at(-1);
          if (bad(w)) return {t,v:[w],examined};
          const z=step(w);
          if (end(z)>5) return;
          const found=prepare(z.length-1).get((P.cell(z)-end(z))/11);
          if (found) return {t,v:[w,found+z.at(-1)],examined};
          return;
        }
        if(reverse && x.length===tail-1){
          for(const j of incoming.get(s)||[]){
            const r=test(target,x+pair(j));if (r)return r;
          }
          return;
        }
        for (let j=0;j<19;j++) {
          const b=test(P.rows[s][j],x+pair(j));
          if (b) return b;
        }
      }
      const r=test(q,"");
      if (r) return r;
    }
  }
  return {examined};
}
function auditProduct(lines, E, path, exact) {
  let result;
  const limit=lines.trim().split("\n").length+1;
  replay(lines,"",0,0,190,(D,run)=>{
    if (D.length!==limit*19) return;
    const stepIndex=(q,x)=>E.length*D[Math.floor(q/E.length)*19+x]+E[q%E.length][x];
    const seen=new Set(), words=[], states=[];
    function position(w) {
      let q=0;
      for(const x of w.slice(0,-1)) {
        const a=x.charCodeAt(0)-97, b=stepIndex(q,a);
        seen.add([q,a,b].join(",")); q=b;
      }
      return q;
    }
    let n=196n;
    for(let t=0;t<path.t;t++) n=plus(n);
    for(let i=0;i<path.v.length;i++) {
      const w=path.v[i], a=folded(n);
      ensure(a.at(-1)===w.at(-1) && (!exact || a.length===w.length),"Product width mismatch");
      const s=position(a);
      ensure(position(w)===s,"Product equal-state requirement failed");
      states.push(s); words.push(a,w);
      if(path.parts) loopCheck(position,w,path.parts[i].join("."),i+1===path.v.length,path.pairs);
      n=plus(real(w));
    }
    ensure(pal(n),"Product misses final palindrome");
    result={states,words,final:String(n),rows:[...seen].map(s=>s.split(",").map(Number))};
  });
  return result;
}
function products(read,report,regenerate) {
  const E=JSON.parse(read("../folded-dfa-196-fusion/shortest-terminal-paths/models/k45p72/000.json")).transition;
  const tasks=JSON.parse(read("products.json"));
  const sources={full:read("traces.txt"),late:read("late.txt")};
  const source=read("drafts/01/ProductCut.lean.txt");
  const output=[];
  for (const item of tasks) {
    const {table,search,cap,last,tail,...path}=item;
    const lines=sources[table];
    const exact=search==="exact"||search==="reverse";
    if (regenerate) {
      let r;
      if (exact) {
        const M=restore(lines.trim().split("\n").slice(0,-1).join("\n")).M;
        r=sameWidth(pairProduct(M,E),64,last,tail,search==="reverse");
      } else r=trial(lines,E,path.n,cap,path.after,search==="rays");
      ensure(JSON.stringify(r)===JSON.stringify(path),"Product search changed "+table+" "+search);
    }
    if (!path.v) {
      output.push({table,search,cap,outcome:"incomplete"});
      continue;
    }
    const p=auditProduct(lines,E,path,exact);
    output.push({table,search,t:path.t,states:p.states,final:p.final});
    if (exact && table==="full") {
      const sparse=source.split("def rows :")[1].split("def edge")[0];
      const rows=[...sparse.matchAll(/\((\d+),(\d+),(\d+)\)/g)].map(m=>m.slice(1).map(Number));
      ensure(JSON.stringify(p.rows)===JSON.stringify(rows),"Sparse entries changed");
      const names=["at64","swapIn","postWord","lowWord"];
      for (let k=0;k<4;k++) {
        const w=p.words[k];
        const list=[...w.slice(0,-1)].map(x=>x.charCodeAt(0)-97);
        const c=w.at(-1)==="A"?"none":"some "+(2*(w.charCodeAt(w.length-1)-66));
        ensure(source.includes("def "+names[k]+" : Word := ⟨["+list.join(",")+"], "+c+"⟩"),
          "Word identity changed");
      }
      ensure(p.states[0]===10499 && p.states[1]===10799 && rows.length===37,"Wrong product keys");
    }
  }
  report(output);
}
module.exports={products,pairProduct,auditProduct};
if(require.main===module) {
  const fs=require("node:fs"), path=require("node:path");
  products(f=>fs.readFileSync(path.join(__dirname,f),"utf8"),console.log,process.argv[2]==="--regenerate");
}
