// Exact length, mass mod 9 and alternating charge mod 11 on the two
// synchronous products. The arithmetic replay does not use the search graph.
"use strict";
const {restore,forwards,pair,step,end}=require("./search.cjs");
const {ensure}=require("./verify.cjs");
const {pairProduct,auditProduct}=require("./products.cjs");
// A finite exact-length alias screen on a synchronous product.
// The appended registers track pair-sum modulo 9 and alternating pair-sum
// modulo 11. Input parity determines the next sign.
function pack(q,u,v) {
  return q*99 + 11*((u%9+9)%9) + ((v%11+11)%11);
}
function mass(P,str) {
  let q=0,u=0,v=0;
  for(let i=0;i<str.length;i++) {
    const x=str.charCodeAt(i)-97; q=P.rows[q][x]; u+=x; v+=(i%2?-x:x);
  }
  return [q,u,v];
}
function pairs9(tailMax) {
  const at=Array.from({length:99},()=>[]);
  for(let a=0;a<tailMax;a++) for(let b=0;b<tailMax;b++)
    at[pack(0,a+b,a-b)].push([a,b]);
  return at;
}
function residues(P,time,d=5,lowD=5,mid=0) {
  const positive=forwards(time)[time], c=positive.at(-1), l=positive.length-1;
  const [q,u,v]=mass(P,positive.slice(0,-1)),pa=pairs9(19), hits=new Map();
  let tested=0,same=0,low=0;
  for(const i of [11,1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18]) {
    const h=pair(i).repeat(l-d);
    function source(a,b,r,x) {
      if (x.length===d-2) {
        const sign=l%2?-1:1;
        for(const [j,k] of pa[pack(0,u-b,sign*(v-r))]) {
          tested++;
          if(P.rows[P.rows[a][j]][k]!==q) continue;
          same++;
          const w=h+x+pair(j)+pair(k)+c, z=step(w);
          if(end(z)>5) continue;
          const key=(z.length-1)*P.rows.length*99+pack(...mass(P,z.slice(0,-1)));
          if (!hits.has(key)) hits.set(key,[w,z]);
        }
        return;
      }
      const sign=(l-d+x.length)%2?-1:1;
      for(let j=0;j<19;j++)source(P.rows[a][j],b+j,r+sign*j,x+pair(j));
    }
    source(...mass(P,h),"");
  }
  if (mid>0) {
    const endKeys=new Map();
    const m=l+1, stride=P.rows.length*99;
    let matched=0;
    for (let i=1;i<=18;i++) {
      const h=pair(i).repeat(m-mid);
      function bridge(a,b,r,x) {
        if(x.length===mid) {
          const entry=hits.get(m*stride+pack(a,b,r));
          if(!entry) return;
          matched++;
          const y=h+x+entry[1].at(-1), z=step(y);
          if(end(z)>5) return;
          const key=(z.length-1)*stride+pack(...mass(P,z.slice(0,-1)));
          if(!endKeys.has(key))endKeys.set(key,[entry[0],y,z]);
          return;
        }
        const sign=(m-mid+x.length)%2?-1:1;
        for(let j=0;j<19;j++)bridge(P.rows[a][j],b+j,r+sign*j,x+pair(j));
      }
      bridge(...mass(P,h),"");
    }
    for (const k of [m,m+1]) for(let i=1;i<=9;i++) {
      const h=pair(i).repeat(k-lowD);
      function final(a,b,r,x) {
        if(x.length===lowD) {
          low++;
          const found=endKeys.get(k*stride+pack(a,b,r));
          if (found) return {t:time,v:[found[0],found[1],h+x+found[2].at(-1)],tested,same,possible:hits.size,matched,finals:endKeys.size,low};
          return;
        }
        const sign=(k-lowD+x.length)%2?-1:1;
        for(let j=0;j<10;j++){
          const result=final(P.rows[a][j],b+j,r+sign*j,x+pair(j));
          if(result)return result;
        }
      }
      const result=final(...mass(P,h),"");
      if(result)return result;
    }
    return {time,tested,same,possible:hits.size,matched,finals:endKeys.size,low};
  }
  for (const m of [l,l+1]) for(let i=1;i<=9;i++) {
    const h=pair(i).repeat(m-lowD);
    function final(a,b,r,x) {
      if(x.length===lowD) {
        low++;
        const found=hits.get(m*P.rows.length*99+pack(a,b,r));
        if (found) return {t:time,v:[found[0],h+x+found[1].at(-1)],tested,same,possible:hits.size,low};
        return;
      }
      const sign=(m-lowD+x.length)%2?-1:1;
      for(let j=0;j<10;j++){
        const result=final(P.rows[a][j],b+j,r+sign*j,x+pair(j));
        if(result)return result;
      }
    }
    const result=final(...mass(P,h),"");
    if(result)return result;
  }
  return {time,tested,same,possible:hits.size,low};
}

function charged(read,report,regenerate) {
  const E=JSON.parse(read("../folded-dfa-196-fusion/shortest-terminal-paths/models/k45p72/000.json")).transition;
  const sources={full:read("traces.txt"),late:read("late.txt")}, tables={};
  const records=JSON.parse(read("charged.json"));
  for (const {table,degree,mid=0,...path} of records) {
    const lines=sources[table];
    if (regenerate) {
      if (!tables[table]) tables[table]=pairProduct(
        restore(lines.trim().split("\n").slice(0,-1).join("\n")).M,E);
      const result=residues(tables[table],path.t??path.time,degree,degree,mid);
      ensure(JSON.stringify(result)===JSON.stringify(path),"Charged screen changed");
    }
    if (!path.v) continue;
    const p=auditProduct(lines,E,path,true);
    const source=read(mid?"drafts/01/LateChargedCut.lean.txt":"drafts/01/ChargedCut.lean.txt");
    const sparse=source.split("def rows :")[1].split("def walk")[0];
    const rows=[...sparse.matchAll(/\((\d+),(\d+),(\d+)\)/g)].map(m=>m.slice(1).map(Number));
    ensure(JSON.stringify(p.rows)===JSON.stringify(rows) && rows.length===(mid?63:45),"Charged rows changed");
    const names=mid?["at64","swapIn","postWord","nextIn","nextOut","lowWord"]:["at64","swapIn","postWord","lowWord"];
    const values=[];
    for(let k=0;k<names.length;k++) {
      const w=p.words[k], list=[...w.slice(0,-1)].map(x=>x.charCodeAt(0)-97);
      const c=w.at(-1)==="A"?"none":"some "+(2*(w.charCodeAt(w.length-1)-66));
      const input=k?source:read("drafts/01/ProductCut.lean.txt");
      ensure(input.includes("def "+names[k]+" : Word := ⟨["+list.join(",")+"], "+c+"⟩"),
        "Charged word changed");
      values.push([list.reduce((a,b)=>a+b,0),list.reduceRight((a,b)=>b-a,0)]);
    }
    for (let i=0;i<values.length;i+=2) {
      ensure((values[i][0]-values[i+1][0])%9===0 && (values[i][1]-values[i+1][1])%11===0,
        "Unmatched register");
    }
    ensure(p.states.join(",")===(mid?"284,102,1240":"10499,46034"),"Wrong product keys");
    report({table,states:p.states,values,final:p.final});
  }
}
module.exports={charged};
if(require.main===module) {
  const fs=require("node:fs"), path=require("node:path");
  charged(f=>fs.readFileSync(path.join(__dirname,f),"utf8"),console.log,process.argv[2]==="--regenerate");
}
