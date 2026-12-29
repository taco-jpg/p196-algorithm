// Independent arithmetic replay. No transducer traversal, bad-language
// regular expression, mirrored carry code, or search classifier is used here.
"use strict";
function ensure(ok,msg) { if (!ok) throw new Error(msg); }
function plus(n) { return n+BigInt(String(n).split("").reverse().join("")); }
function pal(n) { return String(n)===String(n).split("").reverse().join(""); }
function folded(n) {
  const s=String(n);
  let w="";
  for (let i=0;i<(s.length>>1);i++) w+=String.fromCharCode(97+(+s[i])+(+s[s.length-1-i]));
  return w+(s.length%2?String.fromCharCode(66+(+s[s.length>>1])):"A");
}
function real(w) {
  ensure(/^(?:[b-s][a-s]*[A-K]|[C-K])$/.test(w),"Illegal word "+w);
  let lo="",hi="";
  for (const x of w.slice(0,-1)) {
    const v=x.charCodeAt(0)-97, l=Math.max(0,v-9);
    hi+=v-l;
    lo=l+lo;
  }
  const n=BigInt(hi+(w.endsWith("A")?"":w.charCodeAt(w.length-1)-66)+lo);
  ensure(folded(n)===w,"Bad integer realization");
  return n;
}
function encode(history) {
  return history.map(({t,v,d:{q,x,next,tail,h}})=>
    [t,...v,"|",q,x,next,tail,h].join(" ")).join("\n")+"\n";
}
// Rebuild carry at a pair cut by ordinary column addition on a decimal
// realization. Delay equals the displaced high digit of the sum on growth.
function atCut(n,j) {
  const s=String(n), c=[0];
  let digits="";
  for (let i=0;i<s.length;i++) {
    const z=(+s[i])+(+s[s.length-i-1])+c[i];
    c.push(Math.floor(z/10));
    digits=String(z%10)+digits;
  }
  const grow=c[s.length];
  if (grow) digits="1"+digits;
  ensure(BigInt(digits)===plus(n),"Carry arithmetic error");
  return [grow,c[j],c[s.length-j],grow?Number(digits[j]):-1,j>0].join(",");
}
function loopCheck(state,w,mark,isLast,pairs) {
  const fields=mark.split(".");
  ensure(fields.length===3,"Malformed loop");
  const [p,v,s]=fields;
  ensure(p.length>0 && v.length>0 && w.length>pairs,"Unusable pump");
  const c=w.at(-1), width=p.length+s.length;
  const count=Math.max(1,Math.ceil((pairs-width)/v.length));
  ensure(w===p+v.repeat(count)+s+c,"Incorrect exponent");
  ensure(state(p+"A")===state(p+v+"A"),"Input automaton loop broken");
  const n=real(w);
  if (isLast) {
    const letters=w.slice(0,-1);
    ensure((/^[b-j][a-j]*$/.test(letters) && c<="F") ||
           (/^l[al]*$/.test(letters) && c<="B"),"Safety loop broken");
    return;
  }
  const i=p.length, j=i+v.length, y=folded(plus(n));
  ensure(atCut(n,i)===atCut(n,j),"Physical loop broken");
  ensure(state(y.slice(0,i)+"A")===state(y.slice(0,j)+"A"),"Output automaton loop broken");
}
function marks(history) {
  return history.map(c=>c.parts.map(p=>p.join(".")).join(" ")).join("\n")+"\n";
}
function replay(lines,loops="",pairs=0,first=0,last=126,audit=null) {
  const markers=loops?loops.trim().split("\n").map(w=>w.split(" ")):null;
  if (markers) ensure(markers.length===lines.trim().split("\n").length,"Pump count");
  const access=["","b"], D=Array(38).fill(1), buckets=[new Set([0]),new Set()];
  D[0]=0;
  for (let j=1;j<38;j++) buckets[1].add(j);
  const rules=[[],[]], hits=new Map();
  function test(w,h) {
    let r=hits.get(w);
    if (!r) {
      r={n: real(w),depth:0,hit:Infinity}; hits.set(w,r);
    }
    while (r.depth<h && r.hit===Infinity) {
      r.n=plus(r.n); r.depth++;
      if (pal(r.n)) r.hit=r.depth;
    }
    return r.hit<=h;
  }
  function state(w) {
    let q=0;
    for (const x of w.slice(0,-1)) q=D[19*q+x.charCodeAt(0)-97];
    return q;
  }
  // This representation stores the chronological list of splits that
  // removed prefixes from a given bucket. A new row walks those lists.
  function destination(p) {
    let a=1;
    for (;;) {
      const r=rules[a].find(({tail,h,old})=>test(p+tail,h)!==old);
      if (!r) return a;
      a=r.fresh;
    }
  }
  const orbit=[196n];
  let longest=0,latest=0,edges=0,singles=0,maxh=0;
  for (const line of lines.trim().split("\n")) {
    const [trace,record]=line.split(" | "), [ts,...path]=trace.split(" ");
    const [qs,x,zs,tail,hs]=record.split(" ");
    const q=+qs, z=+zs, t=+ts, h=+hs, fresh=access.length;
    ensure(Number.isSafeInteger(t) && t>=first && t<=last && path.length && h>0 && h<=path.length,"Bad trace");
    while (orbit.length<=t) orbit.push(plus(orbit.at(-1)));
    longest=Math.max(longest,path.length);
    latest=Math.max(latest,t); maxh=Math.max(maxh,h);
    singles+=Number(path.length===1);
    let a=folded(orbit[t]), splitFound=false;
    ensure(a.length-1>=pairs,"Short starting word");
    if (markers) ensure(markers[fresh-2].length===path.length,"Missing marker");
    for (let i=0;i<path.length;i++) {
      const w=path[i], k=path.length-i;
      ensure(state(a)===state(w) && a.at(-1)===w.at(-1),"Invalid switch at table "+fresh);
      if (markers) loopCheck(state,w,markers[fresh-2][i],i+1===path.length,pairs);
      const n=plus(real(w));
      if (i+1===path.length) ensure(pal(n),"Final sum is not a palindrome");
      else edges++;
      if (k===h && test(a,h)!==test(w,h)) {
        for (const u of [a,w]) {
          const j=u.length-1-tail.length;
          if (j>=0 && u.endsWith(x+tail) && state(u.slice(0,j)+"A")===q) splitFound=true;
        }
      }
      a=folded(n);
    }
    ensure(splitFound && D[19*q+x.charCodeAt(0)-97]===z,"Split outside this trace");
    if (audit) audit(D,state);
    const old=test(access[z]+tail,h), p=access[q]+x;
    ensure(test(p+tail,h)!==old && destination(p)===z,"Missing answer difference");
    access.push(p);
    rules[z].push({tail,h,old,fresh}); rules.push([]);
    buckets.push(new Set());
    for (const j of buckets[z]) {
      const a=access[Math.floor(j/19)]+String.fromCharCode(97+j%19);
      if (test(a+tail,h)!==old) {
        D[j]=fresh;
        buckets[z].delete(j); buckets[fresh].add(j);
      }
    }
    for (let i=0;i<19;i++) {
      const v=destination(p+String.fromCharCode(97+i));
      buckets[v].add(D.length);
      D.push(v);
    }
    ensure(state(p+"A")===fresh,"New representative unreachable");
  }
  return {tables:access.length-2,largest:access.length-1,edges,singles,longest,latest,maxh};
}
// The solver may use truncated graphs. Verify every selected pump and
// forbid route in ordinary decimal arithmetic before counting coverage.
function checkCover(D,state,cover,unit=false) {
  const n=D.length/19, rows=Array.from({length:n},(_,i)=>D.slice(i*19,(i+1)*19));
  const cell=w=>11*state(w)+w.charCodeAt(w.length-1)-65;
  const depth=new Map();
  let threshold=4;
  const stats=cover({rows},n<146?4096:12288,(a,to,h,parts)=>{
    const w=parts.join("")+String.fromCharCode(65+a%11);
    const z=plus(real(w));
    ensure(!depth.has(a) && cell(w)===a,"Wrong source cell");
    if (h===0) ensure(to===-1 && pal(z),"Missing palindrome");
    else ensure(cell(folded(z))===to && depth.get(to)===h-1,"Missing predecessor");
    loopCheck(state,w,parts.join("."),h===0,1);
    if (unit) {
      ensure(parts[1].length===1,"Missing one-letter loop");
      ensure(folded(z).length>=w.length,"Update shortened pair count");
      threshold=Math.max(threshold,w.length-1);
    }
    depth.set(a,h);
  },unit);
  if (unit) stats.threshold=threshold;
  // Verify coverage independently of any cofinal-vertex classification.
  // All 4-pair destinations lie in the covered set, which is letter-closed.
  const good=new Set();
  for (let q=0;q<n;q++) {
    let all=true;
    for (let c=0;c<11;c++) if (!depth.has(11*q+c)) all=false;
    if (all) good.add(q);
  }
  for (const q of good) ensure(rows[q].every(r=>good.has(r)),"Not letter-closed");
  let reached=new Set(rows[0].slice(1));
  for (let l=1;l<4;l++) {
    const next=new Set();
    for (const q of reached) for (const r of rows[q]) next.add(r);
    reached=next;
  }
  for (const q of reached) ensure(good.has(q),"Uncovered four-pair destination");
  ensure(depth.size===stats.covered && good.size*11===depth.size,"Partial cell");
  return stats;
}
function auditSummary(stats) {
  return {tables:stats.length,cells:stats.reduce((s,x)=>s+x.covered,0),
          banned:stats.reduce((s,x)=>s+x.banned,0),
          partial:stats.filter(x=>x.partial).length,
          maxArcs:Math.max(...stats.map(x=>x.maxArcs))};
}
function main(args,readFile,report) {
  const {compareGraph,run,late,cover}=require("./search.cjs");
  report("Literal states, transitions and terminals",compareGraph(readFile("../../../lean/P196/Agent107FoldedTransducer/Agent107TransducerTablesData.lean")));
  const first=readFile("traces.txt"), second=readFile("late.txt"), loops=readFile("pumps.txt");
  report("Unrestricted",replay(first));
  report("Late",replay(second,loops,15,64,190));
  if (args[0]==="--cover" || args[0]==="--exact-length") {
    const unit=args[0]==="--exact-length";
    const stats=[];
    replay(second,loops,15,64,190,(D,state)=>stats.push(checkCover(D,state,cover,unit)));
    report(unit?"One-letter cover":"Cofinal cover",auditSummary(stats));
    if (unit) report("Maximum threshold in pairs",Math.max(...stats.map(x=>x.threshold)));
    if (args[1]==="--details") report(JSON.stringify(stats));
  }
  if (args[0]==="--regenerate") {
    const a=run({limit:1024}), b=late({limit:192});
    ensure(encode(a.history)===first && encode(b.history)===second && marks(b.history)===loops,
      "Regeneration changed a saved trace");
    report("Both searches matched the saved files");
  }
  if (args[0]==="--resume") {
    const isLate=args[1]==="late", lines=isLate?second:first;
    const limit=Number(args[2]), cap=Number(args[3]);
    ensure(isLate || args[1]==="full","Choose full or late");
    ensure(Number.isSafeInteger(limit) && limit>(isLate?192:1024) && limit<=100000,
      "Limit must exceed the checkpoint and be at most 100000 for exact numeric keys");
    ensure(Number.isSafeInteger(cap) && cap>=2,"Invalid product cap");
    const result=(isLate?late:run)({lines,limit,cap});
    if (result.history.length) {
      const newTrace=encode(result.history);
      report("Additional traces",newTrace);
      if (isLate) {
        const newMarks=marks(result.history);
        report("Additional pumps",newMarks);
        report("Rechecked late",replay(lines+newTrace,loops+newMarks,15,64,190));
      } else report("Rechecked unrestricted",replay(lines+newTrace));
    }
    if (result.c) {
      report(result.c.incomplete?"INCOMPLETE":"PROVISIONAL, original checker required",
        JSON.stringify(result));
    } else report("Requested tables refuted");
  }
}
module.exports={encode,marks,replay,main,ensure,loopCheck,real,plus,pal,folded};
if (require.main===module) {
  const fs=require("node:fs"), path=require("node:path");
  main(process.argv.slice(2),f=>fs.readFileSync(path.join(__dirname,f),"utf8"),console.log);
}
