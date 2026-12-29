// Dynamic right-residual tests for the folded decimal 196 search.
// Each nonempty word ends in an uppercase terminal slot (none = A).
// Pair sums 0 through 18 are encoded by a through s, outside first.
"use strict";
function check(ok, reason) {
  if (!ok) throw new Error(reason);
}
const pair = x => String.fromCharCode(x+97);
const slot = c => String.fromCharCode(c+65);
const end = w => w.charCodeAt(w.length-1)-65;
const seed = "hK";
function legal(w) {
  return /^([b-s][a-s]*[A-K]|[C-K])$/.test(w);
}
// Normalize the literal mirrored list of coefficients, then refold the digits.
function step(w) {
  const l = w.length-1, c = end(w), k = 2*l + Number(c>0);
  const d = [];
  let carry = 0;
  for (let i=0; i<k; i++) {
    const j = Math.min(i,k-1-i);
    const x = (j===l ? 2*c-2 : w.charCodeAt(j)-97) + carry;
    d.push(x%10);
    carry = Number(x>=10);
  }
  if (carry) d.push(1);
  let p = "";
  for (let i=0; 2*i+1<d.length; i++) p += pair(d[i]+d[d.length-1-i]);
  return p + slot(d.length%2 ? d[d.length>>1]+1 : 0);
}
const bad = w => /^([b-j][a-j]*[A-F]|[C-F]|l[al]*[AB])$/.test(w);
function hit(w, h) {
  for (let i=0; i<h; i++) {
    if (bad(w)) return true;
    if (i+1<h) w = step(w);
  }
  return false;
}
function forwards(limit) {
  const words = [];
  for (let w=seed; words.length<=limit; w=step(w)) {
    check(!bad(w), "Actual seed word reaches Bad at time "+words.length);
    words.push(w);
  }
  return words;
}
// A tree leaf names a DFA state and has one nonempty access string.
// State 0 is reserved for the empty prefix. The illegal leading 0 loops there.
class Learner {
  constructor() {
    this.access = ["","b"];
    this.rows = [Array(19).fill(1),Array(19).fill(1)];
    this.rows[0][0]=0;
    this.root = {q:1};
    this.leaf = [null,this.root];
  }
  cell(w) {
    let q=0;
    for (let i=0; i<w.length-1; i++) q=this.rows[q][w.charCodeAt(i)-97];
    return 11*q+end(w);
  }
  classify(p) {
    let t=this.root;
    while (t.q===undefined) t=hit(p+t.tail,t.h)===t.old ? t.left : t.right;
    return t.q;
  }
  // Locate a transition where replacing the extended access by the target's
  // representative changes the residual answer. Both represent the same leaf.
  disagreement(w,h) {
    let q=0, prev=hit(w,h);
    for (let i=0; i<w.length-1; i++) {
      const next=this.rows[q][w.charCodeAt(i)-97], tail=w.slice(i+1);
      const old=hit(this.access[next]+tail,h);
      if (prev!==old) return {q, x:w[i], next, tail, h, old};
      q=next;
    }
    return null;
  }
  refine(path,chosen) {
    let a=chosen[path.t];
    for (let i=0; i<path.v.length; i++) {
      const b=path.v[i], h=path.v.length-i;
      check(legal(b) && this.cell(a)===this.cell(b), "Broken cell substitution");
      if (a!==b && hit(a,h)!==hit(b,h)) {
        const d=this.disagreement(a,h) || this.disagreement(b,h);
        check(d, "No representative disagreement");
        return d;
      }
      a=step(b);
    }
    throw new Error("Check literal decimal orbit for a first hit through "+(path.t+path.v.length));
  }
  split(d) {
    const {q,x,next,tail,h,old}=d, p=this.access[q]+x;
    check(this.classify(p)===next && hit(p+tail,h)!==old,"Invalid split");
    const n=this.rows.length, t=this.leaf[next];
    delete t.q;
    Object.assign(t, {tail,h,old,left:{q:next},right:{q:n}});
    this.leaf[next]=t.left;
    this.leaf.push(t.right);
    for (let u=0; u<n; u++) {
      const row=this.rows[u];
      for (let i=0; i<19; i++) {
        if (row[i]===next && hit(this.access[u]+pair(i)+tail,h)!==old) row[i]=n;
      }
    }
    this.access.push(p);
    this.rows.push(Array.from({length:19},(_,j)=>this.classify(p+pair(j))));
  }
}
// The reachable part of Agent107.FoldedTransducer, in initial/edge BFS order.
function physical() {
  const index=new Map(), states=[], edge=[], term=[];
  function intern(o,l,g,d,started) {
    const key=[o,l,g,d,started].join(",");
    if (!index.has(key)) {
      index.set(key,states.length);
      states.push([o,l,g,d,started]);
    }
    return index.get(key);
  }
  intern(0,0,0,-1,false);
  intern(1,0,1,1,false);
  for (const [o,l,g,d,started] of states) {
    const edges=[], terms=[];
    for (let x=started?0:1; x<=18; x++) for (let b=0; b<=1; b++) {
      if (Math.floor((x+b)/10)!==g) continue;
      const y=(x+l)%10 + (o?d:(x+b)%10);
      const next=intern(o,Math.floor((x+l)/10),b,o?(x+b)%10:-1,true);
      edges.push([x,y,next]);
    }
    if (started && l===g) terms.push([0,-1,o?d+1:0]);
    for (let c=started?1:2; c<=10; c++) {
      const z=2*(c-1)+l;
      if (Math.floor(z/10)===g) terms.push([c,o?z%10+d:-1,o?0:z%10+1]);
    }
    edge.push(edges);
    term.push(terms);
  }
  return {states,edge,term};
}
const graph=physical();
// Reconstruct the refined DFA and concrete-edge cache from saved split lines.
// Each last line was printed before that split was applied by the search.
function restore(lines) {
  const M=new Learner(), sample=new Map();
  if (lines) for (const line of lines.trim().split("\n")) {
    const [path,d]=line.split(" | ");
    const [q,x,next,tail,h]=d.split(" ");
    M.split({q:+q,x,next:+next,tail,h:+h,old:hit(M.access[+next]+tail,+h)});
    for (const w of path.split(" ").slice(1))
      if (!bad(w) && !sample.has(w)) sample.set(w,step(w));
  }
  return {M,sample};
}
// A terminal node consists of one table state and a center slot. Explore
// all-low and exceptional inputs to find *every* immediately forbidden node.
function forbidden(M) {
  const a=Array(11*M.rows.length);
  for (let c=2; c<=5; c++) a[c]=slot(c);
  for (const ex of [false,true]) {
    const witness=new Map([[0,""]]);
    for (const [q,w] of witness) {
      if (q) for (let c=0; c<=(ex?1:5); c++) a[11*q+c]=w+slot(c);
      const letters=ex?(q?[0,11]:[11]):(q?[0,1,2,3,4,5,6,7,8,9]:[1,2,3,4,5,6,7,8,9]);
      for (const x of letters) {
        const z=M.rows[q][x];
        if (!witness.has(z)) witness.set(z,w+pair(x));
      }
    }
  }
  return a;
}
// Saturate from known actual terms, first reusing previously found concrete
// transitions. Only terminal implications from real transducer paths are used.
function conflict(M, positives, sample, cap) {
  const n=M.rows.length, m=11*n;
  const ban=forbidden(M), from=new Int32Array(m).fill(-1), why=new Array(m);
  const wait=Array.from({length:m},()=>[]);
  const labels=[], previous=[], letters=[], known=new Set();
  const word=(j,c)=>{
    let w=slot(c);
    while (j>=2) {
      w=pair(letters[j])+w;
      j=previous[j];
    }
    return w;
  };
  function explain(i) {
    const v=[ban[i]];
    while (from[i]>=0) {
      const r=why[i], src=from[i];
      v.push(typeof r==="string"?r:word(r,src%11));
      i=src;
    }
    return {t: -2-from[i],v:v.reverse(),nodes:labels.length};
  }
  function force(dst,src,w) {
    if (from[dst]!==-1) return;
    const todo=[dst];
    from[dst]=src; why[dst]=w;
    for (let j=0;j<todo.length;j++) {
      const u=todo[j];
      if (ban[u]) return explain(u);
      const list=wait[u];
      for (let k=0;k<list.length;k+=2) {
        const t=list[k];
        if (from[t]===-1) {
          todo.push(t);
          from[t]=u; why[t]=list[k+1];
        }
      }
      list.length=0;
    }
  }
  function arc(src,dst,w) {
    if (from[dst]!==-1) return;
    if (from[src]!==-1) return force(dst,src,w);
    wait[src].push(dst,w);
  }
  let r;
  for (let t=0;t<positives.length;t++) {
    if ((r=force(M.cell(positives[t]),-2-t,null))) return r;
  }
  for (const [w,z] of sample) {
    if ((r=arc(M.cell(w),M.cell(z),w))) return r;
  }
  // The two initial carry configurations have indices 0,1. Input/output
  // table states start at 0. Terminal records may include an extra pair.
  function add(id,k,x) {
    if (known.has(id)) return;
    known.add(id);
    previous.push(k); letters.push(x); labels.push(id);
  }
  add(0,-1,-1);
  add(n*n,-1,-1);
  for (let i=0;i<labels.length;i++) {
    if (i>=cap) return {incomplete:true,nodes:i,frontier:labels.length-i};
    const id=labels[i], b=id%n, a=Math.floor(id/n)%n, s=Math.floor(id/(n*n));
    for (const [c,x,y] of graph.term[s]) {
      const dst=x<0?b:M.rows[b][x];
      if ((r=arc(11*a+c,11*dst+y,i))) return r;
    }
    for (const [x,y,h] of graph.edge[s]) add((h*n+M.rows[a][x])*n+M.rows[b][y],i,x);
  }
  const masks=Array(n).fill(0);
  for (let i=0;i<m;i++) if (from[i]!==-1) masks[Math.floor(i/11)]|=1<<(i%11);
  return {masks,nodes:labels.length};
}
function run({limit=128,actual=126,cap=30000,lines=""}={}) {
  const {M,sample}=restore(lines), positives=forwards(actual), history=[];
  for (let n=M.rows.length;n<=limit;n++) {
    const c=conflict(M,positives,sample,cap);
    if (!c.v) return {history,sample:sample.size,c,rows:M.rows};
    check(bad(c.v.at(-1)),"Failure does not end at Bad");
    const d=M.refine(c,positives);
    history.push({n,...c,d});
    if (n===limit) break;
    for (const w of c.v) if (!sample.has(w) && !bad(w)) sample.set(w,step(w));
    M.split(d);
  }
  return {history,sample:sample.size};
}
// Cofinal search. In a reachable finite graph, trim vertices of indegree
// zero repeatedly. Every remaining vertex has a reachable cycle upstream.
// If the cap intervenes, use the reached subgraph for negative evidence only.
function core(starts,visit,cap,unit=false,prime=false) {
  const key=[], index=new Map(), parent=[], labels=[];
  function add(id,i,x) {
    if (index.has(id)) return;
    index.set(id,key.length);
    key.push(id); parent.push(i); labels.push(x);
  }
  for (const root of starts) add(root,-1,-1);
  let truncated=false;
  if (prime) {
    // Seed a breadth-first graph by constant-letter rays at both initial
    // carries. This prioritizes recurrent product nodes before hitting a cap.
    for (let x=1;x<=18;x++) {
      const seen=new Set(starts);
      for (const id of seen) {
        visit(id,(to,z)=>{
          if (z!==x || seen.has(to)) return;
          if (key.length>=cap && !index.has(to)) { truncated=true; return; }
          add(to,index.get(id),x); seen.add(to);
        });
      }
    }
  }

  for (let i=0;i<key.length;i++) {
    visit(key[i],(to,x)=>{
      if (key.length<cap) add(to,i,x);
      else if (!index.has(to)) truncated=true;
    });
  }
  const n=key.length, deg=new Int32Array(n), depth=new Int32Array(n);
  const incoming=new Int32Array(n).fill(-1), last=new Int8Array(n);
  function succ(i,f) {
    visit(key[i],(to,x)=>{ const j=index.get(to); if (j!==undefined) f(j,x); });
  }
  for (let i=0;i<n;i++) succ(i,j=>deg[j]++);
  const prune=[];
  for (let i=0;i<n;i++) if (!deg[i]) prune.push(i);
  let maxFinite=-1;
  for (let k=0;k<prune.length;k++) {
    const i=prune[k];
    maxFinite=Math.max(maxFinite,depth[i]);
    succ(i,j=>{
      depth[j]=Math.max(depth[j],depth[i]+1);
      if (!--deg[j]) prune.push(j);
    });
  }
  for (let i=0;i<n;i++) if (deg[i]) succ(i,(j,x)=>{
    if (incoming[j]<0) { incoming[j]=i; last[j]=x; }
  });
  if (unit) {
    // Restrict witnesses to one-letter loops. Every larger pair count can
    // be realized by taking enough repetitions at this exact cut.
    const todo=[];
    deg.fill(0);
    function remember(j,i,x) {
      if (deg[j]) return;
      deg[j]=1; incoming[j]=i; last[j]=x; todo.push(j);
    }
    for (let i=0;i<n;i++) succ(i,(j,x)=>{ if (j===i) remember(j,i,x); });
    for (let k=0;k<todo.length;k++) {
      const i=todo[k];
      succ(i,(j,x)=>remember(j,i,x));
    }
  }
  function pump(i) {
    const trail=[],seen=new Map();
    while (!seen.has(i)) {
      check(i>=0 && incoming[i]>=0,"Missing incoming donor");
      seen.set(i,trail.length);
      trail.push(pair(last[i]));
      i=incoming[i];
    }
    const t=seen.get(i);
    const loop=trail.slice(t).reverse().join(""), post=trail.slice(0,t).reverse().join("");
    let pre="";
    while (parent[i]>=0) { pre=pair(labels[i])+pre; i=parent[i]; }
    check(loop.length>0,"Empty pump");
    return [pre,loop,post];
  }
  return {key,deg,pump,maxFinite,truncated};
}
function graphs(M,cap,unit=false,prime=false) {
  const D=M.rows, n=D.length;
  // Low and exceptional monitors, with no transitions out of the dead language.
  const safe=core([0],(id,emit)=>{
    if (id===0) {
      for (let x=1;x<=9;x++) emit(D[0][x],x);
      emit(n+D[0][11],11);
    } else if (id<n) {
      for (let x=0;x<=9;x++) emit(D[id][x],x);
    } else {
      for (const x of [0,11]) emit(n+D[id-n][x],x);
    }
  },2*n+1,unit);
  const product=core([0,n*n],(id,emit)=>{
    const s=Math.floor(id/(n*n)), a=Math.floor(id/n)%n, b=id%n;
    for (const [x,y,t] of graph.edge[s]) emit((t*n+D[a][x])*n+D[b][y],x);
  },cap,unit,prime);
  return {safe,product};
}
function longWord([pre,loop,post],c,pairs) {
  return pre+loop.repeat(Math.max(1,Math.ceil((pairs-pre.length-post.length)/loop.length)))+post+slot(c);
}
function lateConflict(M,positives,first,pairs,cap,prime=false) {
  const {safe,product}=graphs(M,cap,false,prime);
  const n=M.rows.length, m=11*n;
  const ban=Array(m), pending=Array.from({length:m},()=>[]);
  const from=new Int32Array(m).fill(-1), via=new Int32Array(m);
  const info={nodes:product.key.length,partial:product.truncated,
              finite:Math.max(safe.maxFinite,product.maxFinite)};
  for (let i=0;i<safe.key.length;i++) if (safe.deg[i]) {
    const a=safe.key[i];
    for (let c=0;c<=(a<n?5:1);c++) ban[11*(a%n)+c]=i;
  }
  // Store only a first source path per cell pair.
  const marked=new Set();
  for (let i=0;i<product.key.length;i++) if (product.deg[i]) {
    const id=product.key[i], b=id%n, a=Math.floor(id/n)%n, s=Math.floor(id/(n*n));
    for (const [c,x,y] of graph.term[s]) {
      const src=11*a+c, dst=11*(x<0?b:M.rows[b][x])+y;
      if (!marked.has(src*m+dst)) {
        marked.add(src*m+dst);
        pending[src].push(dst,i);
      }
    }
  }
  const todo=[];
  for (let t=first;t<positives.length;t++) {
    const a=M.cell(positives[t]);
    if (from[a]===-1) { from[a]=-2-t; todo.push(a); }
  }
  for (let j=0;j<todo.length;j++) {
    let a=todo[j];
    if (ban[a]!==undefined) {
      const parts=[safe.pump(ban[a])], centers=[a%11];
      while (from[a]>=0) {
        parts.push(product.pump(via[a]));
        a=from[a]; centers.push(a%11);
      }
      const v=parts.map((p,k)=>longWord(p,centers[k],pairs)).reverse();
      return {t:-2-from[a],v,parts:parts.reverse(),...info};
    }
    const list=pending[a];
    for (let k=0;k<list.length;k+=2) {
      const d=list[k];
      if (from[d]===-1) {
        todo.push(d); from[d]=a; via[d]=list[k+1];
      }
    }
  }
  if (info.partial || info.finite>=pairs) return {incomplete:true,...info};
  const masks=Array(n).fill(0);
  for (const a of todo) masks[Math.floor(a/11)]|=1<<(a%11);
  return {masks,...info};
}
function late({limit=80,first=64,last=190,cap=4096,lines=""}={}) {
  const {M}=restore(lines), positives=forwards(last), pairs=positives[first].length-1, history=[];
  check(pairs>0 && first<=last && cap>=2,"Bad late bounds");
  for (let n=M.rows.length;n<=limit;n++) {
    const c=lateConflict(M,positives,first,pairs,cap);
    if (!c.v) return {history,pairs,c,rows:M.rows,first};
    check(bad(c.v.at(-1)),"Final pump fails safety test");
    let w=positives[c.t];
    for (let i=0;i<c.v.length;i++) {
      const b=c.v[i];
      check(legal(b) && b.length-1>=pairs && M.cell(w)===M.cell(b),"Invalid pumped source");
      w=step(b);
    }
    const d=M.refine(c,positives);
    history.push({n,...c,d});
    if (n<limit) M.split(d);
  }
  return {history,pairs,first};
}
// Cross-check the executable physical graph against every literal entry in
// lean/P196/Agent107FoldedTransducer/Agent107TransducerTablesData.lean.
function compareGraph(source) {
  const states=[], edge=[], term=[];
  for (const m of source.matchAll(/^def state(\d+) : State := ⟨(\d), (\d), (\d), (\(-1\)|\d), (true|false)⟩$/gm)) {
    const i=Number(m[1]);
    states[i]=[+m[2],+m[3],+m[4],m[5]==="(-1)"?-1:+m[5],m[6]==="true"];
    edge[i]=[]; term[i]=[];
  }
  for (const m of source.matchAll(/⟨state(\d+), (\d+), (\d+), state(\d+)⟩/g))
    edge[+m[1]].push([+m[2],+m[3],+m[4]]);
  const opt=x=>x==="none"?-1:+x.slice(6,-1);
  const code=x=>x==="none"?0:1+opt(x)/2;
  for (const m of source.matchAll(/⟨state(\d+), (none|\(some \d+\)), (none|\(some \d+\)), (none|\(some \d+\))⟩/g))
    term[+m[1]].push([code(m[2]),opt(m[3]),code(m[4])]);
  check(JSON.stringify({states,edge,term})===JSON.stringify(graph),"Graph mismatch");
  return [states.length,edge.flat().length,term.flat().length];
}

// Reverse search over cofinal terminal arcs. Even a partial product suffices
// for a covering set of counterexamples. Any missing arc may still refute
// an uncovered cell, so incomplete products cannot give positive evidence.
function cover(M,cap,emitProof=null,unit=false) {
  const D=M.rows,n=D.length, {safe,product}=graphs(M,cap,unit);
  const bare=core([0],(a,emit)=>{
    for (let x=(a===0?1:0);x<19;x++) emit(D[a][x],x);
  },n);
  const live=new Uint8Array(n), dist=new Int32Array(11*n).fill(-1);
  let count=0;
  for (let i=0;i<bare.key.length;i++) if (bare.deg[i]) {
    live[bare.key[i]]=1;
    count+=11;
  }
  const preds=Array.from({length:n*11},()=>[]), todo=[];
  const remember=(a,h,i,to)=>{
    check(live[Math.floor(a/11)],"Cofinal witness reaches transient cell");
    if (dist[a]===-1) { dist[a]=h; todo.push(a);
      if (emitProof) emitProof(a,to,h,(h?product:safe).pump(i)); }
  };
  for (let i=0;i<safe.key.length;i++) if (safe.deg[i]) {
    const q=safe.key[i];
    for (let c=0;c<=(q<n?5:1);c++) remember((q%n)*11+c,0,i,-1);
  }
  const banned=todo.length;
  for (let i=0;i<product.key.length;i++) if (product.deg[i]) {
    const id=product.key[i], s=Math.floor(id/(n*n)), a=Math.floor(id/n)%n, b=id%n;
    for (const [c,x,y] of graph.term[s]) preds[11*(x<0?b:D[b][x])+y].push(11*a+c,i);
  }
  for (let i=0;i<todo.length;i++) {
    const d=todo[i];
    const list=preds[d];
    for (let k=0;k<list.length;k+=2) remember(list[k],1+dist[d],list[k+1],d);
  }
  return {n,nodes:product.key.length,partial:product.truncated,transient:bare.maxFinite,
          cells:count,banned,covered:todo.length,remaining:count-todo.length,
          maxArcs:todo.length?dist[todo.at(-1)]:-1};
}
function survey(lines,cap=4096,from=2,until=Infinity) {
  const M=new Learner(), data=[];
  for (const line of lines.trim().split("\n")) {
    if (M.rows.length>until) break;
    if (M.rows.length>=from) data.push(cover(M,cap));
    const [q,x,next,tail,h]=line.split(" | ")[1].split(" ");
    M.split({q:+q,x,next:+next,tail,h:+h,old:hit(M.access[+next]+tail,+h)});
  }
  return data;
}

module.exports={run,late,restore,compareGraph,cover,survey,conflict,lateConflict,forwards,pair,step,end,bad,Learner};
