"use strict";

/*
Exact computational model for symmetric coefficient words.
This is finite-state evidence, not a Lean theorem or an actual196 claim.
Rows, in forward order: G source, NG4 source, NG3 source, NG2 source,
NG1 source, target.  Every source coefficient is in [0,18].
*/
function createJointCarryDP() {
  const ngCache = new Map(), gCache = new Map();
  const transitionCache = new Map(), centreCache = new Map();
  const assert = (b, message) => { if (!b) throw new Error(message); };
  const pair = (l,h) => l + 2*h;
  const low = p => p & 1;
  const high = p => (p >> 1) & 1;
  function encode(pairs,delay) {
    assert(pairs.length === 5 && pairs.every(p=>Number.isInteger(p)&&p>=0&&p<4),
      "five binary carry pairs required");
    assert(Number.isInteger(delay)&&delay>=0&&delay<10,"invalid delayed digit");
    let bits=0;
    for(let d=0;d<5;d++) bits |= pairs[d] << (2*d);
    return bits+1024*delay;
  }
  function decode(code) {
    assert(Number.isInteger(code)&&code>=0&&code<10240,"invalid state code");
    return {pairs:Array.from({length:5},(_,d)=>(code>>(2*d))&3),
      delay:Math.floor(code/1024)};
  }
  function ngCells(p,y,mode) {
    const key=p+":"+y+":"+mode;
    if(ngCache.has(key)) return ngCache.get(key);
    const l=low(p),h=high(p),out=[];
    for(let x=(mode==="outer"?1:0);x<=18;x++) for(let z=0;z<=1;z++) {
      const u=Math.floor((x+l)/10);
      if(Math.floor((x+z)/10)!==h || (x+l)%10+(x+z)%10!==y) continue;
      if(mode==="centre" && (x%2!==0 || z!==l || u!==h)) continue;
      out.push({x,next:pair(u,z)});
    }
    ngCache.set(key,out);return out;
  }
  function growthCells(p,delay,y,outer) {
    const key=p+":"+delay+":"+y+":"+Number(outer);
    if(gCache.has(key)) return gCache.get(key);
    const l=low(p),h=high(p),out=[];
    for(let x=(outer?1:0);x<=18;x++) for(let z=0;z<=1;z++) {
      const u=Math.floor((x+l)/10);
      if(Math.floor((x+z)/10)!==h) continue;
      if((outer ? x%10+1 : (x+l)%10+delay)!==y) continue;
      out.push({x,next:pair(u,z),delay:(x+z)%10});
    }
    gCache.set(key,out);return out;
  }
  function transitions(code,y,outer=false) {
    assert(Number.isInteger(y)&&y>=0&&y<=18,"target coefficient out of bounds");
    const key=code+":"+y+":"+Number(outer);
    if(transitionCache.has(key)) return transitionCache.get(key);
    const state=decode(code),out=new Map();
    const newPairs=[],xs=[];
    function visit(d,target) {
      if(d<4) {
        for(const c of ngCells(state.pairs[d],target,outer?"outer":"inner")) {
          newPairs[d]=c.next;xs[d]=c.x;visit(d+1,c.x);
        }
      } else {
        for(const c of growthCells(state.pairs[4],state.delay,target,outer)) {
          const to=encode([...newPairs,c.next],c.delay);
          const old=out.get(to);
          if(old) old.multiplicity += 1n;
          else out.set(to,{to,multiplicity:1n,coefficients:[...xs,c.x]});
        }
      }
    }
    visit(0,y);
    const result=[...out.values()].sort((a,b)=>a.to-b.to);
    transitionCache.set(key,result);return result;
  }
  function centralChoices(code,y) {
    const key=code+":"+y;
    if(centreCache.has(key)) return centreCache.get(key);
    const state=decode(code),xs=[];
    let multiplicity=0n,coefficients=null;
    if(low(state.pairs[4])===high(state.pairs[4])) {
      function visit(d,target) {
        if(d===4) {
          if(target===2*state.delay) {
            multiplicity += 1n;
            if(coefficients===null) coefficients=[...xs];
          }
          return;
        }
        for(const c of ngCells(state.pairs[d],target,"centre")) {
          xs[d]=c.x;visit(d+1,c.x);
        }
      }
      visit(0,y);
    }
    const result={multiplicity,coefficients};
    centreCache.set(key,result);return result;
  }
  function start() {
    return new Map([[encode([0,0,0,0,pair(0,1)],0),
      {count:1n,trail:null}]]);
  }
  function advance(dist,y,outer=false,keepWitness=true) {
    const out=new Map();
    for(const [code,node] of dist) for(const edge of transitions(code,y,outer)) {
      const old=out.get(edge.to),count=node.count*edge.multiplicity;
      if(old) old.count += count;
      else out.set(edge.to,{
        count,
        trail:keepWitness?{previous:node.trail,coefficients:edge.coefficients}:null
      });
    }
    assert(out.size<=10240,"state-space bound exceeded");
    return out;
  }
  function finish(dist,y=6,keepWitness=true) {
    let count=0n,witness=null,acceptedStates=0;
    for(const [code,node] of dist) {
      const ending=centralChoices(code,y);
      if(ending.multiplicity===0n) continue;
      count += node.count*ending.multiplicity;acceptedStates++;
      if(witness===null&&keepWitness) {
        const columns=[];
        for(let t=node.trail;t!==null;t=t.previous) columns.push(t.coefficients);
        columns.reverse();
        const halves=Array.from({length:5},(_,d)=>columns.map(c=>c[d]));
        const reverseRows=halves.map((half,d)=>{
          if(d<4) {
            const h=[...half,ending.coefficients[d]];
            return [...h,...half.slice().reverse()];
          }
          return [...half,...half.slice().reverse()];
        });
        witness=reverseRows.slice().reverse();
      }
    }
    return {count,witness,acceptedStates};
  }
  function target(j,mask) {
    assert(Number.isInteger(j)&&j>=3,"j must be at least three");
    assert(Number.isInteger(mask)&&mask>=0&&mask<32,"five-bit mask required");
    const b=Array.from({length:5},(_,i)=>(mask>>i)&1);
    const half=[18,0,...Array(j-2).fill(9),14,
      3+9*b[0],4+9*b[1],1+9*b[2],8+9*b[3],5+9*b[4],6];
    return [...half,...half.slice(0,-1).reverse()];
  }
  function suffix(prefix,mask,keepWitness=true) {
    const b=Array.from({length:5},(_,i)=>(mask>>i)&1);
    let dist=prefix;
    for(const y of [14,3+9*b[0],4+9*b[1],1+9*b[2],8+9*b[3],5+9*b[4]])
      dist=advance(dist,y,false,keepWitness);
    return finish(dist,6,keepWitness);
  }
  function forward(word) {
    const carries=[0],digits=[];
    for(const x of word) {
      const n=x+carries[carries.length-1];
      digits.push(n%10);carries.push(Math.floor(n/10));
    }
    const terminal=carries[carries.length-1];
    if(terminal!==0) digits.push(terminal);
    return {carry:terminal,carries,word:digits.map((x,i)=>x+digits[digits.length-1-i])};
  }
  function admissible(word) {
    return word.length>0 && word[0]>0 &&
      word.every((x,i)=>Number.isInteger(x)&&x>=0&&x<=18&&x===word[word.length-1-i]) &&
      (word.length%2===0 || word[(word.length-1)/2]%2===0);
  }
  function checkWitness(j,mask,rows) {
    const wanted=target(j,mask),all=[...rows,wanted];
    assert(rows.length===5,"five source rows required");
    assert(all.every(admissible),"inadmissible full word");
    assert(all[0].length===2*j+12 &&
      all.slice(1).every(x=>x.length===2*j+13),"wrong widths");
    const edges=[];
    for(let i=0;i<5;i++) {
      const result=forward(all[i]);
      assert(result.carry===(i===0?1:0),"wrong terminal carry");
      assert(JSON.stringify(result.word)===JSON.stringify(all[i+1]),"full forward edge mismatch");
      edges.push({carry:result.carry,carries:result.carries});
    }
    return {rows:all,widths:all.map(x=>x.length),clock:edges.map(e=>e.carry),edges};
  }
  function one(j,mask,keepWitness=true) {
    const word=target(j,mask),k=(word.length-1)/2;
    let dist=start(),peak=dist.size;
    for(let i=0;i<k;i++){
      dist=advance(dist,word[i],i===0,keepWitness);peak=Math.max(peak,dist.size);
    }
    const result=finish(dist,word[k],keepWitness);
    if(result.witness!==null) result.witness=checkWitness(j,mask,result.witness);
    return {...result,peakStates:peak};
  }
  function basePrefix(keepWitness=true) {
    return advance(advance(start(),18,true,keepWitness),0,false,keepWitness);
  }
  function mass(dist) {let n=0n;for(const x of dist.values())n+=x.count;return n;}
  return {encode,decode,ngCells,growthCells,transitions,centralChoices,
    start,advance,finish,target,suffix,forward,admissible,checkWitness,
    one,basePrefix,mass};
}

function runRegularR6JointExperiment(baselineCensus,maxJ=256) {
  const assert=(b,m)=>{if(!b)throw new Error(m);};
  const e=createJointCarryDP();
  assert(Number.isInteger(maxJ)&&maxJ>=24,"maxJ must be at least 24");
  assert(Array.isArray(baselineCensus.cases)&&baselineCensus.cases.length===256,
    "exact 256-case baseline required");
  const baseline=[],baselineWitnesses=[],caseKeys=new Set();
  for(const c of baselineCensus.cases) {
    assert(Number.isInteger(c.j)&&c.j>=3&&c.j<=10&&
      Number.isInteger(c.mask)&&c.mask>=0&&c.mask<32,"baseline case outside scope");
    const key=c.j+":"+c.mask;assert(!caseKeys.has(key),"duplicate baseline case");
    caseKeys.add(key);
    const r=e.one(c.j,c.mask,true),count=r.count.toString();
    assert(count===String(c.growth_before_four_ng),"baseline count mismatch "+key);
    baseline.push({j:c.j,mask:c.mask,expected:String(c.growth_before_four_ng),
      actual:count,peak_states:r.peakStates,accepted_states:r.acceptedStates});
    if(r.witness!==null)baselineWitnesses.push({j:c.j,mask:c.mask,count,witness:r.witness});
  }
  const base=e.basePrefix(false),seen=new Set(base.keys()),queue=[...seen],edges=[];
  for(let i=0;i<queue.length;i++)for(const edge of e.transitions(queue[i],9,false)) {
    edges.push({from:queue[i],to:edge.to,multiplicity:edge.multiplicity.toString(),
      coefficients:edge.coefficients});
    if(!seen.has(edge.to)){seen.add(edge.to);queue.push(edge.to);}
  }
  const graph={
    base_states:[...base].map(([code,n])=>({code,count:n.count.toString(),...e.decode(code)})),
    node_count:seen.size,edge_count:edges.length,
    nodes:[...seen].sort((a,b)=>a-b).map(code=>({code,...e.decode(code)})),edges
  };
  const adj=new Map(graph.nodes.map(x=>[x.code,[]]));
  const rev=new Map(graph.nodes.map(x=>[x.code,[]]));
  for(const edge of edges){adj.get(edge.from).push(edge);rev.get(edge.to).push(edge);}
  const terminals={};
  for(const mask of [10,21]) {
    terminals[mask]=[];
    for(const n of graph.nodes) {
      const r=e.suffix(new Map([[n.code,{count:1n,trail:null}]]),mask,false);
      if(r.count>0n)terminals[mask].push({code:n.code,
        multiplicity:r.count.toString(),accepted_states:r.acceptedStates});
    }
  }
  let prefix=base;
  const extension=[],supports=[],extensionWitnesses=[];
  for(let j=3;j<=maxJ;j++) {
    prefix=e.advance(prefix,9,false,false);
    const mask=j%2===1?10:21,r=e.suffix(prefix,mask,false);
    extension.push({j,mask,count:r.count.toString(),prefix_states:prefix.size,
      prefix_paths:e.mass(prefix).toString(),accepted_states:r.acceptedStates});
    if(j<=30)supports.push({j,codes:[...prefix.keys()].sort((a,b)=>a-b)});
    if(r.count>0n&&extensionWitnesses.length<4) {
      const r2=e.one(j,mask,true);assert(r2.count===r.count,"shared-prefix count mismatch");
      extensionWitnesses.push({j,mask,count:r.count.toString(),witness:r2.witness});
    }
  }
  const even=supports.find(x=>x.j===22),odd=supports.find(x=>x.j===23);
  function supportStep(codes) {
    const out=new Set();
    for(const c of codes)for(const edge of e.transitions(c,9,false))out.add(edge.to);
    return [...out].sort((a,b)=>a-b);
  }
  const supportCycle={
    even_j:22,odd_j:23,even_codes:even.codes,odd_codes:odd.codes,
    even_to_odd:JSON.stringify(supportStep(even.codes))===JSON.stringify(odd.codes),
    odd_to_even:JSON.stringify(supportStep(odd.codes))===JSON.stringify(even.codes)
  };
  assert(supportCycle.even_to_odd&&supportCycle.odd_to_even,"Boolean two-cycle failed");
  for(const c of extension)assert((c.count!=="0")===
    (c.j%2===1?c.j>=9:c.j>=12),"selected model threshold changed");
  let tick=0;
  const indices=new Map(),lowlink=new Map(),stack=[],on=new Set(),components=[];
  function tarjan(v) {
    indices.set(v,tick);lowlink.set(v,tick++);stack.push(v);on.add(v);
    for(const edge of adj.get(v)) {
      const w=edge.to;
      if(!indices.has(w)){tarjan(w);lowlink.set(v,Math.min(lowlink.get(v),lowlink.get(w)));}
      else if(on.has(w))lowlink.set(v,Math.min(lowlink.get(v),indices.get(w)));
    }
    if(lowlink.get(v)===indices.get(v)) {
      const component=[];let w;
      do{w=stack.pop();on.delete(w);component.push(w);}while(w!==v);
      components.push(component.sort((a,b)=>a-b));
    }
  }
  for(const v of adj.keys())if(!indices.has(v))tarjan(v);
  const cyclic=[];
  for(const component of components) {
    const members=new Set(component);
    const inner=edges.filter(x=>members.has(x.from)&&members.has(x.to));
    if(component.length===1&&!inner.some(x=>x.from===x.to))continue;
    const distance=new Map([[component[0],0]]),q=[component[0]];
    for(let i=0;i<q.length;i++)for(const edge of adj.get(q[i]))
      if(members.has(edge.to)&&!distance.has(edge.to)) {
        distance.set(edge.to,distance.get(q[i])+1);q.push(edge.to);
      }
    const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t;}return a;};
    let period=0;
    for(const edge of inner)period=gcd(period,
      Math.abs(distance.get(edge.from)+1-distance.get(edge.to)));
    cyclic.push({nodes:component.length,edges:inner.length,period,codes:component});
  }
  const initial=new Map(),bq=[];
  for(const c of base.keys()){initial.set(c,{distance:0,previous:null});bq.push(c);}
  for(let i=0;i<bq.length;i++)for(const edge of adj.get(bq[i]))
    if(!initial.has(edge.to)) {
      initial.set(edge.to,{distance:initial.get(bq[i]).distance+1,previous:edge});
      bq.push(edge.to);
    }
  const pumps=[];
  for(const mask of [10,21]) {
    const ends=new Map(),rq=[];
    for(const t of terminals[mask]) {
      ends.set(t.code,{distance:0,next:null,terminal:t.code});rq.push(t.code);
    }
    for(let i=0;i<rq.length;i++)for(const edge of rev.get(rq[i]))
      if(!ends.has(edge.from)) {
        ends.set(edge.from,{distance:ends.get(rq[i]).distance+1,next:edge,
          terminal:ends.get(rq[i]).terminal});rq.push(edge.from);
      }
    let best=null;
    for(const c of graph.nodes.map(x=>x.code)) {
      if(!initial.has(c)||!ends.has(c))continue;
      const length=initial.get(c).distance+ends.get(c).distance;
      if((length+2)%2!==(mask===10?1:0))continue;
      for(const first of adj.get(c)) {
        const second=adj.get(first.to).find(edge=>edge.to===c);
        if(second&&(!best||length<best.length))best={length,j:length+2,state:c,
          cycle:[first,second],terminal:ends.get(c).terminal};
      }
    }
    assert(best!==null,"no two-step pumping certificate");
    const pathBefore=[];let c=best.state;
    while(initial.get(c).previous){const edge=initial.get(c).previous;pathBefore.push(edge);c=edge.from;}
    pathBefore.reverse();
    const pathAfter=[];c=best.state;
    while(ends.get(c).next){const edge=ends.get(c).next;pathAfter.push(edge);c=edge.to;}
    const baseState=pathBefore.length?pathBefore[0].from:best.state;
    const samples=[];
    for(const repeats of [0,1,2,4,16,64]) {
      const b=e.basePrefix(true).get(baseState);
      assert(b!==undefined,"missing actual initial path");
      let current=baseState,trail=b.trail;
      const path=[...pathBefore];
      for(let k=0;k<repeats;k++)path.push(...best.cycle);
      path.push(...pathAfter);
      for(const edge of path) {
        assert(edge.from===current,"disconnected pumping edge");
        const actual=e.transitions(current,9,false).find(x=>x.to===edge.to);
        assert(actual&&JSON.stringify(actual.coefficients)===JSON.stringify(edge.coefficients),
          "pumping edge differs from exact cell computation");
        current=edge.to;trail={previous:trail,coefficients:edge.coefficients};
      }
      const j=path.length+2;
      const r=e.suffix(new Map([[current,{count:1n,trail}]]),mask,true);
      assert(r.witness!==null,"pumped path fails central gluing");
      const checked=e.checkWitness(j,mask,r.witness);
      const value=word=>{let n=0n,p=1n;for(const x of word){n+=BigInt(x)*p;p*=10n;}return n;};
      const targetValue=value(checked.rows[5]);
      samples.push({repeats,j,mask,widths:checked.widths,clock:checked.clock,
        target_value:targetValue.toString(),target_mod11:(targetValue%11n).toString(),
        full_forward_edges_checked:5,
        ...(repeats<=2?{witness:checked}:{})});
    }
    pumps.push({mask,...best,base_state:baseState,
      prefix:pathBefore,suffix:pathAfter,samples});
  }
  return {
    status:"COMPUTATIONAL_ONLY_NO_LEAN_ACCEPTANCE",
    model:"Five actual shared-carry layers G+0000 on the complete symmetric regular-r6 target family",
    bit_order:["A","B","D","E","F"],
    target_width:"2*j+13",growth_source_width:"2*j+12",
    baseline:{cases:baseline.length,matches:baseline.length,results:baseline,witnesses:baselineWitnesses},
    extension:{min_j:3,max_j:maxJ,masks:"odd j -> 10; even j -> 21",cases:extension,witnesses:extensionWitnesses},
    graph,
    graph_analysis:{
      component_count:components.length,
      component_sizes:components.map(x=>x.length).sort((a,b)=>b-a),
      cyclic_components:cyclic,terminal_prefix_states:terminals,
      supports_before_cycle:supports.filter(x=>x.j<22),support_cycle:supportCycle
    },
    pumping_certificates:pumps,
    qualifications:[
      "No final globally-low-row condition is added: the target begins with coefficient 18.",
      "No actual196 reachability, first-hit statement, or native theorem acceptance is asserted.",
      "The mod11 branch restriction is supplied externally; this program does not prove it.",
      "The model predicts selected-mask existence exactly for odd j>=9 and even j>=12; formal soundness/completeness remains to be proved."
    ]
  };
}
if(typeof module!=="undefined"&&module.exports)
  module.exports={createJointCarryDP,runRegularR6JointExperiment};
