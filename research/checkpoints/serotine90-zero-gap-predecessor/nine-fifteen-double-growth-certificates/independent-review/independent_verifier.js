function independentlyVerifyDoubleGrowthCertificates(leanSource, frozenData) {
  const nodes = [], roots = new Map();
  const definitions = [...leanSource.matchAll(/^(?:private )?def ([A-Za-z0-9_]+) : StateTree :=([\s\S]*?)(?=\n\n)/gm)];
  function parseBody(body) {
    const tokens = body.match(/StateTree\.(?:node|empty)|[A-Za-z_][A-Za-z0-9_]*|\d+|[⟨⟩(),]/g) || [];
    if (tokens.join("") !== body.replace(/\s/g, "")) throw Error("Unexpected tree token");
    let at = 0;
    function expect(t) { if (tokens[at++] !== t) throw Error("Expected " + t); }
    function state() {
      expect("⟨"); const s = [];
      for (let i=0;i<12;i++) { const t=tokens[at++]; if(!/^\d+$/.test(t||"")) throw Error("Non-Nat");
        s.push(Number(t)); if(i<11) expect(","); }
      expect("⟩"); return s;
    }
    function tree() {
      const t=tokens[at++];
      if(t==="(") { const n=tree(); expect(")"); return n; }
      if(t==="StateTree.empty") return -1;
      if(t==="StateTree.node") { const pivot=state(),left=tree(),right=tree();
        nodes.push({pivot,left,right}); return nodes.length-1; }
      if(!roots.has(t)) throw Error("Missing earlier tree "+t);
      return roots.get(t);
    }
    const n=tree(); if(at!==tokens.length) throw Error("Trailing token"); return n;
  }
  for(const m of definitions) {
    if(roots.has(m[1])) throw Error("Duplicate tree "+m[1]); roots.set(m[1],parseBody(m[2]));
  }
  function key(s) {
    let v=BigInt(s[0])*19n+BigInt(s[1]);
    for(let i=2;i<12;i++) v=v*2n+BigInt(s[i]); return v;
  }
  const keys=nodes.map(n=>key(n.pivot));
  const same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
  function contains(name,s) {
    if(name==="StateTree.empty") return false;
    if(!roots.has(name)) throw Error("Missing target "+name);
    let at=roots.get(name); const k=key(s);
    while(at!==-1) { const n=nodes[at]; if(same(s,n.pivot)) return true;
      at=k<keys[at]?n.left:n.right; }
    return false;
  }
  function collect(root) {
    const out=[],stack=[[root,1]],seen=new Set(); let maxDepth=0;
    while(stack.length) { const [at,d]=stack.pop(); if(at===-1) continue;
      if(seen.has(at)) throw Error("Repeated node"); seen.add(at); maxDepth=Math.max(maxDepth,d);
      const n=nodes[at]; out.push(n.pivot); stack.push([n.left,d+1],[n.right,d+1]); }
    return {states:out,maxDepth};
  }
  const requested=frozenData.sets;
  const sets=new Map(),setRecords=[];
  for(const r of requested) {
    const found=collect(roots.get(r.name));
    const expected=new Set(r.states.map(s=>s.join(","))),actual=new Set(found.states.map(s=>s.join(",")));
    const bounded=found.states.every(s=>s.length===12&&s.every(Number.isInteger)&&s.every(x=>x>=0)&&
      s[0]<=18&&s[1]<=18&&s.slice(2).every(x=>x<=1));
    const equal=actual.size===expected.size&&[...actual].every(s=>expected.has(s));
    const allMembers=found.states.every(s=>contains(r.name,s));
    const uniqueKeys=new Set(found.states.map(s=>key(s).toString())).size===found.states.length;
    sets.set(r.name,found.states);
    setRecords.push({name:r.name,count:found.states.length,expected:r.states.length,
      actual_unique:actual.size===found.states.length,exact_data:equal,allMembers,bounded,uniqueKeys,maxDepth:found.maxDepth});
  }
  const jobs=[
    {name:"prefix_one",from:"cut1",to:"cut2",out:9,filter:"prefixOne"},
    {name:"prefix_two",from:"cut2",to:"cut3",out:10,filter:"keepAll"},
    {name:"prefix_three",from:"cut3",to:"cut4",out:9,filter:"keepAll"},
    {name:"prefix_four",from:"cut4",to:"cut5",out:9,filter:"keepAll"},
    {name:"enter_nine",from:"cut5",inclusion:"stableNine"},
    {name:"nine_closed",from:"stableNine",to:"stableNine",out:9,filter:"keepAll"},
    ...[4,17,16,5,9,13,2].map((out,i)=>({name:"tail_"+(i+1),from:i?"afterTail"+i:"stableNine",
      to:i===6?"StateTree.empty":"afterTail"+(i+1),out,filter:"keepAll"}))
  ];
  const stepRecords=[];
  for(const job of jobs) {
    const source=sets.get(job.from);
    if(job.inclusion) { const missing=source.filter(s=>!contains(job.inclusion,s));
      stepRecords.push({...job,states:source.length,missing}); continue; }
    let raw=0,attempted=0,valid=0,kept=0; const destinations=new Set(),missing=[];
    for(const s of source) for(let x=0;x<19;x++) for(let bits=0;bits<32;bits++) {
      raw++;
      const rn=bits&1,qn=(bits>>1)&1,an=(bits>>2)&1,bn=(bits>>3)&1,pn=(bits>>4)&1;
      const Q=(x+s[2])%10+(s[0]+s[3])%10;
      const A=(Q+s[4])%10+(s[1]+s[5])%10;
      const B=(A+s[6])%10+(A+an)%10;
      const P=(B+s[8])%10+(B+bn)%10;
      const highs=[s[3]===Math.floor((x+rn)/10),s[5]===Math.floor((Q+qn)/10),
        s[7]===Math.floor((A+an)/10),s[9]===Math.floor((B+bn)/10),s[11]===Math.floor((P+pn)/10)];
      if(highs.slice(0,4).every(Boolean)) attempted++;
      if(!highs.every(Boolean)||(P+s[10])%10+(P+pn)%10!==job.out) continue;
      valid++;
      const next=[x,Q,Math.floor((x+s[2])/10),rn,Math.floor((Q+s[4])/10),qn,
        Math.floor((A+s[6])/10),an,Math.floor((B+s[8])/10),bn,Math.floor((P+s[10])/10),pn];
      let need;
      switch(job.filter) {
        case "keepAll": need=true; break;
        case "prefixOne": need=P===9; break;
        default: throw Error("Unknown filter");
      }
      if(!need) continue;
      kept++; destinations.add(next.join(","));
      if(!contains(job.to,next)&&missing.length<20) missing.push({source:s,x,rn,qn,an,bn,pn,next});
    }
    stepRecords.push({...job,states:source.length,raw,attempted,valid,kept,distinctDestinations:destinations.size,missing});
  }
  return {schema:"p196-double-growth-independent-flat-source-verifier-v1",status:"COMPUTATIONAL_SOURCE_REVIEW_ONLY",
    parsed_tree_definitions:definitions.length,parsed_state_nodes:nodes.length,sets:setRecords,steps:stepRecords,
    raw_cell_candidates:stepRecords.reduce((n,r)=>n+(r.raw||0),0),
    all_pass:setRecords.every(r=>r.exact_data&&r.allMembers&&r.bounded&&r.uniqueKeys&&r.actual_unique)&&
      stepRecords.every(r=>r.missing.length===0),native_execution:false};
}