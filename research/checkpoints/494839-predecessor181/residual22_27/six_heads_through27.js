function sixResidualHeadsThrough27(input) {
  "use strict";
  const started = Date.now();
  const limits = input.limits;
  const fail = message => { throw new Error(message); };
  const checkTime = () => {
    if (Date.now() - started > limits.wall_ms) fail("WALL_LIMIT");
  };
  if (input.schema !== "p196-selected16-six-residual-heads-through27-input-v1" ||
      input.source_phase !== 22 || input.terminal_phase !== 27 ||
      limits.wall_ms !== 15000 || limits.max_bit_obligations !== 1000 ||
      limits.max_output_bytes !== 1048576) fail("SCOPE_MISMATCH");
  if (input.seeds.length !== 6 || input.left_rows.length !== 8 ||
      input.left_rows.some(r => r.length !== 20 ||
        r.some(x => !Number.isSafeInteger(x) || x < 0 || x > 18))) fail("INPUT_SHAPE");
  for (let i = 0; i < 6; i++) {
    const seed = input.seeds[i];
    if (seed.id !== i || seed.prefix.length !== 13 ||
        seed.prefix.some(x => !Number.isSafeInteger(x) || x < 0 || x > 18) ||
        JSON.stringify(seed.codes) !== "[0,1,2,3,4,5,6,7]") fail("SEED_SHAPE");
  }
  const div = (a,b) => Math.floor(a/b);
  const getD = (a,i) => i < a.length ? a[i] : 0;
  const equal = (a,b) => a.length === b.length && a.every((x,i) => x === b[i]);
  const norm = (xs,c) => {
    const digits = [];
    for (const x of xs) { digits.push((x+c)%10); c = div(x+c,10); }
    return [digits,c];
  };
  const leftRow = t => input.left_rows[t%8];
  const clock = t => t%2 === 0 ? 1 : 0;
  const advance = t => t%4 === 0 ? 1 : 0;
  const cut = t => div(t+3,4);
  const leftLow = (t,j) => {
    const r = leftRow(t);
    const c = norm(r.concat(r),0)[1];
    return norm(r.slice(0,j%20),c)[1];
  };
  const leftHigh = (t,j) => {
    const r = leftRow(t), reverse = r.slice().reverse();
    const c = norm(reverse.concat(reverse),0)[1];
    return norm(r.slice(j%20).reverse(),c)[1];
  };
  const leftHighDigit = (t,j) => (getD(leftRow(t),j%20)+leftHigh(t,j+1))%10;
  const partialRaw = (t,src,inward) => {
    const low = norm(src,leftLow(t,cut(t)))[0];
    const high = norm(src.slice().reverse(),inward)[0].reverse();
    return src.map((_,i) => getD(low,i) +
      (clock(t) === 0 ? getD(high,i) :
        i === 0 ? leftHighDigit(t,cut(t)+19) : getD(high,i-1)));
  };
  const headDomain = t => t%80 === 25 ? [6,8] :
    t%80 === 26 ? [12,17] : t%80 === 27 ? [9,14] :
    t%80 === 45 ? [4,9] : [getD(leftRow(t),cut(t)%20)];
  // For exactly 23 <= t <= 27, the original 36/45/53 guard clauses are inactive.
  // oneGuard first removes the last retained coefficient, as the Lean definition does.
  const oneGuardParts = (t,q) => {
    if (t < 23 || t > 27) fail("GUARD_OUTSIDE_FROZEN_PHASES");
    const base = q.slice(0,Math.max(0,q.length-1));
    const domain = headDomain(t);
    const head = getD(base,0);
    const head_ok = domain.includes(head);
    const prefix27_ok = t !== 27 || equal(base.slice(0,7),input.target27_prefix);
    return {base,head,domain,head_ok,prefix27_ok,value:head_ok && prefix27_ok};
  };
  const partialEdgeParts = (t,src,dst,inward,raw) => {
    const high_exit = norm(src.slice().reverse(),inward)[1];
    const required_high_exit = leftHigh(t,cut(t));
    const checks = {
      phase_lt240:t<240,source_nonempty:src.length>0,
      source_bound:src.every(x=>x<=18),target_bound:dst.every(x=>x<=18),
      inward_bound:inward<=1,high_exit_equal:high_exit===required_high_exit,
      moving_head:advance(t)!==1 ||
        getD(raw,0)===getD(leftRow((t+1)%240),cut(t)%20),
      destination_equal:equal(advance(t)===1 ? raw.slice(1) : raw,dst)
    };
    return {high_exit,required_high_exit,checks,
      value:Object.values(checks).every(Boolean)};
  };
  const encode = (seed,code) => 8*seed+code;
  const decode = context => [div(context,8),context%8];
  const contexts = node => [...node.contexts].sort((a,b)=>a-b);
  const nodes = [], edges = [], layers = [];
  const nodeKey = (s,p) => s+"|"+p.join(",");
  let current = new Map(), obligations = 0;
  for (const seed of input.seeds) {
    const n = {id:nodes.length,phase:22,prefix:seed.prefix.slice(),
      contexts:new Set(seed.codes.map(code=>encode(seed.id,code)))};
    if (current.has(nodeKey(22,n.prefix))) fail("DUPLICATE_INITIAL_PREFIX");
    nodes.push(n); current.set(nodeKey(22,n.prefix),n);
  }
  layers.push({phase:22,node_ids:[...current.values()].map(n=>n.id)});
  for (let s=22; s<27; s++) {
    checkTime();
    const next = new Map();
    for (const node of current.values()) {
      if (node.phase!==s) fail("PHASE_MISMATCH");
      const before = contexts(node);
      for (const eta of [0,1]) {
        checkTime();
        obligations++;
        if (obligations>limits.max_bit_obligations) fail("EDGE_LIMIT");
        const raw=partialRaw(s,node.prefix,eta), dst=raw.slice(advance(s));
        const edge=partialEdgeParts(s,node.prefix,dst,eta,raw);
        const guard=oneGuardParts(s+1,dst);
        const actual_gate_value=div(getD(node.prefix,12)+eta,10);
        const gate_pass=before.filter(context=>{
          const code=context%8;
          return s>24 || actual_gate_value===div(code,2**(s-22))%2;
        });
        const carried=edge.value && guard.value ? gate_pass : [];
        let target_id=null;
        if (carried.length) {
          const key=nodeKey(s+1,dst);
          let target=next.get(key);
          if (!target) {
            target={id:nodes.length,phase:s+1,prefix:dst.slice(),contexts:new Set()};
            nodes.push(target); next.set(key,target);
          }
          for (const context of carried) target.contexts.add(context);
          target_id=target.id;
        }
        edges.push({
          id:edges.length,phase:s,source_id:node.id,eta,raw,destination:dst,
          partial_edge:edge,target_guard:guard,
          source_gate:{active:s<=24,observed:actual_gate_value,
            required_formula:s<=24?"floor(code/2^"+(s-22)+")%2":"true"},
          source_contexts:before.map(decode),gate_pass_contexts:gate_pass.map(decode),
          carried_contexts:carried.map(decode),target_id
        });
      }
    }
    current=next;
    layers.push({phase:s+1,node_ids:[...current.values()].map(n=>n.id)});
  }
  checkTime();
  const serialNodes=nodes.map(n=>({id:n.id,phase:n.phase,prefix:n.prefix,
    contexts:contexts(n).map(decode)}));
  const outgoing=new Map();
  for(const edge of edges) {
    if(!outgoing.has(edge.source_id))outgoing.set(edge.source_id,[]);
    outgoing.get(edge.source_id).push(edge);
  }
  // Enumerate paths only inside this already computed finite DAG.
  // No predicate, recurrence, new phase, or feasibility query is evaluated here.
  const paths=[];
  const follow=(node_id,context,edge_ids)=>{
    checkTime();
    const node=nodes[node_id];
    if(node.phase===27) {
      paths.push({seed:div(context,8),code:context%8,edge_ids,
        terminal_id:node_id,terminal_prefix:node.prefix});
      return;
    }
    for(const edge of outgoing.get(node_id)||[]) {
      if(edge.target_id!==null &&
         edge.carried_contexts.some(pair=>encode(pair[0],pair[1])===context))
        follow(edge.target_id,context,edge_ids.concat(edge.id));
    }
  };
  for(const seed of input.seeds)for(const code of seed.codes)
    follow(seed.id,encode(seed.id,code),[]);
  const summaries=input.seeds.map(seed=>({
    seed:seed.id,prefix:seed.prefix,
    codes:seed.codes.map(code=>{
      const selected=paths.filter(p=>p.seed===seed.id&&p.code===code);
      let last=22;
      for(const layer of layers) if(layer.node_ids.some(id=>
        nodes[id].contexts.has(encode(seed.id,code))))last=layer.phase;
      return {code,status:selected.length?"SURVIVES_THROUGH27":"DEAD_BEFORE_OR_AT27",
        path_count:selected.length,last_reachable_phase:last,
        terminal_ids:[...new Set(selected.map(p=>p.terminal_id))]};
    })
  }));
  const result={
    schema:"p196-selected16-six-residual-heads-through27-result-v1",
    status:"COMPLETE",scope:{source_phase:22,terminal_phase:27,seeds:6,codes:8,
      initial_contexts:48,inlets:[0,1],max_bit_obligations:1000},
    counts:{physical_nodes:nodes.length,bit_obligations:obligations,
      carried_edges:edges.filter(e=>e.target_id!==null).length,
      terminal_nodes:current.size,complete_paths:paths.length,
      surviving_contexts:summaries.reduce((n,r)=>n+r.codes.filter(c=>
        c.status==="SURVIVES_THROUGH27").length,0)},
    layers,nodes:serialNodes,edges,paths,seed_context_summaries:summaries,
    qualification:{
      actual_carries:"All code contexts use the same packed H22(12)+2H23(12)+4H24(12); each edge's eta remains its own actual high inlet.",
      projection:"Context pairs, not independent seed and code masks, are propagated.",
      terminal:"Phase27 only; no later feasibility claim.",
      native:"NOT_INVOKED",
      old_shorter4238:"CONSUMED_OUTCOME_UNOBSERVED_UNTOUCHED"
    }
  };
  const text=JSON.stringify(result,null,2)+"\n";
  if(text.length>limits.max_output_bytes)fail("OUTPUT_LIMIT");
  // All result keys and values are ASCII. This also makes length the UTF-8 byte count.
  if(/[^\x00-\x7f]/.test(text))fail("NON_ASCII_OUTPUT");
  checkTime();
  return {text,result,elapsed_ms:Date.now()-started};
}
