function refineSavedIntervalProductByEightSixteen(input, savedSix, saved) {
  "use strict";
  const started = Date.now();
  const LIMIT = {nodes: 23304, transitions: 43648, milliseconds: 20000, jsonCharacters: 8388608};
  const need = (b, m) => { if (!b) throw new Error(m); };
  const deadline = () => need(Date.now() - started <= LIMIT.milliseconds, "resource deadline");
  const beforeInput = JSON.stringify(input), beforeSix = JSON.stringify(savedSix), beforeSaved = JSON.stringify(saved);
  const V = [8, 16, 14, 9, 0, 0, 0], L = [0, 1, 0, 1, 0, 0, 0];
  const COL = ["w", "z", "x"], U = [2, 4, 8, 16, 14, 10];
  const N = 159, S = 2911, B = 2913;
  need(input.schema === "p196-saved-scc-history-input-v1", "input schema");
  need(input.node_count === N && input.edge_count === 421, "original counts");
  need(JSON.stringify(input.clock) === JSON.stringify(U), "clock");
  need(input.base_graph_regenerated === false, "input provenance");
  need(savedSix.schema === "p196-saved-six-row-support-lift-v1", "label source schema");
  need(savedSix.status === "COMPUTATIONAL_ONLY_PENDING_LEAN", "label source status");
  need(savedSix.input_sha256 === "97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df", "label source input binding");
  need(savedSix.lifted_five_row_states === S && savedSix.remaining_six_row_arrows === 5453, "label source counts");
  need(savedSix.base_graph_regenerated === false && savedSix.old_history_construction_repeated === false, "label source provenance");
  need(saved.schema === "p196-saved-six-graph-eight-row-envelope-product-v1", "parent product schema");
  need(saved.status === "COMPUTATIONAL_ONLY_PENDING_LEAN", "parent product status");
  need(saved.input_sha256 === "97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df", "parent input binding");
  need(saved.parent_sha256 === "ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42", "parent label-source binding");
  need(saved.product_nodes === B && saved.remaining_product_transitions === 5456, "parent product counts");
  need(saved.execution.base_graph_regenerated === false && saved.execution.original_history_regenerated === false &&
    saved.execution.previous_support_solver_repeated === false, "parent product provenance");
  const rows = input.rows, original = input.original_ids;
  const sixBase = savedSix.graph.five_row_nodes, sixAdj = savedSix.graph.adjacency;
  const parentNodes = saved.graph.nodes, parentAdj = saved.graph.adjacency;
  const oldCodes = savedSix.graph.old_history_codes;
  need(rows.length === N && original.length === N && new Set(original).size === N, "original labels");
  need(input.adjacency.length === N && sixBase.length === S && sixAdj.length === S, "label-source lengths");
  need(parentNodes.length === B && parentAdj.length === B, "parent product lengths");
  need(JSON.stringify(saved.graph.node_fields) === JSON.stringify(["parent_five_row_id","prefix_code"]), "parent node schema");
  need(oldCodes.length === 2314, "old four-row IDs");
  const isNat = x => Number.isSafeInteger(x) && x >= 0;
  const lows = rows.map(r => {
    need(isNat(r.p) && r.p < 6 && [r.w,r.z,r.x].every(x => isNat(x) && x <= 18), "row bounds");
    need(r.b === 0 || r.b === 1, "w inlet bound");
    const az = Math.floor((r.w + r.b) / 10), ax = Math.floor((r.z + az) / 10);
    need(az <= 1 && ax <= 1, "derived inlet bounds");
    return [r.b, az, ax];
  });
  const oldAdj = input.adjacency.map((a,i) => {
    need(Array.isArray(a) && new Set(a).size === a.length, "original adjacency uniqueness");
    for (const j of a) need(isNat(j) && j < N && rows[j].p === (rows[i].p+1)%6, "original saved edge labels");
    return new Set(a);
  });
  need(input.adjacency.reduce((n,a)=>n+a.length,0) === 421, "original edge total");
  const code4 = p => ((p[0]*N+p[1])*N+p[2])*N+p[3];
  const pathKeys = new Set();
  for (let i=0;i<S;i++) {
    const q=sixBase[i], p=q.path;
    need(Array.isArray(p) && p.length===5 && p.every(j=>isNat(j)&&j<N), "five-row path");
    need(isNat(q.old_source_history_id) && q.old_source_history_id<oldCodes.length &&
      isNat(q.old_target_history_id) && q.old_target_history_id<oldCodes.length, "old history ID range");
    need(oldCodes[q.old_source_history_id]===code4(p.slice(0,4)) &&
      oldCodes[q.old_target_history_id]===code4(p.slice(1,5)), "old history projection");
    for(let k=0;k<4;k++) need(oldAdj[p[k]].has(p[k+1]), "five-row original edge membership");
    const key=p.join(",");
    need(!pathKeys.has(key), "unique saved five-row path"); pathKeys.add(key);
    need(new Set(sixAdj[i]).size===sixAdj[i].length, "saved six-row edge uniqueness");
    for(const j of sixAdj[i]) {
      need(isNat(j)&&j<S, "saved six-row target range");
      need(q.old_target_history_id===sixBase[j].old_source_history_id, "saved history overlap");
      for(let k=0;k<4;k++) need(p[k+1]===sixBase[j].path[k], "saved six-row overlap");
    }
  }
  need(sixAdj.reduce((n,a)=>n+a.length,0)===5453, "saved six-row arrow total");
  const parentKeys = new Set();
  for(let i=0;i<B;i++) {
    const q=parentNodes[i];
    need(Array.isArray(q)&&q.length===2&&isNat(q[0])&&q[0]<S&&isNat(q[1])&&q[1]<512, "parent product label");
    const key=q[0]*512+q[1]; need(!parentKeys.has(key),"unique complete parent context"); parentKeys.add(key);
    need(Array.isArray(parentAdj[i])&&new Set(parentAdj[i]).size===parentAdj[i].length,"parent edge uniqueness");
    for(const j of parentAdj[i]) {
      need(isNat(j)&&j<B,"parent target range");
      need(sixAdj[q[0]].includes(parentNodes[j][0]),"parent projects to saved six-row edge");
      for(let k=0;k<4;k++)need(sixBase[q[0]].path[k+1]===sixBase[parentNodes[j][0]].path[k],"parent row overlap");
    }
  }
  need(parentAdj.reduce((n,a)=>n+a.length,0)===5456,"parent product arrow total");
  // This is a read-only label lookup, not a re-execution of any old predicate or solver.
  const base=parentNodes.map(q=>sixBase[q[0]]);
  const token = (id,c) => ({v:rows[id][COL[c]], l:lows[id][c], p:rows[id].p%2});
  const startToken = s => s.v===8 && s.l===0 && s.p===0;
  function advance(q,s) {
    need(isNat(q)&&q<8, "DFA state");
    if(q===7 && s.p===1 && (s.v<2 || s.v>6)) return -1;
    if(q<7 && s.v===V[q] && s.l===L[q] && s.p===q%2) return q+1;
    return startToken(s) ? 1 : 0;
  }
  const directMask = ids => {
    need(ids.length===8, "direct word length");
    let mask=0;
    for(let c=0;c<3;c++) {
      let match=true;
      for(let k=0;k<7;k++) {
        const s=token(ids[k],c);
        if(s.v!==V[k] || s.l!==L[k] || s.p!==k%2) match=false;
      }
      const end=token(ids[7],c);
      if(match && end.p===1 && (end.v<2 || end.v>6)) mask|=1<<c;
    }
    return mask;
  };
  const scan = ts => {
    let q=0;
    for(let i=0;i<ts.length;i++) { q=advance(q,ts[i]); if(q<0)return i; }
    return -1;
  };
  const prefix = V.map((v,i)=>({v,l:L[i],p:i%2}));
  let syntheticControls=0;
  for(let n=0;n<=7;n++) { need(scan(prefix.slice(0,n))===-1,"proper prefix accepted"); syntheticControls++; }
  for(let v=0;v<=18;v++) for(let l=0;l<=1;l++) {
    need(scan(prefix.concat([{v,l,p:1}]))===((v<2||v>6)?7:-1), "final interval and unconstrained inlet");
    syntheticControls++;
  }
  for(let i=0;i<7;i++) {
    const a=prefix.map(s=>({...s})); a[i].v=(a[i].v+1)%19;
    need(scan(a.concat([{v:0,l:0,p:1}]))===-1,"coefficient perturbation");
    const b=prefix.map(s=>({...s})); b[i].l=1-b[i].l;
    need(scan(b.concat([{v:0,l:0,p:1}]))===-1,"source inlet perturbation");
    syntheticControls+=2;
  }
  need(scan(prefix.map(s=>({...s,p:1-s.p})).concat([{v:0,l:0,p:0}]))===-1,"odd start ignored");
  need(advance(3,{v:8,l:0,p:0})===1 && advance(3,{v:8,l:1,p:0})===0,"unique-start restart");
  syntheticControls+=3;
  const pop = m => { let n=0; for(;m;m&=m-1)n++; return n; };
  const compat=base.map(q=>COL.map((_,c)=>{
    let mask=0;
    for(let initial=0;initial<8;initial++) {
      let s=initial;
      for(const id of q.path) { s=advance(s,token(id,c)); if(s<0)break; }
      if(s>=0)mask|=1<<s;
    }
    need(pop(mask)>=1 && pop(mask)<=2,"known five-row suffix has at most two DFA states");
    return mask;
  }));
  const unpack = code => [code%8,Math.floor(code/8)%8,Math.floor(code/64)];
  const pack = q => q[0]+8*q[1]+64*q[2];
  const nodes=[], adj=[], discovery=[], depth=[], seedIds=[], byKey=new Map();
  const copies=new Uint8Array(B);
  function intern(baseId,code,parent) {
    const key=baseId*512+code;
    if(byKey.has(key))return byKey.get(key);
    const states=unpack(code);
    for(let c=0;c<3;c++)need((compat[baseId][c]&(1<<states[c]))!==0,"DFA suffix compatibility");
    const id=nodes.length;
    need(id<LIMIT.nodes && ++copies[baseId]<=8,"product node bound");
    nodes.push([baseId,code]); adj.push([]);
    discovery.push(parent); depth.push(parent<0?0:depth[parent]+1);
    byKey.set(key,id);
    return id;
  }
  for(let i=0;i<B;i++) {
    const q=[0,0,0];
    for(const id of base[i].path) for(let c=0;c<3;c++) {
      q[c]=advance(q[c],token(id,c)); need(q[c]>=0,"five-row seed cannot complete eight rows");
    }
    seedIds.push(intern(i,pack(q),-1));
  }
  function context7(id) {
    const extra=[];
    let a=id;
    for(let k=0;k<2 && discovery[a]>=0;k++) {
      extra.push(base[nodes[a][0]].path[4]); a=discovery[a];
    }
    return base[nodes[a][0]].path.concat(extra.reverse());
  }
  const cuts=[];
  let evaluations=0,directChecks=0;
  for(let at=0;at<nodes.length;at++) {
    if((at&127)===0)deadline();
    const [baseId,code]=nodes[at], current=unpack(code);
    for(const next of parentAdj[baseId]) {
      need(++evaluations<=LIMIT.transitions,"product transition bound");
      const last=base[next].path[4], nq=[], maskParts=[];
      let mask=0;
      for(let c=0;c<3;c++) {
        nq[c]=advance(current[c],token(last,c));
        if(nq[c]<0) { mask|=1<<c; maskParts.push(c); }
      }
      const context=context7(at);
      if(context.length===7) {
        need(directMask(context.concat([last]))===mask,"DFA/direct eight-row equivalence");
        directChecks++;
      }
      if(mask) {
        need(context.length===7,"rejection has full real history");
        cuts.push([at,next,mask,context.concat([last])]);
      } else {
        adj[at].push(intern(next,pack(nq),at));
      }
    }
  }
  const edgeCount=adj.reduce((s,a)=>s+a.length,0);
  need(evaluations===edgeCount+cuts.length,"complete transition accounting");

  const oldCycle=saved.analysis.cycle;
  need(oldCycle && oldCycle.length===12 && oldCycle.rows.length===12,"frozen returned twelve-cycle");
  need(JSON.stringify(oldCycle.row_fields)===JSON.stringify(
    ["product_id","parent_five_row_id","dense_base_id","original_base_id","p","w","z","x","b","low_z","low_x","prefix_code"]),
    "frozen twelve-cycle row fields");
  const oldCycleBase=oldCycle.rows.map(r=>r[0]);
  const oldCycleDense=oldCycle.rows.map(r=>r[2]);
  need(JSON.stringify(oldCycleDense)===JSON.stringify([127,139,25,45,76,109,125,148,0,41,60,100]),"exact saved twelve literal");
  for(let i=0;i<12;i++) {
    const b=oldCycleBase[i], next=oldCycleBase[(i+1)%12];
    need(isNat(b)&&b<B && base[b].path[4]===oldCycleDense[i],"old literal parent/end-row projection");
    need(parentNodes[b][0]===oldCycle.rows[i][1]&&parentNodes[b][1]===oldCycle.rows[i][11],"old literal DFA context retained");
    need(parentAdj[b].includes(next),"old literal parent wrap");
    for(let j=0;j<5;j++)need(base[b].path[j]===oldCycleDense[((i-4+j)%12+12)%12],"old literal five-row wrap");
  }
  const literalMasks=oldCycleDense.map((_,i)=>directMask(Array.from({length:8},(_,j)=>oldCycleDense[(i+j)%12])));
  need(literalMasks[4]===1 && literalMasks.every((m,i)=>i===4 || m===0),"old literal exact w-only interval violation");
  const literalRotations=[];
  for(let rotation=0;rotation<12;rotation++) {
    let q=unpack(nodes[seedIds[oldCycleBase[rotation]]][1]), rejected=null;
    const history=base[oldCycleBase[rotation]].path.slice();
    for(let step=1;step<=19;step++) {
      const next=oldCycleBase[(rotation+step)%12], last=base[next].path[4];
      history.push(last);
      let mask=0;
      const nq=q.map((s,c)=>advance(s,token(last,c)));
      for(let c=0;c<3;c++)if(nq[c]<0)mask|=1<<c;
      if(mask) {
        need(history.length>=8 && directMask(history.slice(-8))===mask,"rotated literal actual rejection window");
        rejected={rotation,appended_rows:step,mask,word:history.slice(-8)}; break;
      }
      q=nq;
    }
    need(rejected!==null,"all twelve rotations eventually rejected");
    literalRotations.push(rejected);
  }
  const uniformDense=U.map((v,p)=>rows.findIndex(r=>r.p===p&&r.w===v&&r.z===v&&r.x===v&&r.b===Math.floor(v/10)));
  need(uniformDense.every(i=>i>=0),"frozen uniform reference rows");
  const uniformParent=saved.controls.uniform_reference_six_cycle_product_ids;
  need(JSON.stringify(uniformParent)===JSON.stringify([70,827,1445,2122,2417,2784]),"exact saved uniform parent cycle");
  const uniformProduct=[];
  for(let p=0;p<6;p++) {
    const b=uniformParent[p];
    for(let j=0;j<5;j++)need(base[b].path[j]===uniformDense[(p+j)%6],"uniform parent history");
    // Unlike the previous prefix11 filter, the new prefix8 can be active on uniform rows.
    uniformProduct.push(seedIds[b]);
  }
  for(let p=0;p<6;p++)need(adj[uniformProduct[p]].includes(uniformProduct[(p+1)%6]),"uniform true closing edge");
  deadline();

  // Only the newly constructed product is analysed here; no previous SCC or support solver is called.
  const count=nodes.length, reverse=Array.from({length:count},()=>[]);
  for(let u=0;u<count;u++) {
    need(new Set(adj[u]).size===adj[u].length,"product adjacency uniqueness");
    for(const v of adj[u])reverse[v].push(u);
  }
  const visited=new Uint8Array(count), order=[];
  let visits=0;
  for(let root=0;root<count;root++)if(!visited[root]) {
    visited[root]=1;
    const stack=[[root,0]];
    while(stack.length) {
      if((++visits&2047)===0)deadline();
      const top=stack[stack.length-1], u=top[0];
      if(top[1]<adj[u].length) {
        const v=adj[u][top[1]++];
        if(!visited[v]) { visited[v]=1; stack.push([v,0]); }
      } else { order.push(u); stack.pop(); }
    }
  }
  need(order.length===count,"complete product finishing order");
  const component=new Int32Array(count); component.fill(-1);
  const members=[];
  for(let oi=order.length-1;oi>=0;oi--) {
    const root=order[oi];
    if(component[root]>=0)continue;
    const id=members.length, current=[], stack=[root];
    component[root]=id;
    while(stack.length) {
      const u=stack.pop(); current.push(u);
      if((++visits&2047)===0)deadline();
      for(const v of reverse[u])if(component[v]<0) { component[v]=id; stack.push(v); }
    }
    members.push(current);
  }
  const endRow = u => base[nodes[u][0]].path[4];
  const nonreference = u => { const r=rows[endRow(u)]; return r.x!==U[r.p]; };
  const summaries=members.map((m,id)=>({
    id, nodes:m.length,
    cyclic:m.length>1 || adj[m[0]].includes(m[0]),
    nonreference_x_nodes:m.reduce((s,u)=>s+(nonreference(u)?1:0),0)
  }));
  const cyclicSummaries=summaries.filter(s=>s.cyclic);
  const nonrefComponents=cyclicSummaries.filter(s=>s.nonreference_x_nodes>0);
  let cycle=null,rank=null;
  if(nonrefComponents.length) {
    let first=-1;
    for(let u=0;u<count;u++)if(summaries[component[u]].cyclic && nonreference(u)) {first=u;break;}
    need(first>=0,"nonreference cyclic witness origin");
    const cid=component[first], next=adj[first].find(v=>component[v]===cid);
    need(next!==undefined,"cyclic internal successor");
    let ids;
    if(next===first)ids=[first];
    else {
      const previous=new Int32Array(count); previous.fill(-1);
      const queue=[next]; previous[next]=next;
      for(let at=0;at<queue.length && previous[first]<0;at++) {
        const u=queue[at];
        for(const v of adj[u])if(component[v]===cid && previous[v]<0) {
          previous[v]=u; queue.push(v);
        }
      }
      need(previous[first]>=0,"SCC return path");
      const path=[first];
      for(let u=first;u!==next;) { u=previous[u]; path.push(u); }
      path.reverse();
      ids=[first].concat(path.slice(0,-1));
    }
    const dense=ids.map(endRow), length=ids.length;
    need(length>0 && length%6===0,"true six-phase cycle closure");
    for(let i=0;i<length;i++) {
      const u=ids[i], v=ids[(i+1)%length];
      need(adj[u].includes(v),"literal product closing edge");
      need(parentAdj[nodes[u][0]].includes(nodes[v][0]),"literal parent closing edge");
      need(rows[dense[(i+1)%length]].p===(rows[dense[i]].p+1)%6,"literal clock wrap");
      const expected=unpack(nodes[u][1]).map((s,c)=>advance(s,token(dense[(i+1)%length],c)));
      need(expected.every(s=>s>=0) && pack(expected)===nodes[v][1],"literal DFA closure");
      for(let j=0;j<5;j++)need(
        base[nodes[u][0]].path[j]===dense[((i-4+j)%length+length)%length],
        "literal parent history closure");
      need(directMask(Array.from({length:8},(_,j)=>dense[(i+j)%length]))===0,"literal all eight-row wrap windows");
    }
    need(ids.some(nonreference),"literal nonreference x");
    cycle={
      length, component_id:cid,
      row_fields:["product_id","parent_product_id","parent_five_row_id","dense_base_id","original_base_id","p","w","z","x","b","low_z","low_x","old_prefix_code","new_prefix_code"],
      rows:ids.map(u=>{
        const d=endRow(u),r=rows[d];
        const parent=nodes[u][0];
        return [u,parent,parentNodes[parent][0],d,original[d],r.p,r.w,r.z,r.x,r.b,lows[d][1],lows[d][2],parentNodes[parent][1],nodes[u][1]];
      }),
      all_saved_parent_edges:true, all_history_overlaps:true, all_clock_wraps:true,
      all_dfa_closing_edges:true, all_eight_row_wrap_windows_checked:true,
      nonreference_x_positions:ids.flatMap((u,i)=>nonreference(u)?[i]:[]),
      hidden_states_shared_across_windows:false, physical_realization_claimed:false,
      lean_verified:false
    };
  } else {
    const edges=Array.from({length:members.length},()=>new Set()), indegree=new Int32Array(members.length);
    for(let u=0;u<count;u++)for(const v of adj[u])if(component[u]!==component[v])edges[component[u]].add(component[v]);
    for(const a of edges)for(const v of a)indegree[v]++;
    const queue=[];
    for(let i=0;i<indegree.length;i++)if(indegree[i]===0)queue.push(i);
    for(let at=0;at<queue.length;at++)for(const v of edges[queue[at]])if(--indegree[v]===0)queue.push(v);
    need(queue.length===members.length,"condensation acyclic");
    const values=new Int32Array(members.length);
    for(let i=queue.length-1;i>=0;i--)for(const v of edges[queue[i]])values[queue[i]]=Math.max(values[queue[i]],values[v]+1);
    for(let u=0;u<count;u++)for(const v of adj[u])if(component[u]!==component[v])
      need(values[component[u]]>values[component[v]],"condensation rank decreases");
    need(cyclicSummaries.every(s=>s.nonreference_x_nodes===0),"only reference x can recur");
    rank={
      status:"COMPUTATIONAL_CERTIFICATE_CANDIDATE_PENDING_LEAN",
      component_values:Array.from(values),
      strict_on_cross_component_edges:true,
      every_cyclic_component_has_reference_x:true,
      interpretation:"No recurrent component with nonreference x in this exact product; not physical completeness or a P196 theorem."
    };
  }
  deadline();

  const cutCounts=[0,0,0];
  for(const cut of cuts)for(let c=0;c<3;c++)if(cut[2]&(1<<c))cutCounts[c]++;
  const copyHistogram=Array(9).fill(0);
  for(const n of copies)copyHistogram[n]++;
  need(JSON.stringify(input)===beforeInput && JSON.stringify(savedSix)===beforeSix && JSON.stringify(saved)===beforeSaved,"all three immutable inputs unchanged");
  const result={
    schema:"p196-saved-interval-product-eight-sixteen-product-v1",
    status:"COMPUTATIONAL_ONLY_PENDING_LEAN",
    input_blob:"172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f",
    input_sha256:"97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df",
    parent_blob:"95053b2b732ca1e1e63194c592cd219cb60876e6",
    parent_sha256:"aa92396e081131463ca1da537264f80e64d6e1c9f91a253be89945b4a9390f71",
    label_source_blob:"642a5de5fa93045b2b7ec841391702f179562c58",
    label_source_sha256:"ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42",
    label_source_used_only_for_existing_paths_and_projection:true,
    mathematical_acceptance_binding:"External exact source, strict/replay/audit receipt annotation required before this single invocation.",
    new_predicate:{
      source_phase:"even",
      first_seven_values:V, first_seven_actual_low_inlets:L,
      eighth_value_required_interval:[2,6], eighth_inlet_restricted:false,
      columns:COL,
      z_inlet:"floor((w+b)/10)",
      x_inlet:"floor((z+floor((w+b)/10))/10)",
      prefix_code:"qw+8*qz+64*qx; states are after the last row of the saved five-row node",
      unique_start_value:8
    },
    parent_product_nodes:B, parent_product_arrows:5456,
    saved_five_row_label_count:S, saved_six_row_label_arrows:5453,
    product_nodes:count, candidate_product_transitions:evaluations,
    rejected_product_transitions:cuts.length, remaining_product_transitions:edgeCount,
    rejected_transitions_by_column:cutCounts,
    product_copies_per_parent_histogram:copyHistogram,
    graph:{
      node_fields:["parent_product_id","new_prefix_code"],
      nodes, adjacency:adj,
      seed_product_ids_in_parent_order:seedIds,
      first_discovery_parent:discovery,
      parent_graph_referenced_unchanged:true,
      entire_parent_node_and_old_DFA_context_preserved:true,
      original_four_row_history_ids_preserved:true,
      original_dense_and_global_row_ids_preserved:true,
      rejected_fields:["source_product_id","target_parent_product_id","column_mask","dense_eight_row_word"],
      rejected:cuts
    },
    analysis:{
      component_count:members.length,
      component_ids:Array.from(component),
      component_summaries:summaries,
      cyclic_component_count:cyclicSummaries.length,
      nonreference_x_cyclic_component_count:nonrefComponents.length,
      cycle,rank,
      nonreference_definition:"x at the current last row differs from the six-phase uniform boundary",
      original_SCC_repeated:false
    },
    controls:{
      synthetic_token_checks:syntheticControls,
      prefix_length_less_than_eight_not_rejected:true,
      final_inlet_zero_and_one_checked:true,
      all_nineteen_final_values_checked:true,
      odd_start_ignored:true,
      unique_start_restart_checked:true,
      original_twelve_cycle_first_window_masks:literalMasks,
      original_twelve_cycle_all_rotations_rejected:literalRotations,
      uniform_reference_six_cycle_parent_ids:uniformParent,
      uniform_reference_six_cycle_product_ids:uniformProduct,
      uniform_reference_six_cycle_retained:true,
      direct_eight_row_checks_on_actual_discovery_paths:directChecks,
      complete_candidate_transition_accounting:true,
      old_inputs_byte_structure_unchanged:true
    },
    coordinate_scope:{
      retained_columns:"w at K, z at K+1, x at K+2",
      common_width:"K+5<M",
      common_interior_margin:"origin(u)+4<=K for every row of the eight-row window",
      theorem_horizon:"t+7<=T; the eighth observed row is target-only for the new theorem",
      inherited_time_horizon:"T=t+8 supplies inherited time bounds only",
      separate_parent_premises:"Original parent membership, uniform right boundary, coordinate projection, and all inherited origin/width hypotheses remain separately required; they are not consequences of this new margin.",
      no_all_time_fixed_absolute_column_inference:true,
      no_First228_inference_from_one_cap:true
    },
    resources:{
      declared_limits:LIMIT,
      measured_product_nodes:count,
      measured_transition_evaluations:evaluations,
      max_discovery_depth:depth.reduce((a,b)=>Math.max(a,b),0),
      memory_usage_measured:false
    },
    execution:{
      intended_engine:"functions.exec V8",
      one_shot_guard_and_first_exception_preserved_by_caller:true,
      base_graph_regenerated:false,
      original_history_regenerated:false,
      old_SCC_analysis_repeated:false,
      previous_support_solver_repeated:false,
      hidden_support_enumeration:false,
      separate_candidate_query:false,
      compiler_or_checker_run:false
    },
    scope:"Exact new finite product of the complete saved interval-product nodes and arrows only; inherited context is retained. No graph-completeness or physical-converse claim.",
    elapsed_ms:Date.now()-started,
    lean_verified:false,
    physical_realization_claimed:false,
    P196_decided:false
  };
  const encoded=JSON.stringify(result);
  need(/^[\x00-\x7f]*$/.test(encoded),"ASCII result size accounting");
  need(encoded.length<=LIMIT.jsonCharacters,"result size limit");
  deadline();
  return result;
}
