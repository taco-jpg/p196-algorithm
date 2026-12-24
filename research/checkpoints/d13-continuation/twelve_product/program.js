function refineSavedHighInletByTwelveHidden(input, savedSix, oldProduct, saved) {
  "use strict";
  const started=Date.now();
  const LIMIT={nodes:23320,transitions:43664,milliseconds:20000,jsonCharacters:8388608};
  const need=(b,m)=>{if(!b)throw new Error(m);};
  const deadline=()=>need(Date.now()-started<=LIMIT.milliseconds,"resource deadline");
  const before=[input,savedSix,oldProduct,saved].map(x=>JSON.stringify(x));
  const N=159,S=2911,O=2913,B=2915,COL=["w","z","x"],U=[2,4,8,16,14,10];
  const V=[8,12,5,9,0,0,0,7,15,5,11,4],L=[1,0,1,1,0,0,0,1,0,1,0];
  const isNat=x=>Number.isSafeInteger(x)&&x>=0;
  need(input.schema==="p196-saved-scc-history-input-v1"&&input.node_count===N&&input.edge_count===421,"original input identity");
  need(JSON.stringify(input.clock)===JSON.stringify(U)&&input.base_graph_regenerated===false,"original clock/provenance");
  need(savedSix.schema==="p196-saved-six-row-support-lift-v1"&&savedSix.lifted_five_row_states===S&&savedSix.remaining_six_row_arrows===5453,"saved label identity");
  need(oldProduct.schema==="p196-saved-six-graph-eight-row-envelope-product-v1"&&oldProduct.product_nodes===O&&oldProduct.remaining_product_transitions===5456,"ancestor product identity");
  need(saved.schema==="p196-saved-product-high-inlet-six-row-edge-filter-v1"&&saved.unchanged_parent_nodes===B&&saved.remaining_edges===5458,"actual saved HighInlet parent identity");
  for(const x of [savedSix,oldProduct,saved])need(x.input_sha256==="97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df","original row binding");
  need(oldProduct.parent_sha256==="ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42","ancestor label binding");
  need(saved.label_source_sha256==="ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42"&&saved.ancestor_product_sha256==="aa92396e081131463ca1da537264f80e64d6e1c9f91a253be89945b4a9390f71","actual saved parent projection bindings");
  need(saved.parent_sha256==="0ab31fbeffadaedaff475a11f1583434d4d5bcd516f73d2d158cbde16f190bc4","retained older parent identity");
  need(saved.status==="COMPUTATIONAL_ONLY_PENDING_LEAN"&&saved.execution.previous_support_solver_repeated===false&&saved.execution.new_DFA_constructed===false,"actual saved parent status");
  need(saved.graph.all_parent_vertex_ids_preserved===true&&saved.graph.all_parent_vertex_payloads_preserved===true&&saved.graph.all_prior_DFA_contexts_and_masks_preserved===true,"actual saved parent contexts");
  const rows=input.rows,original=input.original_ids;
  const five=savedSix.graph.five_row_nodes,oldCodes=savedSix.graph.old_history_codes,sixAdj=savedSix.graph.adjacency;
  const ancestorNodes=oldProduct.graph.nodes,ancestorAdj=oldProduct.graph.adjacency;
  const parentNodes=saved.graph.nodes,parentAdj=saved.graph.adjacency;
  need(rows.length===N&&original.length===N&&new Set(original).size===N,"original label lengths");
  need(five.length===S&&oldCodes.length===2314&&sixAdj.length===S,"saved five-row labels");
  need(ancestorNodes.length===O&&ancestorAdj.length===O&&parentNodes.length===B&&parentAdj.length===B,"actual input graph lengths");
  need(JSON.stringify(oldProduct.graph.node_fields)===JSON.stringify(["parent_five_row_id","prefix_code"]),"ancestor node schema");
  need(JSON.stringify(saved.graph.node_fields)===JSON.stringify(["parent_product_id","new_prefix_code"]),"actual parent node schema");
  const lows=rows.map(r=>{
    need(isNat(r.p)&&r.p<6&&[r.w,r.z,r.x].every(v=>isNat(v)&&v<=18)&&(r.b===0||r.b===1),"original row bounds");
    const az=Math.floor((r.w+r.b)/10),ax=Math.floor((r.z+az)/10);
    need(az<=1&&ax<=1,"derived inlet bounds");return[r.b,az,ax];
  });
  const originalAdj=input.adjacency.map((xs,u)=>{
    need(Array.isArray(xs)&&new Set(xs).size===xs.length,"original edge uniqueness");
    for(const v of xs)need(isNat(v)&&v<N&&rows[v].p===(rows[u].p+1)%6,"original clock edge");
    return new Set(xs);
  });
  need(originalAdj.length===N&&input.adjacency.reduce((n,xs)=>n+xs.length,0)===421,"original saved edge total");
  const code4=p=>((p[0]*N+p[1])*N+p[2])*N+p[3];
  const pathKeys=new Set();
  for(let i=0;i<S;i++){
    const f=five[i],p=f.path;
    need(Array.isArray(p)&&p.length===5&&p.every(j=>isNat(j)&&j<N),"saved five-row path");
    need(isNat(f.old_source_history_id)&&f.old_source_history_id<oldCodes.length&&isNat(f.old_target_history_id)&&f.old_target_history_id<oldCodes.length,"old history ID range");
    need(oldCodes[f.old_source_history_id]===code4(p.slice(0,4))&&oldCodes[f.old_target_history_id]===code4(p.slice(1,5)),"exact original history projection");
    for(let j=0;j<4;j++)need(originalAdj[p[j]].has(p[j+1]),"saved original history edge");
    const key=p.join(",");need(!pathKeys.has(key),"unique saved five-row path");pathKeys.add(key);
    need(Array.isArray(sixAdj[i])&&new Set(sixAdj[i]).size===sixAdj[i].length,"saved six-row adjacency uniqueness");
    for(const j of sixAdj[i]){
      need(isNat(j)&&j<S,"saved six-row target range");
      for(let k=0;k<4;k++)need(p[k+1]===five[j].path[k],"saved six-row overlap");
    }
  }
  need(sixAdj.reduce((n,xs)=>n+xs.length,0)===5453,"saved six-row arrow count");
  const ancestorKeys=new Set();
  for(let i=0;i<O;i++){
    const q=ancestorNodes[i];
    need(Array.isArray(q)&&q.length===2&&isNat(q[0])&&q[0]<S&&isNat(q[1])&&q[1]<512,"complete ancestor payload");
    const key=q[0]*512+q[1];need(!ancestorKeys.has(key),"distinct ancestor contexts");ancestorKeys.add(key);
    need(Array.isArray(ancestorAdj[i])&&new Set(ancestorAdj[i]).size===ancestorAdj[i].length,"ancestor edge uniqueness");
    for(const j of ancestorAdj[i]){
      need(isNat(j)&&j<O,"ancestor target range");
      need(sixAdj[q[0]].includes(ancestorNodes[j][0]),"ancestor projection to saved support arrow");
    }
  }
  need(ancestorAdj.reduce((n,xs)=>n+xs.length,0)===5456,"ancestor arrow count");
  const parentKeys=new Set();
  const base=parentNodes.map(q=>{
    need(Array.isArray(q)&&q.length===2&&isNat(q[0])&&q[0]<O&&isNat(q[1])&&q[1]<512,"complete actual parent payload");
    const key=q[0]*512+q[1];need(!parentKeys.has(key),"distinct actual parent contexts");parentKeys.add(key);
    return five[ancestorNodes[q[0]][0]];
  });
  for(let i=0;i<B;i++){
    need(Array.isArray(parentAdj[i])&&new Set(parentAdj[i]).size===parentAdj[i].length,"actual parent edge uniqueness");
    for(const j of parentAdj[i]){
      need(isNat(j)&&j<B,"actual parent target range");
      need(ancestorAdj[parentNodes[i][0]].includes(parentNodes[j][0]),"actual parent preserves ancestor arrow");
      for(let k=0;k<4;k++)need(base[i].path[k+1]===base[j].path[k],"actual parent five-row overlap");
    }
  }
  need(parentAdj.reduce((n,xs)=>n+xs.length,0)===5458,"actual saved parent arrow total");
  // All preceding checks are read-only label/projection checks, never old predicate or support evaluation.
  const token=(id,c)=>({v:rows[id][COL[c]],l:lows[id][c],p:rows[id].p%2});
  const startToken=s=>s.v===8&&s.l===1&&s.p===0;
  function advance(q,s){
    need(isNat(q)&&q<12,"DFA state");
    if(q===11&&s.p===1&&s.v===4)return -1;
    if(q<11&&s.v===V[q]&&s.l===L[q]&&s.p===q%2)return q+1;
    return startToken(s)?1:0;
  }
  const directMask=ids=>{
    need(ids.length===12,"direct twelve-row word length");
    let mask=0;
    for(let c=0;c<3;c++){
      let match=true;
      for(let k=0;k<11;k++){
        const s=token(ids[k],c);
        if(s.v!==V[k]||s.l!==L[k]||s.p!==k%2)match=false;
      }
      const end=token(ids[11],c);
      if(match&&end.p===1&&end.v===4)mask|=1<<c;
    }
    return mask;
  };
  const scan=ts=>{
    let q=0;
    for(let i=0;i<ts.length;i++){q=advance(q,ts[i]);if(q<0)return i;}
    return -1;
  };
  const prefix=V.slice(0,11).map((v,i)=>({v,l:L[i],p:i%2}));
  let syntheticControls=0;
  for(let n=0;n<=11;n++){need(scan(prefix.slice(0,n))===-1,"proper prefix accepted");syntheticControls++;}
  for(let v=0;v<=18;v++)for(let l=0;l<=1;l++){
    need(scan(prefix.concat([{v,l,p:1}]))===(v===4?11:-1),"last coefficient exact and last inlet free");syntheticControls++;
  }
  for(let i=0;i<11;i++){
    const a=prefix.map(s=>({...s}));a[i].v=(a[i].v+1)%19;
    need(scan(a.concat([{v:4,l:0,p:1}]))===-1,"source coefficient perturbation");
    const b=prefix.map(s=>({...s}));b[i].l=1-b[i].l;
    need(scan(b.concat([{v:4,l:0,p:1}]))===-1,"source inlet perturbation");
    syntheticControls+=2;
  }
  need(scan(prefix.map(s=>({...s,p:1-s.p})).concat([{v:4,l:0,p:0}]))===-1,"odd start ignored");syntheticControls++;
  for(let q=0;q<12;q++){
    need(advance(q,{v:8,l:1,p:0})===1,"fresh even start retained after any mismatch");
    need(advance(q,{v:8,l:0,p:0})===0,"wrong fresh inlet ignored");
    need(advance(q,{v:8,l:1,p:1})===0,"odd fresh start ignored");
    syntheticControls+=3;
  }
  need(V.slice(1).every(v=>v!==8),"unique initial coefficient");
  const longSuffixes=[];
  for(let q=6;q<=11;q++)longSuffixes.push(V.slice(q-5,q).join(","));
  need(new Set(longSuffixes).size===6,"six distinct long-prefix five-row suffixes");
  const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
  // Each actual parent has a hash-bound five-row suffix. After it, all surviving
  // short states are identical; at most one long state6..11 matches that suffix.
  const compat=base.map(f=>COL.map((_,c)=>{
    let mask=0;
    for(let initial=0;initial<12;initial++){
      let q=initial;
      for(const id of f.path){q=advance(q,token(id,c));if(q<0)break;}
      if(q>=0)mask|=1<<q;
    }
    need(pop(mask)>=1&&pop(mask)<=2,"actual parent suffix permits at most two counters");
    return mask;
  }));
  const unpack=code=>[code%12,Math.floor(code/12)%12,Math.floor(code/144)];
  const pack=q=>q[0]+12*q[1]+144*q[2];
  const nodes=[],adj=[],discovery=[],depth=[],seedIds=[],byKey=new Map();
  const copies=new Uint8Array(B);
  function intern(parentId,code,previous){
    need(isNat(parentId)&&parentId<B&&isNat(code)&&code<1728,"new product label bounds");
    const key=parentId*1728+code;
    if(byKey.has(key))return byKey.get(key);
    const q=unpack(code);
    for(let c=0;c<3;c++)need((compat[parentId][c]&(1<<q[c]))!==0,"actual five-row suffix compatibility");
    const id=nodes.length;
    need(id<LIMIT.nodes&&++copies[parentId]<=8,"tight product node bound");
    nodes.push([parentId,code]);adj.push([]);
    discovery.push(previous);depth.push(previous<0?0:depth[previous]+1);
    byKey.set(key,id);return id;
  }
  for(let i=0;i<B;i++){
    const q=[0,0,0];
    for(const id of base[i].path)for(let c=0;c<3;c++){
      q[c]=advance(q[c],token(id,c));need(q[c]>=0,"five-row seed cannot complete twelve rows");
    }
    seedIds.push(intern(i,pack(q),-1));
  }
  function context11(id){
    const extra=[];let a=id;
    for(let k=0;k<6&&discovery[a]>=0;k++){
      extra.push(base[nodes[a][0]].path[4]);a=discovery[a];
    }
    return base[nodes[a][0]].path.concat(extra.reverse());
  }
  const cuts=[];
  let evaluations=0,directChecks=0;
  for(let at=0;at<nodes.length;at++){
    if((at&127)===0)deadline();
    const [parentId,code]=nodes[at],current=unpack(code);
    for(const next of parentAdj[parentId]){
      need(++evaluations<=LIMIT.transitions,"tight product transition bound");
      const last=base[next].path[4],nq=[];let mask=0;
      for(let c=0;c<3;c++){nq[c]=advance(current[c],token(last,c));if(nq[c]<0)mask|=1<<c;}
      const context=context11(at);
      if(context.length===11){
        need(directMask(context.concat([last]))===mask,"DFA/direct twelve-row equivalence");directChecks++;
      }
      if(mask){
        need(context.length===11,"rejection has full real discovery history");
        cuts.push([at,next,mask,context.concat([last])]);
      }else adj[at].push(intern(next,pack(nq),at));
    }
  }
  const edgeCount=adj.reduce((n,xs)=>n+xs.length,0);
  need(evaluations===edgeCount+cuts.length,"complete new transition accounting");
  const oldCycle=saved.analysis.cycle;
  need(oldCycle&&oldCycle.length===12&&oldCycle.rows.length===12,"exact saved twelve-cycle");
  need(JSON.stringify(oldCycle.row_fields)===JSON.stringify(["node_id","ancestor_95053_id","parent_five_row_id","dense_base_id","original_base_id","p","w","z","x","b","low_z","low_x","old_eight_prefix_code","eight_sixteen_prefix_code"]),"saved literal row schema");
  const oldCycleIds=oldCycle.rows.map(r=>r[0]),oldCycleDense=oldCycle.rows.map(r=>r[3]);
  need(JSON.stringify(oldCycleIds)===JSON.stringify([2,756,1177,1957,2436,2570,540,837,1459,2069,2235,2738]),"saved literal complete parent IDs");
  need(JSON.stringify(oldCycleDense)===JSON.stringify([127,139,25,45,77,107,114,148,0,41,60,100]),"saved literal dense rows");
  for(let i=0;i<12;i++){
    const u=oldCycleIds[i],v=oldCycleIds[(i+1)%12],r=oldCycle.rows[i],d=oldCycleDense[i],a=parentNodes[u][0],s=rows[d];
    need(base[u].path[4]===d&&a===r[1]&&parentNodes[u][1]===r[13],"literal complete parent context");
    need(ancestorNodes[a][0]===r[2]&&ancestorNodes[a][1]===r[12],"literal complete ancestor context");
    need(JSON.stringify(r.slice(4,12))===JSON.stringify([original[d],s.p,s.w,s.z,s.x,s.b,lows[d][1],lows[d][2]]),"literal recorded coefficients and ports");
    need(parentAdj[u].includes(v),"literal true parent closing edge");
    for(let j=0;j<5;j++)need(base[u].path[j]===oldCycleDense[((i-4+j)%12+12)%12],"literal five-row wrap");
  }
  const literalMasks=oldCycleDense.map((_,i)=>directMask(Array.from({length:12},(_,j)=>oldCycleDense[(i+j)%12])));
  need(literalMasks[4]===1&&literalMasks.every((m,i)=>i===4||m===0),"literal exact even w-only twelve-row violation");
  const literalRotations=[];
  for(let rotation=0;rotation<12;rotation++){
    let q=unpack(nodes[seedIds[oldCycleIds[rotation]]][1]),rejected=null;
    const history=base[oldCycleIds[rotation]].path.slice();
    for(let step=1;step<=23;step++){
      const next=oldCycleIds[(rotation+step)%12],last=base[next].path[4];
      history.push(last);let mask=0;
      const nq=q.map((s,c)=>advance(s,token(last,c)));
      for(let c=0;c<3;c++)if(nq[c]<0)mask|=1<<c;
      if(mask){
        need(history.length>=12&&directMask(history.slice(-12))===mask,"rotated literal actual rejection window");
        rejected={rotation,appended_rows:step,mask,word:history.slice(-12)};break;
      }
      q=nq;
    }
    need(rejected!==null,"every rotation of the saved literal is rejected");
    literalRotations.push(rejected);
  }
  const uniformDense=U.map((v,p)=>rows.findIndex(r=>r.p===p&&r.w===v&&r.z===v&&r.x===v&&r.b===Math.floor(v/10)));
  need(uniformDense.every(i=>i>=0),"saved uniform reference labels");
  const uniformParent=saved.controls.uniform_reference_six_cycle_ids;
  need(JSON.stringify(uniformParent)===JSON.stringify([70,827,1445,2122,2417,2784]),"exact saved uniform parent cycle");
  const uniformProduct=[];
  for(let p=0;p<6;p++){
    const b=uniformParent[p];
    for(let j=0;j<5;j++)need(base[b].path[j]===uniformDense[(p+j)%6],"uniform actual parent history");
    need(nodes[seedIds[b]][1]===0,"uniform does not start low-one prefix");
    uniformProduct.push(seedIds[b]);
  }
  for(let p=0;p<6;p++)need(adj[uniformProduct[p]].includes(uniformProduct[(p+1)%6]),"uniform true closing edge retained");
  deadline();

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
      need(directMask(Array.from({length:12},(_,j)=>dense[(i+j)%length]))===0,"literal all twelve-row wrap windows");
    }
    need(ids.some(nonreference),"literal nonreference x");
    cycle={
      length, component_id:cid,
      row_fields:["product_id","parent_id","ancestor_95053_id","parent_five_row_id","dense_base_id","original_base_id","p","w","z","x","b","low_z","low_x","old_eight_prefix_code","eight_sixteen_prefix_code","twelve_prefix_code"],
      rows:ids.map(u=>{
        const d=endRow(u),r=rows[d];
        const parent=nodes[u][0],ancestor=parentNodes[parent][0],old=ancestorNodes[ancestor];
        return [u,parent,ancestor,old[0],d,original[d],r.p,r.w,r.z,r.x,r.b,lows[d][1],lows[d][2],old[1],parentNodes[parent][1],nodes[u][1]];
      }),
      all_saved_parent_edges:true, all_history_overlaps:true, all_clock_wraps:true,
      all_dfa_closing_edges:true, all_twelve_row_wrap_windows_checked:true,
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
  for(const n of copies){need(n>=1&&n<=8,"every full parent ID retained");copyHistogram[n]++;}
  need([input,savedSix,oldProduct,saved].every((x,i)=>JSON.stringify(x)===before[i]),"all four immutable inputs unchanged");
  const result={
    schema:"p196-saved-high-inlet-twelve-hidden-product-v1",
    status:"COMPUTATIONAL_ONLY_PENDING_LEAN",
    input_blob:"172a72e79e0ba8403dd8e8b13c1f73e9d8a5b84f",
    input_sha256:"97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df",
    label_source_blob:"642a5de5fa93045b2b7ec841391702f179562c58",
    label_source_sha256:"ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42",
    ancestor_product_blob:"95053b2b732ca1e1e63194c592cd219cb60876e6",
    ancestor_product_sha256:"aa92396e081131463ca1da537264f80e64d6e1c9f91a253be89945b4a9390f71",
    parent_blob:"66b0eab62d34aebbd4d4296920047318366f93cf",
    parent_sha256:"ef0e87962f7e723b88f1887aca0053eda10de61330ea2011ef36bb6cfb8fea93",
    predicate_preparation_source_blob:"f3eae5e8fb21761781c48be7a3a27c254cb32422",
    predicate_preparation_source_sha256:"9da0f07e52f8170a9c5298e6bfc89f4f7bd03eac536f1926c12001b2d366f7f0",
    mathematical_acceptance_binding:"A separate actual accepted-source/receipt/public-signature annotation is required before invocation; this preparation pin is not itself acceptance.",
    new_predicate:{
      observed_values:V,source_low_inlets:L,
      only_even_starts:true,terminal_low_inlet_free:true,
      columns:COL,actual_lows:["b","floor((w+b)/10)","floor((z+floor((w+b)/10))/10)"],
      prefix_code:"qw+12*qz+144*qx; each counter0..11 is after the current saved history's final row",
      unique_start_value:8,unique_start_inlet:1,
      rejection:"All twelve observed coefficients and the first eleven low inlets match; no terminal inlet condition."
    },
    parent_nodes:B,parent_arrows:5458,
    product_nodes:count,candidate_product_transitions:evaluations,
    rejected_product_transitions:cuts.length,remaining_product_transitions:edgeCount,
    rejected_transitions_by_column:cutCounts,product_copies_per_parent_histogram:copyHistogram,
    graph:{
      node_fields:["parent_id","twelve_prefix_code"],nodes,adjacency:adj,
      parent_node_fields:saved.graph.node_fields.slice(),
      parent_node_payloads:parentNodes.map(q=>q.slice()),
      ancestor_node_fields:oldProduct.graph.node_fields.slice(),
      ancestor_node_payloads:ancestorNodes.map(q=>q.slice()),
      seed_product_ids_in_parent_order:seedIds,first_discovery_parent:discovery,
      every_parent_id_preserved:true,all_parent_payloads_preserved:true,
      every_edge_projects_to_exact_retained_parent_edge:true,
      all_inherited_contexts_and_masks_retained:true,
      rejected_fields:["source_product_id","target_parent_id","column_mask","dense_twelve_row_word"],
      rejected:cuts
    },
    analysis:{
      component_count:members.length,component_ids:Array.from(component),component_summaries:summaries,
      cyclic_component_count:cyclicSummaries.length,
      nonreference_x_cyclic_component_count:nonrefComponents.length,
      cycle,rank,
      nonreference_definition:"Current x differs from the six-phase uniform right boundary.",
      domain:"Only this newly constructed finite product of the exact saved HighInlet graph.",
      original_SCC_repeated:false
    },
    controls:{
      synthetic_token_checks:syntheticControls,proper_prefixes_checked:12,
      all_nineteen_final_values_and_both_inlets_checked:true,
      all_eleven_source_value_and_inlet_perturbations_checked:true,
      odd_starts_ignored:true,all_twelve_restart_states_checked:true,
      long_prefix_five_row_suffixes_distinct:true,
      actual_parent_five_row_projection_checked:true,
      at_most_two_counters_per_column_checked:true,
      old_twelve_cycle_first_window_masks:literalMasks,
      old_twelve_cycle_all_rotations_rejected:literalRotations,
      uniform_reference_six_cycle_parent_ids:uniformParent,
      uniform_reference_six_cycle_product_ids:uniformProduct,
      all_uniform_closing_edges_retained:true,
      direct_twelve_row_checks_on_real_discovery_paths:directChecks,
      all_four_inputs_unchanged:true
    },
    coordinate_scope:{
      observed_columns:"w at K, z at K+1, x at K+2",
      theorem_parameter_c:["K+1","K+2","K+3"],
      common_sufficient_width:"K+5<M",
      common_sufficient_new_origin_margin:"origin(u)+6<=K throughout the twelve observed rows",
      exact_theorem_origin_margin:"origin(u)+7<=c for t<=u<=t+11",
      exact_theorem_time_margin:"t+11<=T; only rows0..10 are sources for this theorem",
      inherited_time_only:"T=t+12 supplies an extra final source bound if required elsewhere; it supplies no parent-domain or origin premise.",
      separate_parent_premises:"Original saved-graph membership, uniform boundary, actual coordinate mapping, and every inherited width/origin/time premise remain separate.",
      final_inlet_restricted:false,hidden_period_assumed:false,
      all_time_fixed_absolute_column_validity_claimed:false,
      physical_converse_or_complete_First228_coverage_claimed:false
    },
    resources:{declared_limits:LIMIT,measured_nodes:count,measured_transitions:evaluations,
      maximum_discovery_depth:depth.reduce((a,b)=>Math.max(a,b),0),memory_measured:false},
    execution:{
      intended_engine:"functions.exec V8",external_one_shot_guard_required:true,
      old_base_graph_regenerated:false,old_history_graph_regenerated:false,
      old_support_solver_repeated:false,old_SCC_query_repeated:false,
      independent_hidden_support_search:false,separate_candidate_query:false,
      compiler_or_checker_run:false
    },
    scope:"Exact forbidden-word product only. Counts/SCC/rank remain computational unless separately formalized. No physical realization or graph-completeness converse.",
    elapsed_ms:Date.now()-started,lean_verified:false,physical_realization_claimed:false,P196_decided:false
  };
  const encoded=JSON.stringify(result);
  need(/^[\x00-\x7f]*$/.test(encoded),"ASCII result size accounting");
  need(encoded.length<=LIMIT.jsonCharacters,"result size bound");deadline();return result;
}
