/* Finite continuation of the saved 1000-target P196 query. */
function noOverflowPred(p,x,y){
 if(p.length===0)return [[]];
 const out=[];
 for(let a=0;a<19;a++)for(let z=0;z<2;z++){
  if(Math.floor((a+z)/10)===y && p[0]===(a+x)%10+(a+z)%10){
   for(const t of noOverflowPred(p.slice(1),Math.floor((a+x)/10),z))out.push([a,...t]);
  }
 }
 return out;
}
function overflowTailPred(p,prev,x,y){
 if(p.length===0)return [0,1].some(z=>Math.floor((prev+z)/10)===y)?[[]]:[];
 const out=[];
 for(let a=0;a<19;a++)for(let z=0;z<2;z++){
  if(Math.floor((prev+z)/10)===y && p[0]===(a+x)%10+(prev+z)%10){
   for(const t of overflowTailPred(p.slice(1),a,Math.floor((a+x)/10),z))out.push([a,...t]);
  }
 }
 return out;
}
function predecessors(p){
 const noGrowth=noOverflowPred(p,0,0).filter(s=>s[0]>0);
 let growth=[];
 if(p.length>0 && p[0]>0 && p[0]<=10){
  const a=p[0]<=9?p[0]+9:9;
  growth=overflowTailPred(p.slice(1),a,Math.floor(a/10),1).map(t=>[a,...t]);
 }
 return {noGrowth,growth};
}

function continueSavedQuery(saved) {
  const spec = {
    root:[10,17,1],
    stop_seed:[7,18,7],
    universe:{outer_min:1,outer_max:18,inner_min:0,inner_max:18,cardinality:6498},
    max_distinct_target_evaluations:6498,
    source_commit:"b0eb9317bad27bc4736e7201840eb21cb7fd3e7d",
    source_path:"lean/P196/Agent104P620Witness/PrefixInverse.lean",
    start_processed:1000,
    start_discovered:1347,
    start_remaining:347,
    rule:"Reuse every cached target and depth. Evaluate each queued/new target once. Stop at first discovery of [7,18,7], or complete the finite predecessor closure."
  };
  const key = p => p.join(",");
  const inside = p => Array.isArray(p) && p.length===3 &&
    Number.isInteger(p[0]) && 1<=p[0] && p[0]<=18 &&
    Number.isInteger(p[1]) && 0<=p[1] && p[1]<=18 &&
    Number.isInteger(p[2]) && 0<=p[2] && p[2]<=18;
  const assert = (b,m) => {if(!b) throw new Error(m);};
  const rootKey=key(spec.root), seedKey=key(spec.stop_seed);
  assert(key(saved.query.root)===rootKey,"Unexpected root");
  assert(saved.query.source_commit===spec.source_commit,"Unexpected source commit");
  assert(saved.query.source_path===spec.source_path,"Unexpected source predicate");
  assert(saved.processed===1000 && saved.discovered===1347 &&
    saved.remaining.length===347,"Unexpected checkpoint counters");
  const oldKeys=Object.keys(saved.nodes);
  assert(oldKeys.length===1000 && Object.keys(saved.depths).length===1347,
    "Unexpected checkpoint map cardinalities");
  const nodes={...saved.nodes}, depths={...saved.depths}, parents={};
  const queue=saved.remaining.map(p=>p.slice());
  for(const k of Object.keys(depths)) assert(inside(k.split(",").map(Number)),"Out-of-universe saved node");
  assert(depths[rootKey]===0,"Unexpected root depth");
  const queued=new Set();
  for(const p of queue) {
    const k=key(p);
    assert(inside(p) && depths[k]!==undefined && nodes[k]===undefined,
      "Saved queue is inconsistent");
    assert(!queued.has(k),"Duplicate saved queued target");
    queued.add(k);
  }
  for(const target of oldKeys) {
    for(const branch of ["noGrowth","growth"]) {
      for(const p of nodes[target][branch]) {
        const source=key(p);
        assert(inside(p) && depths[source]!==undefined,"Invalid saved edge endpoint");
        if(source!==rootKey && parents[source]===undefined &&
            depths[source]===depths[target]+1) {
          parents[source]={target,branch};
        }
      }
    }
  }
  for(const k of Object.keys(depths)) {
    assert(k===rootKey || parents[k]!==undefined,"Missing saved BFS parent");
  }
  const oldDepths={...depths}, evaluatedNew=[];
  let cursor=0, found=depths[seedKey]!==undefined, pendingExpansion=null;
  search:
  while(!found && cursor<queue.length) {
    assert(Object.keys(nodes).length<spec.max_distinct_target_evaluations,
      "Finite universe evaluation bound reached with unresolved queue");
    const p=queue[cursor++], target=key(p);
    assert(nodes[target]===undefined,"Refusing to recompute an evaluated target");
    const row=predecessors(p);
    nodes[target]=row;
    evaluatedNew.push(target);
    const edges=[
      ...row.noGrowth.map(source=>({source,branch:"noGrowth"})),
      ...row.growth.map(source=>({source,branch:"growth"}))
    ];
    for(let i=0;i<edges.length;i++) {
      const e=edges[i], source=key(e.source);
      assert(inside(e.source),"Computed source outside the declared finite universe");
      if(depths[source]===undefined) {
        depths[source]=depths[target]+1;
        parents[source]={target,branch:e.branch};
        queue.push(e.source.slice());
        assert(Object.keys(depths).length<=spec.universe.cardinality,
          "Declared universe cardinality exceeded");
      }
      if(source===seedKey) {
        found=true;
        if(i+1<edges.length) {
          pendingExpansion={target,next_edge_index:i+1,
            unexpanded_edges:edges.slice(i+1)};
        }
        break search;
      }
    }
  }
  assert(oldKeys.every(k=>JSON.stringify(nodes[k])===JSON.stringify(saved.nodes[k])),
    "Cached rows changed");
  assert(Object.keys(oldDepths).every(k=>depths[k]===oldDepths[k]),
    "Cached depths changed");
  const edgePath=[];
  if(found) {
    let source=seedKey;
    while(source!==rootKey) {
      const parent=parents[source];
      assert(parent!==undefined,"Missing certificate parent");
      assert(depths[source]===depths[parent.target]+1,"Parent depth mismatch");
      assert(nodes[parent.target][parent.branch].some(p=>key(p)===source),
        "Certificate edge missing from its cached row");
      edgePath.push({target:parent.target.split(",").map(Number),
        source:source.split(",").map(Number),
        branch:parent.branch,
        cached_in_original:saved.nodes[parent.target]!==undefined});
      source=parent.target;
    }
    edgePath.reverse();
  }
  const complete=!found && cursor===queue.length && pendingExpansion===null;
  assert(found || complete,"Continuation ended without its declared stopping condition");
  return {
    query:spec,
    predecessor_port:"Exact unchanged function text from inverse3.js",
    prior_query:saved.query,
    status:found?"seed_reached":"predecessor_closure_complete",
    processed:Object.keys(nodes).length,
    evaluated_new:evaluatedNew,
    discovered:Object.keys(depths).length,
    complete,
    nodes,depths,parents,
    remaining:queue.slice(cursor),
    pending_expansion:pendingExpansion,
    seed_depth:found?depths[seedKey]:null,
    backward_abstract_path:found?[spec.root,...edgePath.map(e=>e.source)]:null,
    path_edges:found?edgePath:null,
    provenance_audit:{
      cached_targets_reused:oldKeys.length,
      saved_depths_reused:Object.keys(oldDepths).length,
      initial_queue_reused:saved.remaining.length,
      prior_target_reevaluations:0,
      cached_rows_unchanged:true,
      cached_depths_unchanged:true,
      path_edges_checked_only_against_cached_memberships:true
    },
    interpretation:found?
      "The existing three-column predecessor abstraction reaches the actual196 initial pair prefix. This is an abstract path only; it does not assert a common complete word, an ordinary reverse-and-add trajectory, or reachability from 196.":
      "The bounded predecessor closure completed without the initial pair prefix. This remains computed evidence until an existing Lean closed-prefix certificate is instantiated and compiled."
  };
}

export { continueSavedQuery };
