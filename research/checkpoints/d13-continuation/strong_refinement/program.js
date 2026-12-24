function refineSavedStrongHistory(input, saved) {
  "use strict";
  const started=Date.now(),N=159,U=[2,4,8,16,14,10];
  const need=(p,m)=>{if(!p)throw Error(m);};
  need(input.node_count===159&&input.edge_count===421&&input.base_graph_regenerated===false,"frozen SCC input");
  need(JSON.stringify(input.clock)===JSON.stringify(U),"clock");
  need(saved.schema==="p196-saved-history-no-seed-mask-v1","saved strongest parent");
  need(saved.input_sha256==="97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df","input identity");
  const G=saved.graph;
  need(G.codes.length===2314&&G.outer_adjacency.length===2314&&new Set(G.codes).size===2314,"original history IDs");
  need(G.outer_adjacency.reduce((s,a)=>s+a.length,0)===4758,"strongest saved arrow count");
  const code=(a,b,c,d)=>((a*N+b)*N+c)*N+d;
  const decode=n=>{const d=n%N;n=Math.floor(n/N);const c=n%N;n=Math.floor(n/N);const b=n%N;return[Math.floor(n/N),b,c,d];};
  const columns=["w","z","x"],R=input.rows,A=input.adjacency;
  function turns(a,b,c){
    return !(10<=a&&a<=14&&b===2*(a-10)&&c<2*(a-10)+1)&&
      !(4<=a&&a<=8&&b===2*a+2&&c>2*a+1);
  }
  function five(a,b,c,d,e){
    return !(a<=1&&b===2*a+2&&c===2*a+2&&d===4*a+4&&e<4*a+5);
  }
  function evenInterval(a,b,c,d,r0,r1){
    return !(a===9&&5<=b&&b<=8&&c===2*b+1&&r0<=8&&10<=r1&&d<4*b-17);
  }
  function smallJump(a,b,c,d,r1){
    return !(a<=3&&b===a+10&&c===2*a+1&&r1<=8&&d!==2*a+1);
  }
  const right=(row,k)=>k<2?row[columns[k+1]]:U[row.p];
  function accepted(path){
    for(let j=0;j<path.length;j++){
      const r=R[path[j]],p=r.p;
      for(let k=0;k<3;k++){
        const v=q=>R[path[j+q]][columns[k]];
        if(p%2===1){
          if(j+2<path.length&&!turns(v(0),v(1),v(2)))return false;
          if(j+4<path.length&&!five(v(0),v(1),v(2),v(3),v(4)))return false;
        }else if(j+3<path.length){
          const r0=right(r,k),r1=right(R[path[j+1]],k);
          if(!evenInterval(v(0),v(1),v(2),v(3),r0,r1)||
             !smallJump(v(0),v(1),v(2),v(3),r1))return false;
        }
      }
    }
    return true;
  }
  function outer(path){
    if(R[path[0]].p%2===1)return true;
    return columns.every(k=>!(R[path[0]][k]===4&&R[path[1]][k]===6&&
      R[path[2]][k]===14&&R[path[3]][k]===10&&R[path[4]][k]>1));
  }

  const state={codes:G.codes};
  need(R.every(r=>[r.w,r.z,r.x].every(x=>Number.isInteger(x)&&0<=x&&x<=18)&&
    Number.isInteger(r.b)&&0<=r.b&&r.b<=1&&Number.isInteger(r.p)&&0<=r.p&&r.p<6),"saved coefficient/inlet bounds");
  function carryRow(r){
    const lowW=r.b,lowZ=Math.floor((r.w+lowW)/10),lowX=Math.floor((r.z+lowZ)/10);
    const highX=Math.floor((r.x+Math.floor(U[r.p]/10))/10);
    const highZ=Math.floor((r.z+highX)/10),highW=Math.floor((r.w+highZ)/10);
    return {w:{low:lowW,high:highW},z:{low:lowZ,high:highZ},x:{low:lowX,high:highX}};
  }
  const carries=R.map(carryRow);
  function noNineSeed(i,j){
    if(R[i].p%2!==0)return true;
    return columns.every(k=>!(R[i][k]===9&&R[j][k]===9&&
      carries[i][k].low===1&&carries[j][k].low===1&&
      carries[i][k].high===0&&carries[j][k].high===1));
  }
  function newViolations(path){
    const result=[];
    for(let offset=0;offset+2<path.length;offset++){
      if(R[path[offset]].p%2!==0)continue;
      for(let k=0;k<3;k++){
        const column=columns[k],value=j=>R[path[offset+j]][column];
        const low=j=>carries[path[offset+j]][column].low;
        const a=value(0),b=value(1),y=value(2),rightMiddle=right(R[path[offset+1]],k);
        if(b===a+10&&y===2*a+1&&rightMiddle<=8){
          need(a<=8,"actual middle coefficient bound");
          result.push({kind:"EvenSmallJumpSeed",offset,column,values:[a,b,y],right_middle:rightMiddle});
        }
        const lows=[low(0),low(1),low(2)];
        if(a<=8&&b<=8&&lows.every(x=>x===0)){
          if(b<a||b>a+4){
            result.push({kind:"EvenZeroInletEnvelope.hidden_growth",offset,column,
              values:[a,b,y],low_inlets:lows,required_jump_bounds:[a,a+4]});
          }else if(offset+3<path.length&&y>=10){
            const n=value(3),difference=b-a;
            const wrap=y-10,lower=y-9+2*difference;
            if(n!==wrap&&n<lower)
              result.push({kind:"EvenZeroInletEnvelope.output",offset,column,
                values:[a,b,y,n],low_inlets:lows,allowed_exact_wrap:wrap,allowed_lower_bound:lower});
          }
        }
      }
    }
    return result;
  }
  const matches=G.codes.map((n,i)=>({history_id:i,violations:newViolations(decode(n))}))
    .filter(x=>x.violations.length>0);
  const removed=new Set(matches.map(x=>x.history_id));
  const adjacency=G.outer_adjacency.map((a,i)=>a.filter(j=>!removed.has(i)&&!removed.has(j)));
  function literalCycle(historyIds,adj,requireOuter){
    need(historyIds.length>0&&historyIds.length%6===0,"cycle phase length");
    const offset=historyIds.findIndex(i=>R[decode(state.codes[i])[0]].p===0);
    need(offset>=0,"cycle phase zero");
    historyIds=historyIds.slice(offset).concat(historyIds.slice(0,offset));
    const ids=historyIds.map(i=>decode(state.codes[i])[0]),L=ids.length;
    const rows=[];
    for(let j=0;j<L;j++){
      const h=decode(state.codes[historyIds[j]]),hn=decode(state.codes[historyIds[(j+1)%L]]);
      need(adj[historyIds[j]].includes(historyIds[(j+1)%L]),"cycle history edge");
      need(h.slice(1).every((v,k)=>v===hn[k]),"history overlap");
      need(h.every((v,k)=>v===ids[(j+k)%L]),"literal cyclic history");
      const path=Array.from({length:5},(_,k)=>ids[(j+k)%L]);
      need(accepted(path)&&(!requireOuter||outer(path))&&noNineSeed(path[0],path[1])&&newViolations(path).length===0,"literal strengthened filter wrap");
      const r=R[ids[j]],n=R[ids[(j+1)%L]],even=r.p%2===0,u=U[r.p];
      need(n.p===(r.p+1)%6&&A[ids[j]].includes(ids[(j+1)%L]),"saved literal edge");
      const az=Math.floor((r.w+r.b)/10),ax=Math.floor((r.z+az)/10);
      const hx=Math.floor((r.x+Math.floor(u/10))/10),hz=Math.floor((r.z+hx)/10);
      const hw=Math.floor((r.w+hz)/10),lw=(r.w+r.b)%10;
      const table=input.boundary_digit_witnesses[r.b+","+hw];
      need(Array.isArray(table)&&table.length===10,"saved boundary table");
      const witness=even?table.find(q=>q.d===n.w-lw):table[0];
      need(witness&&Math.floor((witness.v+witness.inlet)/10)===r.b,"literal inlet");
      need(witness.d===(witness.v+hw)%10,"literal boundary digit");
      const nw=lw+(even?witness.d:(r.w+hz)%10);
      const nz=(r.z+az)%10+(even?(r.w+hz)%10:(r.z+hx)%10);
      const nx=(r.x+ax)%10+(even?(r.z+hx)%10:(r.x+Math.floor(u/10))%10);
      const known=(u+Math.floor((r.x+ax)/10))%10+
        (even?(r.x+Math.floor(u/10))%10:(u+Math.floor(u/10))%10);
      need(n.w===nw&&n.z===nz&&n.x===nx&&known===U[n.p],"literal Step equations");
      rows.push({...r,v:witness.v,inlet:witness.inlet,even_boundary_digit:even?witness.d:null,
        dense_base_id:ids[j],original_base_id:input.original_ids[ids[j]],history_id:historyIds[j]});
    }
    const nonreference=rows.flatMap((r,j)=>r.x!==U[r.p]?[j]:[]);
    need(nonreference.length>0,"literal nonreference");
    return {length:L,rows,nonreference_indices:nonreference,
      all_saved_edges:true,all_history_overlaps:true,all_wrap_windows:true,
      all_three_retained_column_filters:true,outer_filter_included:requireOuter,
      fourth_column_is_edge_local:true,physical_realization_claimed:false};
  }
  function analyze(adj,requireOuter){
    const n=state.codes.length,reverse=Array.from({length:n},()=>[]);
    for(let i=0;i<n;i++)for(const j of adj[i])reverse[j].push(i);
    const seen=new Uint8Array(n),order=[];
    for(let start=0;start<n;start++)if(!seen[start]){
      seen[start]=1;const stack=[start],indices=[0];
      while(stack.length){
        const top=stack.length-1,i=stack[top],k=indices[top];
        if(k<adj[i].length){
          const j=adj[i][k];indices[top]++;
          if(!seen[j]){seen[j]=1;stack.push(j);indices.push(0);}
        }else{order.push(i);stack.pop();indices.pop();}
      }
    }
    need(order.length===n,"DFS completeness");
    const cid=new Int32Array(n);cid.fill(-1);const components=[];
    for(let k=order.length-1;k>=0;k--){
      const start=order[k];if(cid[start]!==-1)continue;
      const c=components.length,members=[],stack=[start];cid[start]=c;
      while(stack.length){
        const i=stack.pop();members.push(i);
        for(const j of reverse[i])if(cid[j]===-1){cid[j]=c;stack.push(j);}
      }
      members.sort((a,b)=>a-b);components.push(members);
    }
    const nonreference=i=>{const r=R[decode(state.codes[i])[0]];return r.x!==U[r.p];};
    const summaries=components.map((members,c)=>({id:c,nodes:members.length,
      cyclic:members.length>1||adj[members[0]].includes(members[0]),
      nonreference_nodes:members.filter(nonreference).length,min_history_id:members[0]}));
    const candidates=summaries.filter(s=>s.cyclic&&s.nonreference_nodes>0)
      .sort((a,b)=>a.nodes-b.nodes||a.min_history_id-b.min_history_id);
    let cycle=null,rank=null;
    if(candidates.length){
      const c=candidates[0].id,start=components[c].find(nonreference);
      const first=adj[start].find(j=>cid[j]===c);need(first!==undefined,"cyclic outgoing");
      const previous=new Int32Array(n);previous.fill(-2);previous[first]=-1;
      const queue=[first];
      for(let head=0;head<queue.length&&previous[start]===-2;head++){
        const i=queue[head];
        for(const j of adj[i])if(cid[j]===c&&previous[j]===-2){previous[j]=i;queue.push(j);}
      }
      need(previous[start]!==-2,"SCC return path");
      const path=[];for(let j=start;j!==-1;j=previous[j])path.push(j);path.reverse();
      cycle=literalCycle([start,...path.slice(0,-1)],adj,requireOuter);
    }else{
      const m=components.length,out=Array.from({length:m},()=>new Set()),pred=Array.from({length:m},()=>[]);
      for(let i=0;i<n;i++)for(const j of adj[i])if(cid[i]!==cid[j])out[cid[i]].add(cid[j]);
      const degree=out.map(s=>s.size),height=Array(m).fill(0),queue=[];
      for(let c=0;c<m;c++){for(const d of out[c])pred[d].push(c);if(degree[c]===0)queue.push(c);}
      for(let head=0;head<queue.length;head++){
        const d=queue[head];
        for(const c of pred[d]){height[c]=Math.max(height[c],height[d]+1);if(--degree[c]===0)queue.push(c);}
      }
      need(queue.length===m,"component DAG");
      const values=Array.from(cid,c=>height[c]);
      let weak=0,strict=0;
      for(let i=0;i<n;i++)for(const j of adj[i]){
        need(values[i]>=values[j],"rank monotonicity");weak++;
        if(nonreference(i)){need(values[i]>values[j],"nonreference rank drop");strict++;}
      }
      rank={status:"COMPUTATIONAL_RANK_PENDING_LEAN",values,component_heights:height,
        all_edges_nonincreasing:weak,nonreference_source_edges_strict:strict,
        maximum:values.length?Math.max(...values):0,lean_verified:false};
    }
    return {status:cycle?"COMPUTED_NONREFERENCE_CYCLE_LEAN_PENDING":"COMPUTED_NO_NONREFERENCE_RECURRENT_COMPONENT_LEAN_PENDING",
      history_nodes:n,history_edges:adj.reduce((s,a)=>s+a.length,0),component_count:components.length,
      cyclic_components:summaries.filter(s=>s.cyclic),nonreference_cyclic_component_count:candidates.length,
      component_ids:Array.from(cid),cycle,rank,outer_filter_included:requireOuter};
  }


  const analysis=analyze(adjacency,true);
  const positions=new Map(G.codes.map((n,i)=>[n,i]));
  const reference=U.map((u,p)=>R.findIndex(r=>r.p===p&&r.w===u&&r.z===u&&r.x===u&&r.b===Math.floor(u/10)));
  need(reference.every(i=>i>=0),"reference rows");
  const referenceHistories=reference.map((_,j)=>positions.get(code(...Array.from({length:4},(_,k)=>reference[(j+k)%6]))));
  for(let j=0;j<6;j++){const i=referenceHistories[j],k=referenceHistories[(j+1)%6];
    need(i!==undefined&&k!==undefined&&adjacency[i].includes(k),"reference cycle preserved");}
  const old=saved.base_plus_outer_plus_no_seed.cycle;
  need(old&&old.length===12,"exact saved candidate");
  const oldIds=old.rows.map(r=>r.dense_base_id),oldViolations=[];
  for(let j=0;j<12;j++){
    const path=Array.from({length:4},(_,k)=>oldIds[(j+k)%12]);
    for(const v of newViolations(path))if(v.offset===0)oldViolations.push({row:j,...v});
  }
  need(oldViolations.length===1&&oldViolations[0].row===2&&
    oldViolations[0].column==="w"&&oldViolations[0].kind==="EvenZeroInletEnvelope.output","same candidate control");
  const oldIncident=new Set();
  G.outer_adjacency.forEach((a,i)=>{if(a.length)oldIncident.add(i);for(const j of a)oldIncident.add(j);});
  return {schema:"p196-saved-strong-history-refinement-v1",status:"COMPUTATIONAL_ONLY_PENDING_LEAN",
    parent_blob:"5f662d1af87d5bf49e810f11bb7dc92cf8a17af9",
    parent_sha256:"00a588fc1abe7357f9f2189713eeb8e270ca689ea43084bc38854b1e8c48e37a",
    input_sha256:saved.input_sha256,original_history_nodes:2314,original_history_edges:4758,
    new_predicates:["EvenSmallJumpSeed","EvenZeroInletEnvelope.hidden_growth","EvenZeroInletEnvelope.output"],
    matched_histories:matches,removed_history_count:removed.size,
    removed_old_incident_history_count:matches.filter(x=>oldIncident.has(x.history_id)).length,
    kept_history_id_count:2314-removed.size,analysis,
    graph:{codes:G.codes,adjacency},original_history_ids_preserved:true,
    controls:{uniform_reference_six_cycle_retained:true,same_twelve_candidate:oldViolations},
    coordinate_scope:"w,z,x are fixed adjacent absolute columns; right neighbors z,x,uniform; actual low inlets b,(w+b)/10,(z+(w+b)/10)/10",
    physical_scope:"Necessary only under genuine original First228 plus the exact source/target interior and width premises of the invoked endpoints. No realization is inferred.",
    third_row_source_caveat:"hidden_growth needs source bounds at the third row. All-time First228 supplies an enlarged horizon; this cut must not be applied to an arbitrary finite terminal target without those bounds.",
    base_graph_regenerated:false,history_construction_repeated:false,
    execution:"Pure V8 mask over saved2314 histories and4758 arrows; no state/path census",
    elapsed_ms:Date.now()-started,compiler:false,lean_verified:false,p196:"UNDECIDED"};
}
