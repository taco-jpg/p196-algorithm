function refineSavedHistoryBySixRowSupport(input,saved){
  "use strict";
  const started=Date.now(),N=159,U=[2,4,8,16,14,10];
  const need=(p,m)=>{if(!p)throw Error(m);};
  need(input.node_count===159&&input.edge_count===421&&input.base_graph_regenerated===false,"exact saved SCC input");
  need(JSON.stringify(input.clock)===JSON.stringify(U),"true clock");
  need(saved.schema==="p196-saved-history-predecessor-support-v1","exact four-row support parent");
  need(saved.input_sha256==="97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df","input binding");
  const G=saved.graph;
  need(G.codes.length===2314&&G.adjacency.length===2314&&new Set(G.codes).size===2314,"original four-row IDs");
  need(G.adjacency.reduce((n,a)=>n+a.length,0)===2911,"saved surviving arrows");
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
  function previousViolations(path){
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
  function priorTupleSatisfies(p,q){
    const [a0,a1,a2,a3,l0,l1,l2,h0,h1,h2]=p;
    const [v0,k0,v1,k1,v2,k2]=q;
    return [v0,v1,v2].every(v=>Number.isInteger(v)&&0<=v&&v<19)&&
      [k0,k1,k2].every(k=>Number.isInteger(k)&&0<=k&&k<2)&&
      l0===Math.floor((v0+k0)/10)&&l1===Math.floor((v1+k1)/10)&&
      l2===Math.floor((v2+k2)/10)&&
      a1===(a0+l0)%10+(v0+h0)%10&&
      a3===(a2+l2)%10+(v2+h2)%10&&
      (v0+k0)%10<=v1&&v1<=(v0+k0)%10+9&&
      v2===(v1+k1)%10+(v1+h1)%10;
  }
  const priorSupportMemo=new Map();
  for(const q of saved.support_checks){
    const key=q.parameters.join(",");
    need(!priorSupportMemo.has(key),"unique prior support case");
    if(q.witness!==null)need(priorTupleSatisfies(q.parameters,q.witness),"saved prior support witness");
    priorSupportMemo.set(key,q.witness);
  }
  need(priorSupportMemo.size===894,"all prior support cases retained");
  function priorSupport(p){
    const key=p.join(",");
    need(priorSupportMemo.has(key),"literal uses saved prior support case");
    return priorSupportMemo.get(key);
  }
  function priorPorts(path,offset,k){
    const column=columns[k],ids=path.slice(offset,offset+4);
    need(ids.length===4,"four observed rows");
    return [...ids.map(i=>R[i][column]),
      ...ids.slice(0,3).map(i=>carries[i][column].low),
      ...ids.slice(0,3).map(i=>carries[i][column].high)];
  }
  function priorViolations(path){
    const result=[];
    for(let offset=0;offset+3<path.length;offset++){
      if(R[path[offset]].p%2!==0)continue;
      for(let k=0;k<3;k++){
        const p=priorPorts(path,offset,k),q=priorSupport(p);
        if(k>0){
          const hidden=columns[k-1],actual=[];
          for(let j=0;j<3;j++){
            const i=path[offset+j];
            actual.push(R[i][hidden],carries[i][hidden].low);
          }
          need(priorTupleSatisfies(p,actual),"retained adjacent-column support control");
          need(q!==null,"represented hidden column cannot be unsupported");
        }
        if(q===null)result.push({kind:"SharedPredecessorWindow.Unsupported",
          offset,column:columns[k],parameters:p});
      }
    }
    return result;
  }
  const sixMemo=new Map();
  function sixTupleSatisfies(p,q){
    const a=p.slice(0,6),l=p.slice(6,11),h=p.slice(11,16);
    const v=[q[0],q[2],q[4],q[6],q[8]],k=[q[1],q[3],q[5],q[7],q[9]];
    if(p.length!==16||q.length!==10||!v.every(x=>Number.isInteger(x)&&0<=x&&x<19)||
      !k.every(x=>Number.isInteger(x)&&0<=x&&x<2))return false;
    for(let i=0;i<5;i++)if(l[i]!==Math.floor((v[i]+k[i])/10))return false;
    for(const i of [0,2,4])if(a[i+1]!==(a[i]+l[i])%10+(v[i]+h[i])%10)return false;
    for(const i of [0,2]){
      const low=(v[i]+k[i])%10;
      if(v[i+1]<low||v[i+1]>low+9)return false;
    }
    for(const i of [1,3])if(v[i+1]!==(v[i]+k[i])%10+(v[i]+h[i])%10)return false;
    return turns(v[1],v[2],v[3]);
  }
  function sixSupport(p){
    need(p.length===16&&p.every(Number.isInteger)&&
      p.slice(0,6).every(x=>0<=x&&x<=18)&&p.slice(6).every(x=>0<=x&&x<=1),"actual sixteen Nat ports");
    const key=p.join(",");
    if(sixMemo.has(key))return sixMemo.get(key);
    const a=p.slice(0,6),l=p.slice(6,11),h=p.slice(11,16);
    for(let v0=0;v0<19;v0++)for(let k0=0;k0<2;k0++){
      if(l[0]!==Math.floor((v0+k0)/10)||a[1]!==(a[0]+l[0])%10+(v0+h[0])%10)continue;
      const r0=(v0+k0)%10;
      for(let v1=r0;v1<19&&v1<=r0+9;v1++)for(let k1=0;k1<2;k1++){
        if(l[1]!==Math.floor((v1+k1)/10))continue;
        const v2=(v1+k1)%10+(v1+h[1])%10;
        if(v2<0||v2>=19)continue;
        for(let k2=0;k2<2;k2++){
          if(l[2]!==Math.floor((v2+k2)/10)||a[3]!==(a[2]+l[2])%10+(v2+h[2])%10)continue;
          const r2=(v2+k2)%10;
          for(let v3=r2;v3<19&&v3<=r2+9;v3++){
            if(!turns(v1,v2,v3))continue;
            for(let k3=0;k3<2;k3++){
              if(l[3]!==Math.floor((v3+k3)/10))continue;
              const v4=(v3+k3)%10+(v3+h[3])%10;
              if(v4<0||v4>=19)continue;
              for(let k4=0;k4<2;k4++){
                if(l[4]!==Math.floor((v4+k4)/10)||a[5]!==(a[4]+l[4])%10+(v4+h[4])%10)continue;
                const q=[v0,k0,v1,k1,v2,k2,v3,k3,v4,k4];
                need(sixTupleSatisfies(p,q),"returned six-row support witness");
                sixMemo.set(key,q);return q;
              }
            }
          }
        }
      }
    }
    sixMemo.set(key,null);return null;
  }
  function sixPorts(path,k){
    need(path.length===6,"six observed rows");
    const column=columns[k];
    return [...path.map(i=>R[i][column]),
      ...path.slice(0,5).map(i=>carries[i][column].low),
      ...path.slice(0,5).map(i=>carries[i][column].high)];
  }
  function sixViolations(path){
    const out=[];
    if(R[path[0]].p%2!==0)return out;
    for(let k=0;k<3;k++){
      const p=sixPorts(path,k),q=sixSupport(p);
      if(k>0){
        const hidden=columns[k-1],actual=[];
        for(let j=0;j<5;j++)actual.push(R[path[j]][hidden],carries[path[j]][hidden].low);
        need(sixTupleSatisfies(p,actual),"actual retained z/x six-row support");
        need(q!==null,"retained actual hidden witness must be found");
      }
      if(q===null)out.push({column:columns[k],parameters:p});
    }
    return out;
  }
  // Every new five-row state is one existing surviving arrow, with its IDs retained.
  const nodes=[],byOldSource=Array.from({length:G.codes.length},()=>[]),edgeIndex=new Map();
  for(let i=0;i<G.adjacency.length;i++)for(const j of G.adjacency[i]){
    const key=i+","+j;need(!edgeIndex.has(key),"unique saved arrow");
    const a=decode(G.codes[i]),b=decode(G.codes[j]);
    need(a.slice(1).every((x,k)=>x===b[k]),"saved four-row overlap");
    const id=nodes.length,path=a.concat(b[3]);
    nodes.push({old_source_history_id:i,old_target_history_id:j,path});
    edgeIndex.set(key,id);byOldSource[i].push(id);
  }
  need(nodes.length===2911,"one five-row state per saved arrow");
  const adjacency=nodes.map(()=>[]),rejected=[];
  let candidateArrows=0;
  for(let i=0;i<nodes.length;i++){
    const a=nodes[i];
    for(const j of byOldSource[a.old_target_history_id]){
      const b=nodes[j];
      need(a.path.slice(1).every((x,k)=>x===b.path[k]),"five-row overlap");
      const path=a.path.concat(b.path[4]),violations=sixViolations(path);
      candidateArrows++;
      if(violations.length)rejected.push({source_five_id:i,target_five_id:j,violations});
      else adjacency[i].push(j);
    }
  }
  function literalCycle(historyIds,adj,requireOuter){
    need(historyIds.length>0&&historyIds.length%6===0,"cycle phase length");
    const offset=historyIds.findIndex(i=>R[nodes[i].path[0]].p===0);
    need(offset>=0,"cycle phase zero");
    historyIds=historyIds.slice(offset).concat(historyIds.slice(0,offset));
    const ids=historyIds.map(i=>nodes[i].path[0]),L=ids.length;
    const rows=[];
    for(let j=0;j<L;j++){
      const h=nodes[historyIds[j]].path,hn=nodes[historyIds[(j+1)%L]].path;
      need(adj[historyIds[j]].includes(historyIds[(j+1)%L]),"cycle history edge");
      need(h.slice(1).every((v,k)=>v===hn[k]),"history overlap");
      need(h.every((v,k)=>v===ids[(j+k)%L]),"literal cyclic history");
      const path=Array.from({length:6},(_,k)=>ids[(j+k)%L]);
      need(accepted(path)&&(!requireOuter||outer(path))&&noNineSeed(path[0],path[1])&&previousViolations(path).length===0&&priorViolations(path).length===0&&sixViolations(path).length===0,"literal strengthened filter wrap");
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
        dense_base_id:ids[j],original_base_id:input.original_ids[ids[j]],five_row_id:historyIds[j],old_source_history_id:nodes[historyIds[j]].old_source_history_id,old_target_history_id:nodes[historyIds[j]].old_target_history_id});
    }
    const nonreference=rows.flatMap((r,j)=>r.x!==U[r.p]?[j]:[]);
    need(nonreference.length>0,"literal nonreference");
    return {length:L,rows,nonreference_indices:nonreference,
      all_saved_edges:true,all_history_overlaps:true,all_wrap_windows:true,
      all_three_retained_column_filters:true,all_six_row_supports:true,hidden_window_witnesses_global:false,outer_filter_included:requireOuter,
      fourth_column_is_edge_local:true,physical_realization_claimed:false};
  }
  function analyze(adj,requireOuter){
    const n=nodes.length,reverse=Array.from({length:n},()=>[]);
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
    const nonreference=i=>{const r=R[nodes[i].path[0]];return r.x!==U[r.p];};
    const summaries=components.map((members,c)=>({id:c,nodes:members.length,
      cyclic:members.length>1||adj[members[0]].includes(members[0]),
      nonreference_nodes:members.filter(nonreference).length,min_five_row_id:members[0]}));
    const candidates=summaries.filter(s=>s.cyclic&&s.nonreference_nodes>0)
      .sort((a,b)=>a.nodes-b.nodes||a.min_five_row_id-b.min_five_row_id);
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
      five_row_nodes:n,six_row_edges:adj.reduce((s,a)=>s+a.length,0),component_count:components.length,
      cyclic_components:summaries.filter(s=>s.cyclic),nonreference_cyclic_component_count:candidates.length,
      component_ids:Array.from(cid),cycle,rank,outer_filter_included:requireOuter};
  }


  const analysis=analyze(adjacency,true);
  const positions=new Map(G.codes.map((n,i)=>[n,i]));
  const reference=U.map((u,p)=>R.findIndex(r=>r.p===p&&r.w===u&&r.z===u&&r.x===u&&r.b===Math.floor(u/10)));
  need(reference.every(i=>i>=0),"reference rows");
  const refOld=reference.map((_,j)=>positions.get(code(...Array.from({length:4},(_,k)=>reference[(j+k)%6]))));
  const refNew=refOld.map((i,j)=>edgeIndex.get(i+","+refOld[(j+1)%6]));
  for(let j=0;j<6;j++)need(refNew[j]!==undefined&&refNew[(j+1)%6]!==undefined&&
    adjacency[refNew[j]].includes(refNew[(j+1)%6]),"uniform reference cycle preserved");
  const old=saved.analysis.cycle;
  need(old&&old.length===12,"exact current saved twelve-cycle");
  const oldIds=old.rows.map(r=>r.dense_base_id),oldLifted=old.rows.map((r,j)=>
    edgeIndex.get(r.history_id+","+old.rows[(j+1)%12].history_id));
  need(oldLifted.every(i=>i!==undefined),"all old candidate arrows lifted");
  const oldViolations=[];
  for(let j=0;j<12;j++){
    const path=Array.from({length:6},(_,k)=>oldIds[(j+k)%12]);
    for(const v of sixViolations(path))oldViolations.push({row:j,...v});
  }
  need(oldViolations.some(v=>v.row===10&&v.column==="w"&&
    JSON.stringify(v.parameters)==="[15,5,11,2,4,4,0,1,0,0,0,1,0,1,0,0]"),"saved six-row hidden odd-turn obstruction");
  const cases=Array.from(sixMemo,([key,witness])=>({parameters:key.split(",").map(Number),witness}));
  return {schema:"p196-saved-six-row-support-lift-v1",status:"COMPUTATIONAL_ONLY_PENDING_LEAN",
    parent_blob:"b5c5709500a6bbf5ce7a515592837b1187e68b9d",
    parent_sha256:"4a4bed57ce3dd958f1eeee05d67d5d08aa54d4e897f1c3895d09a30823d826e2",
    input_sha256:saved.input_sha256,original_four_row_history_ids:2314,original_saved_arrows:2911,
    lifted_five_row_states:nodes.length,candidate_six_row_arrows:candidateArrows,
    rejected_six_row_arrows:rejected,remaining_six_row_arrows:adjacency.reduce((s,a)=>s+a.length,0),
    analysis,graph:{five_row_nodes:nodes,adjacency,old_history_codes:G.codes},
    new_predicate:"UniformSixRelaxationProbe.SharedPredecessorSix.Supported",
    support_checks:cases,support_case_count:cases.length,prior_support_cases_reused:priorSupportMemo.size,
    prior_support_solver_repeated:false,
    controls:{uniform_reference_six_cycle_retained:true,
      actual_z_x_five_hidden_state_witnesses_checked:true,
      old_twelve_cycle_lifted_ids:oldLifted,same_twelve_candidate:oldViolations},
    old_history_ids_preserved:true,new_ids:"Five-row IDs enumerate saved arrows in original source-ID and adjacency order.",
    coordinate_scope:"Observed w,z,x occupy K,K+1,K+2, with c=K+1,K+2,K+3. Require K+5<M and origin(u)+3<=K throughout the six rows. Actual low/high ports retain the explicit uniform-right boundary.",
    horizon_scope:"SharedPredecessorSix uses five bounded source rows and target t+5; inherited terminal source triples use original First228 laws through t+6.",
    physical_scope:"Necessary local constraints only. Five hidden pairs are shared within a window; different windows are not identified into a global hidden stream. No hidden period, actual realization, or P196 verdict follows.",
    base_graph_regenerated:false,old_history_construction_repeated:false,
    new_five_row_states_are_saved_arrows_only:true,
    execution:"One exact edge-state lift and six-row predicate refinement from the saved2911 arrows; no base-state census or separate candidate query.",
    elapsed_ms:Date.now()-started,compiler:false,lean_verified:false,p196:"UNDECIDED"};
}
