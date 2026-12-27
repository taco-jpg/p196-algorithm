return function projectNinthGuard(I, rawReport) {
  const {H}=new Function(I.utils+"return {H};")();
  const checks=[];
  const ck=(name,pass,evidence=null)=>{checks.push({name,passed:!!pass,evidence});if(!pass)throw Error(name);};
  const pin=H.textPin(rawReport);
  ck("Whole saved two-column report exact",pin.bytes===I.prior.whole_report.bytes&&pin.sha256===I.prior.whole_report.sha256&&pin.git_blob===I.prior.whole_report.git_blob,pin);
  const R=JSON.parse(rawReport);
  ck("Exact retained rows",R.rows.join(",")==="M,K,J,C,B,F,A,E,D,U,R,Q,S,T");
  ck("Only saved survivor paths are input",R.surviving_states.length===920&&R.summary.complete_local_assignment_count===165120);
  const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
  const rows=R.rows,last=rows.length-1,si=last-1;
  const kept=[],removed=[],ports=new Map(),allValues=rows.map(()=>new Set()),MGroups=new Map();
  let oldPaths=0,newPaths=0,edgeCount=0,guardPairCount=0;
  const bit=x=>Number.isInteger(x)&&0<=x&&x<=1;
  for(const old of R.surviving_states) {
    const st=R.states8[old.id];
    if(st.id!==old.id||st.M8!==old.M8)throw Error("Saved state identity mismatch");
    oldPaths+=old.pathCount;
    const choices=old.row9Choices.map(a=>a.map(x=>x.slice()));
    const key=t=>t.join(",");
    const maps=choices.map(a=>{const m=new Map();for(const e of a){if(!m.has(e[0]))m.set(e[0],[]);m.get(e[0]).push(e);}return m;});
    const next=(r,x,z)=>{
      if(r===last)return null;
      const o=(x+st.L9[r])%10;
      return R.grows[r]===1?o+st.Q8[r]+st.B9[r]-10*st.B8[r]:o+x+z-10*st.B9[r];
    };
    for(let r=0;r<rows.length;r++)for(const e of choices[r]) {
      const [x,z,ll]=e;
      if(!bit(z)||!bit(ll)||Math.floor((x+z)/10)!==st.B9[r]||Math.floor((x+st.L9[r])/10)!==ll)throw Error("Saved edge arithmetic mismatch");
      if(r<last&&!maps[r+1].has(next(r,x,z)))throw Error("Saved edge target absent");
      edgeCount++;
    }
    const ways=rows.map(()=>new Map()),accepted=rows.map(()=>new Map());
    for(const [x,es] of maps[last])ways[last].set(x,es.length);
    for(const [x,es] of maps[si]) {
      let total=0;
      for(const e of es) {
        const y=next(si,e[0],e[1]);
        const good=(maps[last].get(y)||[]).filter(te=>guard(x,st.L9[si]+e[1],st.L9[last]+te[1]));
        if(good.length) {
          accepted[si].set(key(e),good);
          total+=good.length;
        }
      }
      if(total)ways[si].set(x,total);
    }
    for(let r=si-1;r>=0;r--)for(const [x,es] of maps[r]) {
      let total=0;
      for(const e of es) {
        const w=ways[r+1].get(next(r,e[0],e[1]))||0;
        if(w){accepted[r].set(key(e),true);total+=w;}
      }
      if(total)ways[r].set(x,total);
    }
    const starts=old.M9.filter(x=>ways[0].has(x));
    const count=starts.reduce((n,x)=>n+ways[0].get(x),0);
    if(!count){removed.push(old.id);continue;}
    if(count>old.pathCount)throw Error("Projection gained paths");
    const reachable=rows.map(()=>new Set()),filtered=rows.map(()=>[]),pairs=[];
    starts.forEach(x=>reachable[0].add(x));
    for(let r=0;r<si;r++)for(const x of [...reachable[r]].sort((a,b)=>a-b)) {
      for(const e of maps[r].get(x)||[])if(accepted[r].has(key(e))){
        filtered[r].push(e);
        reachable[r+1].add(next(r,e[0],e[1]));
      }
    }
    const terminal=new Map();
    for(const x of [...reachable[si]].sort((a,b)=>a-b))for(const e of maps[si].get(x)||[]) {
      const good=accepted[si].get(key(e));
      if(!good)continue;
      filtered[si].push(e);
      for(const te of good){
        terminal.set(key(te),te);
        pairs.push([...e,...te]);
      }
    }
    filtered[last]=[...terminal.values()].sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);
    for(let r=0;r<rows.length;r++)for(const e of filtered[r])allValues[r].add(e[0]);
    const group=old.M8+"/"+old.F8;
    if(!MGroups.has(group))MGroups.set(group,new Set());
    starts.forEach(x=>MGroups.get(group).add(x));
    const pv=[old.M8,old.CB9,old.BB9,old.F8,old.B9[8],old.B9[9],old.RBack8,old.B9[10],old.B9[11],old.R8,old.Q8,old.S8];
    const pk=pv.join(",");
    if(!ports.has(pk))ports.set(pk,{ports:pv,states:0,paths:0});
    const pp=ports.get(pk);pp.states++;pp.paths+=count;
    kept.push({id:old.id,M8:old.M8,F8:old.F8,M9:starts,prior_paths:old.pathCount,paths:count,
      row9_choices:filtered,guard_pairs:pairs});
    newPaths+=count;guardPairCount+=pairs.length;
  }
  ck("Every saved path count accounted",oldPaths===R.summary.complete_local_assignment_count,{oldPaths});
  ck("Projection cannot add states or paths",kept.length+removed.length===R.surviving_states.length&&newPaths<=oldPaths,{newPaths,oldPaths});
  ck("Exact integer counts",Number.isSafeInteger(newPaths));
  return {
    schema:"p196-cut-eight-saved-path-ninth-guard-projection-v1",
    status:"NECESSARY_LOCAL_PROJECTION_ONLY_NOT_A_REALIZATION",
    source_report:pin,scope:I.scope,checks:checks.length,check_records:checks,
    summary:{prior_states:R.surviving_states.length,retained_states:kept.length,removed_states:removed.length,
      prior_paths:oldPaths,retained_paths:newPaths,removed_paths:oldPaths-newPaths,
      saved_edges_checked:edgeCount,retained_guard_pairs:guardPairCount,
      projected_ports:ports.size,M9_by_M8_F8:Object.fromEntries([...MGroups].sort(([a],[b])=>a.localeCompare(b)).map(([k,s])=>[k,[...s].sort((a,b)=>a-b)])),
      row9_values:Object.fromEntries(rows.map((r,i)=>[r,[...allValues[i]].sort((a,b)=>a-b)]))},
    port_columns:R.port_columns,projected_ports:[...ports.values()].sort((a,b)=>a.ports.join(",").localeCompare(b.ports.join(","))),
    rows,removed_state_ids:removed,retained_states:kept,
    actions:{old_solver:false,old_graph:false,new_candidate_search:false,host:false,native:false,tail_completion:false}
  };
};