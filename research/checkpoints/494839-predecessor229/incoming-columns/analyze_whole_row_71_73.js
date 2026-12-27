function analyzeWholeRow7173(input) {
 const started=Date.now(), lim=input.limits;
 const result={schema:"p196-whole-row-71-73-column-result-v1",status:"PARTIAL",state_fields:input.state_fields,transition_fields:["from","to","A_i","B_i","C_i_minus_1","low_digit_A","high_digit_A","low_digit_B","high_digit_B","low_digit_C","high_digit_C"],states:[],transitions:[],first_transitions:[],base_endings:[],cases:[],local_combinations:0,physical_replays:0,full_cycle_claim:false};
 const checkpoint=()=>{if(Date.now()-started>lim.wall_ms)throw Error("WALL_LIMIT");};
 const encode=s=>s.slice(0,6).reduce((n,x)=>2*n+x,0)*10+s[6];
 const decode=n=>{const v=n%10;let z=Math.floor(n/10),bits=Array(6);for(let i=5;i>=0;i--){bits[i]=z%2;z=Math.floor(z/2);}return [...bits,v];};
 const out=Array.from({length:640},()=>[]);
 function ordinary(sid,x,an,bn,cn) {
  const [al,ah,bl,bh,cl,ch,pv]=result.states[sid];
  const ao=Math.floor((x+al)/10);
  if(Math.floor((x+an)/10)!==ah)return null;
  const au=(x+al)%10,av=(x+an)%10,y=au+av,bo=Math.floor((y+bl)/10);
  if(y>18||Math.floor((y+bn)/10)!==bh)return null;
  const bu=(y+bl)%10,bv=(y+bn)%10,z=bu+pv,co=Math.floor((z+cl)/10);
  if(z>18||Math.floor((z+cn)/10)!==ch)return null;
  return [sid,encode([ao,an,bo,bn,co,cn,bv]),x,y,z,au,av,bu,bv,(z+cl)%10,(z+cn)%10];
 }
 function closeAfter(sid,x,y,b) {
  const s=result.states[sid],c=b.scalar_carries,d=b.scalar_digits,t=b.scalar_tails;
  if(x!==t[0]||y!==t[1]||s[0]!==c[0]||s[1]!==c[0]||s[2]!==c[1]||s[3]!==c[1])return null;
  const z=d[1]+s[6];
  if(z!==t[2]||Math.floor((z+c[2])/10)!==s[5]||Math.floor((z+s[4])/10)!==c[2])return null;
  return {last_C:z,low_C_out:c[2],high_C_out:s[5],low_digit_C:(z+s[4])%10,high_digit_C:(z+c[2])%10};
 }
 function recordFor(ref){return ref[0]===0?result.first_transitions[ref[1]]:result.transitions[ref[1]];}
 function materialize(path,closure,b) {
  const es=path.map(recordFor),A=es.map(e=>e[2]),B=es.map(e=>e[3]),C=es.slice(1).map(e=>e[4]).concat([closure.last_C]);
  const low=[[],[],[]],high=[[],[],[]],digitsLow=[[],[],[]],digitsHigh=[[],[],[]];
  for(let i=0;i<es.length;i++){
   const e=es[i],s=result.states[e[0]],n=result.states[e[1]];
   low[0].push(n[0]);high[0].push(s[1]);low[1].push(n[2]);high[1].push(s[3]);
   digitsLow[0].push(e[5]);digitsHigh[0].push(e[6]);digitsLow[1].push(e[7]);digitsHigh[1].push(e[8]);
   if(i>0){low[2].push(n[4]);high[2].push(s[5]);digitsLow[2].push(e[9]);digitsHigh[2].push(e[10]);}
  }
  low[2].push(closure.low_C_out);high[2].push(closure.high_C_out);digitsLow[2].push(closure.low_digit_C);digitsHigh[2].push(closure.high_digit_C);
  const sum=a=>a.reduce((p,x)=>p+x,0),moment=a=>a.reduce((p,x,i)=>p+i*x,0);
  const stats=[A,B,C].map((q,i)=>({mass:sum(q),carry:sum(low[i])+sum(high[i]),even_mass:sum(q.filter((_,j)=>j%2===0)),odd_mass:sum(q.filter((_,j)=>j%2===1)),row_moment:moment(q),low_count:sum(low[i]),high_count:sum(high[i]),low_moment:moment(low[i]),high_moment:moment(high[i])}));
  const target_checks=stats.map((r,i)=>Object.fromEntries(["mass","carry","even_mass","odd_mass","row_moment"].map(k=>[k,r[k]===b.scalar_targets[i][k]])));
  return {width:A.length,A,B,C,low,high,low_digits:digitsLow,high_digits:digitsHigh,stats,retained_scalar_target_checks:target_checks,path,closure};
 }
 try {
  if(input.state_count!==640||input.bases.length!==3||input.cases.length!==48||lim.max_states!==640||lim.witness_width!==23)throw Error("FIXED_SCOPE");
  for(let n=0;n<640;n++)result.states.push(decode(n));
  for(let sid=0;sid<640;sid++){
   for(let x=0;x<19;x++)for(let an=0;an<2;an++)for(let bn=0;bn<2;bn++)for(let cn=0;cn<2;cn++){
    result.local_combinations++;
    const e=ordinary(sid,x,an,bn,cn);
    if(e){const id=result.transitions.length;result.transitions.push(e);out[sid].push(id);}
   }
   if(sid%16===0)checkpoint();
  }
  const b0=input.bases[0],initial=encode([b0.low_inlets[0],b0.high_exits[0],b0.low_inlets[1],b0.high_exits[1],b0.low_inlets[2],b0.high_exits[2],0]);
  for(const b of input.bases){
   if(JSON.stringify(b.low_inlets)!==JSON.stringify(b0.low_inlets)||JSON.stringify(b.high_exits)!==JSON.stringify(b0.high_exits))throw Error("INITIAL_PORT_VARIANT");
   if(2*b.scalar_digits[0]!==b.scalar_tails[1])throw Error("ODD_APPENDED_SCALAR");
  }
  for(let an=0;an<2;an++)for(let bn=0;bn<2;bn++){
   result.local_combinations++;
   const [al,ah,bl,bh,cl,ch]=result.states[initial],x=13;
   if(Math.floor((x+an)/10)!==ah)continue;
   const ao=Math.floor((x+al)/10),au=(x+al)%10,av=(x+an)%10,y=au+av,bo=Math.floor((y+bl)/10);
   if(Math.floor((y+bn)/10)!==bh)continue;
   const bu=(y+bl)%10,bv=(y+bn)%10;
   if(y!==7)continue;
   for(const b of input.bases)if(bu+b.cropped_high_digit!==b.cropped_expected)throw Error("MOVING_CROP_BOUNDARY");
   result.first_transitions.push([initial,encode([ao,an,bo,bn,cl,ch,bv]),x,y,-1,au,av,bu,bv,-1,-1]);
  }
  if(result.local_combinations!==97284||result.local_combinations>lim.max_local_combinations)throw Error("COMBINATION_BOUND");
  const terminalMaps=new Map();
  for(const b of input.bases){
   const terminal=Array.from({length:640},()=>[]),closed=[];
   for(let eid=0;eid<result.transitions.length;eid++){
    const e=result.transitions[eid],end=closeAfter(e[1],e[2],e[3],b);
    if(end){terminal[e[0]].push(eid);closed.push({edge:eid,closure:end});}
   }
   terminalMaps.set(b.base,terminal);result.base_endings.push({base:b.base,terminal_edges:closed});
  }
  for(const c of input.cases){
   checkpoint();const b=input.bases.find(x=>x.base===c.base),terminal=terminalMaps.get(c.base);
   const r={id:c.id,base:c.base,prefixA:c.prefixA,prefixB:c.prefixB,prefixC:c.prefixC,status:"PARTIAL",prefix3_paths:[],prefix4_paths:[],width3:[],width4:[],length_layers:[],eventual_cycle:null,width23_witness:null};
   result.cases.push(r);
   let paths=result.first_transitions.map((e,i)=>({state:e[1],path:[[0,i]]})).filter(p=>recordFor(p.path[0])[3]===c.prefixB[0]);
   for(let i=1;i<3;i++){
    const next=[];
    for(const p of paths)for(const eid of out[p.state]){
     const e=result.transitions[eid];
     if(e[2]===c.prefixA[i]&&e[3]===c.prefixB[i]&&e[4]===c.prefixC[i-1])next.push({state:e[1],path:p.path.concat([[1,eid]])});
    }
    paths=next;
   }
   paths=paths.filter(p=>result.states[p.state][1]===c.actual_highA_after3);r.prefix3_paths=paths;
   if(paths.length>lim.max_prefix3_paths)throw Error("PREFIX3_RETENTION_BOUND");
   for(let i=0;i<paths.length;i++){
    const p=paths[i],e=recordFor(p.path.at(-1)),end=closeAfter(p.state,e[2],e[3],b);
    if(end&&end.last_C===c.prefixC[2])r.width3.push({prefix_path:i,closure:end});
    for(const eid of out[p.state]){
     const t=result.transitions[eid];
     if(t[4]!==c.prefixC[2])continue;
     const q={state:t[1],path:p.path.concat([[1,eid]])},j=r.prefix4_paths.length;r.prefix4_paths.push(q);
     const end4=closeAfter(t[1],t[2],t[3],b);if(end4)r.width4.push({prefix_path:j,closure:end4});
    }
   }
   if(r.prefix4_paths.length>lim.max_prefix4_paths)throw Error("PREFIX4_RETENTION_BOUND");
   let set=[...new Set(r.prefix4_paths.map(p=>p.state))].sort((a,z)=>a-z),seen=new Map();
   for(let count=0;count<lim.max_length_layers;count++){
    checkpoint();const n=4+count,signature=set.join(",");
    if(seen.has(signature)){r.eventual_cycle={first_width:seen.get(signature),repeat_width:n,period:n-seen.get(signature),repeated_states:set};break;}
    seen.set(signature,n);
    let example=null;
    for(const s of set){if(terminal[s].length){example=terminal[s][0];break;}}
    r.length_layers.push({prefix_width:n,states:set,accepted_next_width:example!==null,example_terminal_edge:example});
    const next=new Set();for(const s of set)for(const eid of out[s])next.add(result.transitions[eid][1]);set=[...next].sort((a,z)=>a-z);
   }
   let frontier=new Map();for(const p of r.prefix4_paths)if(!frontier.has(p.state))frontier.set(p.state,p.path);
   for(let n=5;n<=22;n++){
    const next=new Map();
    for(const [s,path] of frontier)for(const eid of out[s]){const t=result.transitions[eid][1];if(!next.has(t))next.set(t,path.concat([[1,eid]]));}
    frontier=next;checkpoint();
   }
   for(const [s,path] of frontier){
    if(!terminal[s].length)continue;
    const eid=terminal[s][0],e=result.transitions[eid],closure=closeAfter(e[1],e[2],e[3],b);
    r.width23_witness=materialize(path.concat([[1,eid]]),closure,b);break;
   }
   r.status=r.eventual_cycle?"EXACT_EVENTUAL_LENGTH_LANGUAGE":"LENGTH_BOUND_REACHED_PARTIAL_LANGUAGE";
  }
  result.status=result.cases.every(c=>c.status==="EXACT_EVENTUAL_LENGTH_LANGUAGE")?"COMPLETE":"COMPLETE_BOUNDED_PARTIAL_LANGUAGES";
  result.summary={states:result.states.length,transitions:result.transitions.length,first_transitions:result.first_transitions.length,cases:result.cases.length,exact_eventual_languages:result.cases.filter(c=>c.eventual_cycle).length,width23_witnesses:result.cases.filter(c=>c.width23_witness).length,elapsed_ms:Date.now()-started,whole240_cycles:0};
 } catch(error) {result.status="CONTROL_FAILURE_UNADOPTED";result.failure=String(error);result.elapsed_ms=Date.now()-started;}
 return result;
}
