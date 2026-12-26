function extendThirdTerminals53to65(flat, leftRows, third, limits={}) {
  "use strict";
  const assert=(v,m)=>{if(!v)throw Error("INPUT_OR_INVARIANT: "+m);};
  const integer=(v,a,b)=>Number.isSafeInteger(v)&&a<=v&&v<=b;
  const cap={max_entered_states:500000,max_transition_attempts:1000000,max_elapsed_ms:10000,...limits};
  assert(Object.keys(cap).length===3,"only declared limits");
  for(const [k,v]of Object.entries(cap))assert(integer(v,1,1000000000),"positive bounded "+k);
  assert(cap.max_entered_states<=500000&&cap.max_transition_attempts<=1000000&&cap.max_elapsed_ms<=10000,"no widening");
  assert(third.complete===true&&third.counts.new_terminal_states===219,"exact completed third result");
  assert(leftRows.length===8&&leftRows.every(r=>r.length===20&&r.every(x=>integer(x,0,18))),"left rows");
  const stages=new Map(flat.source_stages.filter(s=>53<=s.phase&&s.phase<=65).map(s=>[s.phase,s]));
  assert(stages.size===13,"all late stages");
  const outgoing=new Map();
  for(let t=53;t<=65;t++){
    const s=stages.get(t),n=4-Math.floor((t-53)/4);
    assert(s&&s.states.length>0&&s.states.every(p=>p.length===n&&p.every(x=>integer(x,0,18))),"late rows "+t);
    assert(new Set(s.states.map(p=>p.join(","))).size===s.states.length,"distinct rows "+t);
    if(t===53)continue;
    const prior=stages.get(t-1),m=new Map();
    for(const e of s.edges){
      assert(e.length===3,"edge triple");
      const [i,c,j]=e;
      assert(integer(i,0,prior.states.length-1)&&integer(c,0,1)&&integer(j,0,s.states.length-1),"edge bounds");
      assert(!m.has(2*i+c),"deterministic edge");
      m.set(2*i+c,j);
    }
    outgoing.set(t-1,m);
  }
  assert(stages.get(65).states.length===1&&stages.get(65).states[0].join(",")==="5","retained terminal65");
  const end=third.levels.find(s=>s.phase===53),roots=[],seen=new Set();
  assert(end&&end.entries.length===208,"exact terminal buckets");
  for(const row of end.entries){
    assert(row.length===6,"terminal six fields");
    const [i,x,y,v,p,w]=row;
    assert(integer(i,0,stages.get(53).states.length-1)&&integer(x,0,18)&&integer(y,0,18),"terminal key");
    assert(integer(v,1,(1<<19)-1)&&v===p&&w===0,"all original terminal bits positive");
    for(let z=0;z<19;z++)if(v&(1<<z)){
      const key=((i*19+x)*19+y)*19+z;
      assert(!seen.has(key),"distinct terminal");seen.add(key);roots.push([i,x,y,z]);
    }
  }
  roots.sort((a,b)=>{for(let j=0;j<4;j++)if(a[j]!==b[j])return a[j]-b[j];return 0;});
  assert(roots.length===219,"exact219 terminals");

  const norm=(p,c)=>{for(const x of p)c=Math.floor((x+c)/10);return c;};
  const lowCache=new Map();
  function low(t,i){
    const k=t+"/"+i;if(lowCache.has(k))return lowCache.get(k);
    const r=leftRows[t%8],c=norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0));
    const L=norm(stages.get(t).states[i],c);assert(integer(L,0,1),"low carry");
    lowCache.set(k,L);return L;
  }
  function update(t,i,x,y,z,eta){
    const p=stages.get(t).states[i],L=low(t,i),odd=t%2===1;
    const h2=Math.floor((z+eta)/10),h1=Math.floor((y+h2)/10),h0=Math.floor((x+h1)/10);
    const L1=Math.floor((x+L)/10),L2=Math.floor((y+L1)/10);
    const X=(x+L)%10+(odd?(x+h1)%10:(p[p.length-1]+h0)%10);
    const Y=(y+L1)%10+(odd?(y+h2)%10:(x+h1)%10);
    const Z=(z+L2)%10+(odd?(z+eta)%10:(y+h2)%10);
    assert(integer(h0,0,1)&&integer(X,0,18)&&integer(Y,0,18)&&integer(Z,0,18),"linked three-extra bounds");
    return {h0,x:X,y:Y,z:Z};
  }
  const guard=(t,i)=>{
    const q=stages.get(t).states[i];
    return t===55 ? q[0]===7&&q[1]===6 : t===56 ? q[0]===14&&q[1]===12 :
      t===57 ? [2,7,9].includes(q[1]) : true;
  };
  const memo=new Map(Array.from(stages.keys(),t=>[t,new Map()]));
  const stats={entered_states:0,completed_states:0,transition_attempts:0,missing_base_edges:0,
    middle_guard_rejections:0,terminal65_states:0,cache_hits:0};
  const started=Date.now(),STOP=Symbol("BOUNDED_TERMINAL_EXTENSION");let stopped=null;
  function halt(reason){stopped=reason;throw STOP;}
  function budget(){if(Date.now()-started>=cap.max_elapsed_ms)halt("elapsed_ms");}
  function future(t,i,x,y,z){
    const m=memo.get(t),k=((i*19+x)*19+y)*19+z;
    if(m.has(k)){stats.cache_hits++;return m.get(k).live;}
    budget();if(stats.entered_states>=cap.max_entered_states)halt("entered_states");
    stats.entered_states++;
    let live=false,etaChoice=-1,reason="no_coherent_successor";
    if(!guard(t,i)){reason="middle_guard";stats.middle_guard_rejections++;}
    else if(t===65){live=true;reason="terminal65_no_outgoing_condition";stats.terminal65_states++;}
    else for(let eta=0;eta<2;eta++){
      budget();if(stats.transition_attempts>=cap.max_transition_attempts)halt("transition_attempts");
      stats.transition_attempts++;
      const u=update(t,i,x,y,z,eta),j=outgoing.get(t).get(2*i+u.h0);
      if(j===undefined){stats.missing_base_edges++;continue;}
      if(future(t+1,j,u.x,u.y,u.z)){live=true;etaChoice=eta;reason="coherent_successor";break;}
    }
    m.set(k,{i,x,y,z,live,eta:etaChoice,reason});stats.completed_states++;
    return live;
  }

  function witness(root){
    let [i,x,y,z]=root;const path=[];
    for(let t=53;t<=65;t++){
      const r=memo.get(t).get(((i*19+x)*19+y)*19+z);
      assert(r?.live===true,"saved positive witness");
      path.push({phase:t,old_index:i,extra:[x,y,z],inward_after_third:t===65?null:r.eta});
      if(t===65)break;
      const u=update(t,i,x,y,z,r.eta);
      i=outgoing.get(t).get(2*i+u.h0);x=u.x;y=u.y;z=u.z;
      assert(i!==undefined,"witness saved successor");
    }
    return path;
  }
  const decisions=roots.map(r=>({root:r,feasible:null,witness:null}));
  let completedRoots=0;
  try{
    for(const d of decisions){
      d.feasible=future(53,...d.root);
      if(d.feasible)d.witness=witness(d.root);
      completedRoots++;
    }
  }catch(e){if(e!==STOP)throw e;}
  const levels=Array.from(memo,([phase,m])=>({phase,entries:Array.from(m.values()).sort((a,b)=>
    a.i-b.i||a.x-b.x||a.y-b.y||a.z-b.z).map(r=>[r.i,r.x,r.y,r.z,r.live?1:0,r.eta,r.reason])}));
  const live=decisions.filter(d=>d.feasible===true).length,dead=decisions.filter(d=>d.feasible===false).length;
  return {schema:"p196-third-terminal53-through65-v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",
    complete:completedRoots===roots.length,stopped,limits:cap,elapsed_ms:Date.now()-started,
    counts:{original_terminal_states:219,completed_roots:completedRoots,live_roots:live,
      dead_roots:dead,unknown_roots:219-completedRoots,...stats},
    phase_interval:[53,65],base_depth_interval:[4,1],extended_depth_interval:[7,4],
    middle_guards:{phase55:[7,6],phase56:[14,12],phase57_second:[2,7,9]},
    roots:decisions,levels,
    terminal_qualification:"Any saved terminal65 base [5] with three extras is allowed. No outgoing65 edge or full scalar endpoint is imposed.",
    scope_qualification:"Only the219 previously visited positive phase53 terminals are queried. Other phase53 states and any backward root reduction are NOT classified by this result.",
    original_model_replays:0,old_query_replays:0,phases_before53_visited:0,Lean_invocations:0};
}

