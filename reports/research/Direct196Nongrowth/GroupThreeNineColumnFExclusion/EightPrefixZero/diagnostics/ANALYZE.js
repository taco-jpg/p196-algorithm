"use strict";
function analyze(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 for(const [k,x]of Object.entries(input.dependencies))if(JSON.stringify(pin(x.raw))!==JSON.stringify(x.pin))throw Error("pin "+k);
 const assert=(x,m)=>{if(!x)throw Error(m);};
 function frame(q,epsilon){
  assert(epsilon===0||epsilon===1,"bit");
  const n=q.length,low=Array(n+1).fill(0),back=Array(n+1).fill(0);back[n]=epsilon;
  for(let i=0;i<n;i++){assert(Number.isInteger(q[i])&&q[i]>=0&&q[i]<=18,"coefficient");low[i+1]=Math.floor((q[i]+low[i])/10);}
  for(let i=n-1;i>=0;i--)back[i]=Math.floor((q[i]+back[i+1])/10);
  const clock=back[0],next=[];
  assert(clock===0||clock===1,"outer bit");
  for(let i=0;i<n;i++){
   const lo=(q[i]+low[i])%10;
   next.push(clock===0?lo+(q[i]+back[i+1])%10:i===0?lo+1:lo+(q[i-1]+back[i])%10);
  }
  assert(next.every(v=>v>=0&&v<=18),"next coefficient");
  return{word:q,low,back,clock,next};
 }
 function guard(a,s,t){
  const r=a%5;
  return r===0||(r===1&&2*s+t<=5)||(r===2&&s===0&&t<=1)||(r===4&&(s===2||(s===1&&1<=t)));
 }
 const familyChecks=[];
 for(const cut of input.cuts)for(const family of input.families){
  if(cut===8&&family.K===4)continue;
  let q=[...input.definitions.known_K_prefix,...Array(cut-6).fill(9),family.K];
  const target=[family.J,family.C,family.B,family.F],steps=[];
  for(let j=0;j<4;j++){
   const fr=frame(q,family.back[j]);
   assert(fr.clock===0,"existing old nongrowth");
   assert(fr.low[cut] === [1,0,1,0][j],"incoming low");
   assert(fr.back[cut] === [0,1,0,1][j],"incoming back");
   assert(fr.low[cut+1]===family.low[j],"outgoing low");
   assert(fr.next[cut]===target[j],"existing family output");
   steps.push(fr);q=fr.next;
  }
  assert(JSON.stringify(q.slice(0,6))===JSON.stringify(input.definitions.known_F_prefix),"same F six");
  assert(q.slice(6,cut).every(v=>v===9)&&q[cut]===family.F,"same F interval/exit");
  familyChecks.push({cut,family:family.id,phase:cut===7?3:6,F_exit:family.F,F_prefix:q,steps});
 }
 const cases=[];
 for(const cut of input.cuts){
  const values=[...new Set(familyChecks.filter(x=>x.cut===cut).map(x=>x.F_exit))].sort((a,b)=>a-b);
  for(const value of values){
   const initial=[...input.definitions.known_F_prefix,...Array(cut-6).fill(9),value];
   let nodes=[{word:initial,clocks:[],trace:[],guard_ok:null,failed_guards:[]}];
   const layerCounts=[];
   for(let stage=0;stage<10;stage++){
    const next=new Map();
    for(const node of nodes)for(let epsilon=0;epsilon<=1;epsilon++){
     const fr=frame(node.word,epsilon);
     const trace=[...node.trace,{name:input.definitions.stage_names[stage],...fr}];
     let guard_ok=node.guard_ok,failed=node.failed_guards;
     if(stage===8){
      const s=trace[7],t=fr;failed=[];
      for(let i=0;i<s.word.length;i++){
       const inlet=s.low[i]+s.back[i+1],second=t.low[i]+t.back[i+1];
       if(!guard(s.word[i],inlet,second))failed.push({i,a:s.word[i],s:inlet,t:second});
      }
      guard_ok=failed.length===0;
     }
     const item={word:fr.next,clocks:[...node.clocks,fr.clock],trace,guard_ok,failed_guards:failed};
     const remembered=stage===7?trace[7]:stage>=8?{s:trace[7],t:trace[8]}:null;
     const key=JSON.stringify([item.word,item.clocks,remembered,item.guard_ok,item.failed_guards]);
     if(!next.has(key))next.set(key,item);
    }
    nodes=[...next.values()];layerCounts.push(nodes.length);
   }
   const clockSets=[...new Set(nodes.map(x=>x.clocks.join("")))].sort();
   const admissibleClock=nodes.filter(x=>x.clocks.slice(7,10).every(v=>v===0));
   const guardSurvivors=admissibleClock.filter(x=>x.guard_ok);
   const otherClock=nodes.filter(x=>!x.clocks.slice(7,10).every(v=>v===0));
   const failHistogram={};
   for(const x of admissibleClock)for(const e of x.failed_guards)failHistogram[e.i]=(failHistogram[e.i]||0)+1;
   const reps=new Map();
   for(const x of guardSurvivors){
    const key=JSON.stringify([x.trace[0].back[6],x.trace[6].word,x.trace[7].word,x.trace[8].word,x.trace[9].word]);
    if(!reps.has(key))reps.set(key,x);
   }
   cases.push({cut,F_exit:value,families:familyChecks.filter(x=>x.cut===cut&&x.F_exit===value).map(x=>x.family),
    prefix:initial,layer_counts:layerCounts,clock_sets:clockSets,
    terminal_states:nodes.length,three_nongrowth_states:admissibleClock.length,other_clock_states:otherClock.length,
    all_inspected_guards_survivors:guardSurvivors.length,failed_guard_index_counts:failHistogram,
    survivor_representatives:[...reps.values()]});
  }
 }
 return{schema:"p196-small-matched-stop-necessary-prefix-result-v1",
  status:"DATA_ONLY_NECESSARY_OVERAPPROXIMATION",
  source_pins:Object.fromEntries(Object.entries(input.dependencies).map(([k,x])=>[k,x.pin])),
  instantiated_exit_ports:input.families.length,family_checks:familyChecks,
  cases,summary:input.cuts.map(cut=>({
   cut,cases:cases.filter(x=>x.cut===cut).length,
   uneliminated_F_values:cases.filter(x=>x.cut===cut&&(x.all_inspected_guards_survivors>0||x.other_clock_states>0)).map(x=>x.F_exit),
   eliminated_by_local_guard_F_values:cases.filter(x=>x.cut===cut&&x.all_inspected_guards_survivors===0&&x.other_clock_states===0).map(x=>x.F_exit)
  })),
  qualifications:input.qualifications,native_stages:0};
}
