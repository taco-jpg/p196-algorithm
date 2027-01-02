function run(input) {
  const checks=[],nodes=[],edges=[],centers=[];
  const count={candidate_paths:1,main_edges:0,main_component_transitions:0,center_extra_component_transitions:0,center_diagrams:0,full_map_checks:0,search_expansions:0};
  const ok=(name,value,detail)=>{checks.push({name,ok:!!value,...(detail===undefined?{}:{detail})});};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const initial=h=>({overflow:h,low:0,high:h,delay:h===0?-1:1,started:false});
  const next=(s,q,b)=>({overflow:s.overflow,low:Math.floor((q+s.low)/10),high:b,delay:s.overflow===0?-1:(q+b)%10,started:true});
  const emit=(s,q,b)=>s.overflow===0?(q+s.low)%10+(q+b)%10:(q+s.low)%10+Math.max(s.delay,0);
  const transition=(s,q,t)=>q<=18&&(s.started||q>0)&&t.high<=1&&Math.floor((q+t.high)/10)===s.high&&eq(t,next(s,q,t.high));
  const terminal=(s,c)=>(s.started||(c===null?0:c)>0)&&(c===null?s.low===s.high:c<=18&&c%2===0&&Math.floor((c+s.low)/10)===s.high);
  const extra=(s,c)=>s.overflow===0||c===null?null:(c+s.low)%10+Math.max(s.delay,0);
  const center=(s,c)=>s.overflow===0?(c===null?null:2*((c+s.low)%10)):(c===null?2*Math.max(s.delay,0):null);
  let states=input.growth.map(initial);nodes.push(states);
  for(let i=0;i<input.source_labels.length;i++){
    if(count.main_edges>=input.limits.main_edges)throw Error("edge bound");
    const labels=[input.source_labels[i]],out=[];
    for(let r=0;r<6;r++){
      if(count.main_component_transitions>=input.limits.main_component_transitions)throw Error("main component bound");
      const t=next(states[r],labels[r],input.next_high[i][r]);
      ok("edge"+i+".transition"+r,transition(states[r],labels[r],t));
      out.push(t);labels.push(emit(states[r],labels[r],t.high));count.main_component_transitions++;
    }
    ok("edge"+i+".terminalSmall",labels[6]<=9);
    edges.push({i,labels,next_high:input.next_high[i]});states=out;nodes.push(states);count.main_edges++;
  }
  ok("exact.target",eq(states,input.target_states));
  ok("exact.prefix",eq(input.source_labels.slice(0,3),input.source_prefix));
  ok("actual.prefix.correlations",eq(edges.slice(0,3).map(e=>e.labels),[[14,5,10,1,2,4,9],[0,5,11,3,6,12,4],[18,9,9,2,4,9,9]]));
  for(const mode of [
    {name:"P_even",c:[null,4,8,null,null,null,null],from:3,first:16,extras:[null,null,16,null,null,null]},
    {name:"P_odd",c:[2,null,null,16,14,10,2],from:1,first:4,extras:[4,null,null,null,null,null]}
  ]){
    count.center_diagrams++;
    const pairRows=Array.from({length:7},(_,r)=>edges.map(e=>e.labels[r]));
    let x=mode.first;
    for(let r=mode.from;r<6;r++){
      if(count.center_extra_component_transitions>=input.limits.center_extra_component_transitions)throw Error("center component bound");
      pairRows[r].push(x);
      const t=next(states[r],x,states[r].high);
      ok(mode.name+".extra.transition"+r,transition(states[r],x,t)&&eq(t,states[r]));
      x=emit(states[r],x,t.high);count.center_extra_component_transitions++;
    }
    pairRows[6].push(x);
    for(let r=0;r<6;r++){
      ok(mode.name+".terminal"+r,terminal(states[r],mode.c[r]));
      ok(mode.name+".centerMap"+r,center(states[r],mode.c[r])===mode.c[r+1]);
      ok(mode.name+".extraMap"+r,extra(states[r],mode.c[r])===mode.extras[r]);
    }
    const words=pairRows.map((left,r)=>left.concat(mode.c[r]===null?[]:[mode.c[r]],left.slice().reverse()));
    const carry=q=>{const c=[0];for(const v of q)c.push(Math.floor((v+c[c.length-1])/10));return c;};
    const carries=words.map(carry);
    for(let r=0;r<7;r++){
      const q=words[r],L=q.length;
      ok(mode.name+".admissible"+r,L>0&&q[0]>0&&q.every((v,i)=>v<=18&&v===q[L-1-i])&&(L%2===0||q[Math.floor(L/2)]%2===0));
      if(r<6){
        const c=carries[r],digits=q.map((v,i)=>(v+c[i])%10);
        if(c[L])digits.push(c[L]);
        const mapped=digits.map((v,i)=>v+digits[digits.length-1-i]);
        ok(mode.name+".fullMap"+r,eq(mapped,words[r+1]));
        ok(mode.name+".ending"+r,c[L]===input.growth[r]);count.full_map_checks++;
      }
    }
    ok(mode.name+".fullDsmall",words[6].every(v=>v<=9));
    const mass=words[0].reduce((a,b)=>a+b,0)/2;
    const row={mode:mode.name,centers:mode.c,pair_rows:pairRows,words,carries,widths:words.map(w=>w.length),P_digit_mass:mass,P_mass_mod3:mass%3,earlier_high:words.slice(3,6).map(q=>q.findIndex(v=>v>=10)),D_all_small:words[6].every(v=>v<=9)};
    ok(mode.name+".earlierHigh",row.earlier_high.every(i=>i>=0));
    centers.push(row);
  }
  ok("limits",count.candidate_paths<=input.limits.candidate_paths&&count.main_component_transitions+count.center_extra_component_transitions<=input.limits.total_component_transitions&&count.center_diagrams<=input.limits.center_diagrams);
  return {schema:"GK4.single-target.explicit-path.report.v1",count,checks,total:checks.length,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok),nodes,edges,centers,qualification:"One explicit target path; no search. Both original physical center completions checked. This refutes no actual196 proposition: late width47, original orbit identities and global first-hit history are not supplied."};
}