function filterLate53CarryMasks(saved, prior, leftRows) {
  "use strict";
  const check = (ok, message) => { if (!ok) throw new Error(message); };
  const key = xs => xs.join(",");
  const order = (a,b) => { for(let i=0;i<Math.min(a.length,b.length);i++) if(a[i]!==b[i]) return a[i]-b[i]; return a.length-b.length; };
  const carry = (q,c) => { for(const x of q) c=Math.floor((x+c)/10); return c; };
  const leftLow = t => { const r=leftRows[t%8]; return carry(r.slice(0,Math.floor((t+3)/4)%20),carry(r.concat(r),0)); };
  const low = (t,q) => carry(q,leftLow(t));
  const advance = t => t%4===0?1:0;
  const middleGuard = (t,q) => t===55 ? key(q.slice(0,2))==="7,6" :
    t===56 ? key(q.slice(0,2))==="14,12" : t===57 ? [2,7,9].includes(q[1]) : true;
  const one = (t,q,c,d) => t%2!==0 || !(q[q.length-1]===9 && low(t,q)!==c && d===c);
  const three = (t,q,r,c,d,e) => t%2===0 ||
    !(r[r.length-1]===9 && low(t,q)!==c && low(t+1,r)===c && d===c && e===c);
  check(leftRows.length===8 && leftRows.every(r=>r.length===20 && r.every(Number.isInteger)),"leftRows");
  const stages=saved.stages.filter(st=>53<=st.phase && st.phase<=65);
  check(stages.length===13 && stages.every((st,i)=>st.phase===53+i),"late phase interval");
  check(key(stages[12].states.flat())==="5" && stages[12].states.length===1,"terminal65 [5]");
  const structural=[];
  for(let i=0;i<stages.length;i++){
    const st=stages[i], width=4-Math.floor((st.phase-53)/4);
    check(st.states.length>0 && st.states.every(q=>q.length===width && q.every(x=>Number.isInteger(x)&&0<=x&&x<=18)),"state bounds "+st.phase);
    check(new Set(st.states.map(key)).size===st.states.length,"distinct rows "+st.phase);
    if(i>0){
      const prev=stages[i-1], seen=new Set(), deterministic=new Map();
      for(let ei=0;ei<st.edges.length;ei++){
        const e=st.edges[ei];
        check(e.length===3 && e.every(Number.isInteger),"edge shape "+st.phase);
        const [a,c,b]=e;
        check(0<=a&&a<prev.states.length&&(c===0||c===1)&&0<=b&&b<st.states.length,"edge indices "+st.phase);
        check(st.states[b].length===prev.states[a].length-advance(prev.phase),"retained depth "+st.phase);
        check(!seen.has(key(e)),"duplicate edge "+st.phase); seen.add(key(e));
        const dc=a+","+c;
        check(!deterministic.has(dc)||deterministic.get(dc)===b,"deterministic saved edge "+st.phase);
        deterministic.set(dc,b);
      }
    }
    structural.push({phase:st.phase,rows:st.states.length,width,incoming_edges:i===0?0:st.edges.length,
      phase53_incoming_edges_excluded:i===0?st.edges.length:0});
  }
  const modes=[];
  for(const mode of ["edge_only","clock_one","clock_one_three"]){
    const useOne=mode!=="edge_only",useThree=mode==="clock_one_three";
    const levels=new Map(),links=new Map(),rejections=[];
    const finalCarries=stages[12].states.flatMap((q,i)=>middleGuard(65,q)?[[i,0],[i,1]]:[]);
    for(let pos=11;pos>=0;pos--){
      const st=stages[pos],next=stages[pos+1],s=st.phase, candidates=new Map(), kept=[];
      const nextByRow=new Map();
      if(pos<11) for(const p of levels.get(s+1)){
        if(!nextByRow.has(p[0]))nextByRow.set(p[0],[]);
        nextByRow.get(p[0]).push(p);
      }
      const rejected={phase:s,middle_guard:0,clock_one:0,three_row:0,considered:0};
      for(let ei=0;ei<next.edges.length;ei++){
        const [i,c,j]=next.edges[ei],q=st.states[i],r=next.states[j];
        const continuations=pos===11 ? finalCarries.filter(p=>p[0]===j).map(p=>[p[0],p[1],null]) : (nextByRow.get(j)||[]);
        for(const cont of continuations){
          const d=cont[1],e=cont[2]; rejected.considered++;
          if(!middleGuard(s,q)||!middleGuard(s+1,r)){rejected.middle_guard++;continue;}
          if(useOne&&!one(s,q,c,d)){rejected.clock_one++;continue;}
          if(useThree&&s%2===1){
            check(e===0||e===1,"missing actual third carry at "+s);
            if(!three(s,q,r,c,d,e)){rejected.three_row++;continue;}
          }
          const p=[i,c,d]; candidates.set(key(p),p);
          kept.push([i,c,d,j,e,ei]);
        }
      }
      levels.set(s,[...candidates.values()].sort(order));
      links.set(s,kept.sort(order));
      rejections.push(rejected);
    }
    const phase53=levels.get(53);
    const masks=stages[0].states.map((q,i)=>{
      const pairs=phase53.filter(p=>p[0]===i).map(p=>p.slice(1));
      return {index:i,row:q,pairs,mask:pairs.reduce((n,[c,d])=>n|(1<<(2*c+d)),0)};
    });
    modes.push({mode,guards:"saved graph plus exact55=[7,6],56=[14,12],57second in[2,7,9]",
      levels:[...levels].sort((a,b)=>a[0]-b[0]).map(([phase,pairs])=>({phase,pairs,links:links.get(phase)})),
      terminal65_carries:finalCarries,terminal65_has_no_outgoing_edge:true,
      masks53:masks,viable53_rows:masks.filter(m=>m.mask!==0).map(m=>m.index),
      viable53_pair_count:phase53.length,rejections:rejections.reverse()});
  }
  const historical=prior.results.find(r=>r.mode==="middle");
  check(historical,"saved prior middle mode");
  const oldLate=historical.backward.late;
  const old53=oldLate.find(st=>st.phase===53).indices;
  check(key(old53)===key(modes[0].viable53_rows),"edge-only row projection must equal retained prior middle53");
  const base=modes[0].masks53;
  for(let mi=1;mi<modes.length;mi++){
    for(let i=0;i<base.length;i++)check((modes[mi].masks53[i].mask&~base[i].mask)===0,"mode not a subset");
  }
  const full=modes[2].masks53;
  return {schema:"p196-late53-carry-pair-masks-v1",status:"COMPUTATIONAL_SAVED_EDGE_FILTER_NOT_LEAN",
    structural,phase53_rows:stages[0].states,source_stages:stages.map((st,i)=>({phase:st.phase,states:st.states,edges:i===0?[]:st.edges})),
    masks_bit_convention:"bit(2*c53+c54), pair entries retain the SAME rows and carries",
    final65_qualification:"Both inward bits0/1 are allowed at exact retained row[5]; no outgoing65 edge, scalar endpoint, or later condition is assumed.",
    modes,removed53_rows:base.filter((m,i)=>m.mask!==0&&full[i].mask===0).map(m=>({index:m.index,row:m.row,prior_pairs:m.pairs})),
    reduced53_pairs:base.flatMap((m,i)=>m.pairs.filter(p=>!full[i].pairs.some(q=>key(q)===key(p))).map(p=>({index:m.index,row:m.row,pair:p}))),
    prior_middle53_indices:old53,old_row_projection_reproduced:true,
    original_transition_model_calls:0,original_selector_calls:0,Lean_invocations:0,
    original22_join_performed:false,global_claim:false};
}
