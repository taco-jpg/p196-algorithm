return function analyzeZeroTail(i){
 const bits=[0,1],rows=[];
 if(i.initial_rows.length!==4)throw Error("Exact four retained boundary states required");
 for(const phase of i.phases)for(const r of bits)for(const b of bits)for(let x=0;x<=18;x++)for(const xn of bits){
  const previous=phase.previous_base+9*r;
  if(Math.floor((previous+b)/10)!==r)continue;
  if(Math.floor((x+xn)/10)!==b)continue;
  const lowX=Math.floor((x+r)/10),w=(x+r)%10+(previous+b)%10;
  for(const wb of bits){if(Math.floor((w+wb)/10)!==1)continue;
   const lowW=Math.floor(w/10),v=w%10+(w+wb)%10;
   for(const vb of bits){if(Math.floor((v+vb)/10)!==1)continue;
    const lowV=Math.floor(v/10),s=v%10+(v+vb)%10;
    for(const sb of bits){if(Math.floor((s+sb)/10)!==1)continue;
     const lowS=Math.floor((s+1)/10),m=(s+1)%10+(s+sb)%10;
     rows.push({phase:phase.label,base:phase.previous_base,previous_X:previous,previous_back_X:r,low_X:r,back_X:b,X:x,W:w,V:v,S:s,M:m,next_low:{X:lowX,W:lowW,V:lowV,S:lowS},next_back:{X:xn,W:wb,V:vb,S:sb}});
    }
   }
  }
 }
 const phase7=rows.filter(x=>x.base===7),phase2=rows.filter(x=>x.base===2);
 const cls=r=>r.W===9?"nine":r.W===14?"exit14":r.W===17&&r.V===14?"exit17_zero":r.W===17&&r.V===15?"exit17_positive":"unclassified";
 const predicates={
  phase7_complete_rows:phase7.every(r=>["nine","exit14","exit17_zero","exit17_positive"].includes(cls(r))),
  nine_phase7:phase7.filter(r=>r.W===9).every(r=>r.V===9&&r.S===9&&r.M===0&&r.X===2+9*r.back_X&&r.next_low.X===r.back_X&&r.next_low.W===0&&r.next_low.V===0&&r.next_low.S===1&&r.next_back.W===1&&r.next_back.V===1&&r.next_back.S===1),
  exit14:phase7.filter(r=>r.W===14).every(r=>r.V===9&&r.S===9&&r.M===0&&r.X===7+9*r.back_X&&r.next_low.X===r.back_X&&r.next_low.W===1&&r.next_low.V===0&&r.next_low.S===1&&r.next_back.W===1&&r.next_back.V===1&&r.next_back.S===1),
  exit17_zero:phase7.filter(r=>r.W===17&&r.V===14).every(r=>r.X===9&&r.previous_back_X===0&&r.back_X===1&&r.next_back.X===1&&r.next_low.X===0&&r.S===9&&r.M===0&&r.next_low.W===1&&r.next_low.V===1&&r.next_low.S===1&&r.next_back.W===0&&r.next_back.V===1&&r.next_back.S===1),
  exit17_positive:phase7.filter(r=>r.W===17&&r.V===15).every(r=>r.X===9&&r.previous_back_X===0&&r.back_X===1&&r.next_back.X===1&&r.next_low.X===0&&r.S===10+r.next_back.V&&r.M===1+2*r.next_back.V+r.next_back.S&&r.next_low.W===1&&r.next_low.V===1&&r.next_low.S===1&&r.next_back.W===1),
  phase2_forced_nine:phase2.every(r=>r.W===9&&r.V===9&&r.S===9&&r.M===0&&r.X===7+9*r.back_X&&r.next_low.X===r.back_X&&r.next_low.W===0&&r.next_low.V===0&&r.next_low.S===1&&r.next_back.W===1&&r.next_back.V===1&&r.next_back.S===1),
  M_next_bounded:phase7.every(r=>r.M<=4),
  retained_initial_phase:i.initial_rows.every(r=>r.X7===7+9*r.six.back7.X&&r.low8.X===r.six.back7.X&&r.low8.W===0&&r.low8.V===0&&r.low8.S===1&&r.back8.W===1&&r.back8.V===1&&r.back8.S===1)
 };
 if(Object.values(predicates).some(x=>!x))throw Error("A symbolic phase claim failed");
 return{schema:"p196-group3-zero-tail-local-data-v1",scope:i.scope,input_source:i.source_packet,counts:{phase7:phase7.length,phase2:phase2.length,groups:Object.fromEntries(["nine","exit14","exit17_zero","exit17_positive"].map(k=>[k,phase7.filter(r=>cls(r)===k).length]))},claims:predicates,phase7,phase2,local_escape_examples:{zero_but_not_nine:phase7.find(r=>r.W===14),positive_exit:phase7.find(r=>r.M>0)},qualification:i.qualification};
};