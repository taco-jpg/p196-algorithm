return function sharedNinePhases(input){
 const bits=[0,1],rows=[];
 for(const a of input.phases)for(const p of bits)for(const b of bits)for(let x=0;x<=18;x++)for(const xb of bits){
  const previous=a+9*p;if(Math.floor((previous+b)/10)!==p||Math.floor((x+xb)/10)!==b)continue;
  const xl=Math.floor((x+p)/10),w=(x+p)%10+(previous+b)%10;
  for(const wb of bits){if(Math.floor((w+wb)/10)!==1)continue;
   const wl=Math.floor(w/10),v=w%10+(w+wb)%10;
   for(const vb of bits){if(Math.floor((v+vb)/10)!==1)continue;
    const vl=Math.floor(v/10),s=v%10+(v+vb)%10;
    for(const sb of bits){if(Math.floor((s+sb)/10)!==1)continue;
     const sl=Math.floor((s+1)/10),m=(s+1)%10+(s+sb)%10;
     rows.push({base:a,previous_X:previous,previous_back_X:p,low_X:p,back_X:b,X:x,W:w,V:v,S:s,M:m,next_low:{X:xl,W:wl,V:vl,S:sl},next_back:{X:xb,W:wb,V:vb,S:sb}});
    }
   }
  }
 }
 const results=rows.map((r,index)=>{
  const a=r.base,b=r.back_X,l=r.next_low,d=r.next_back;
  const nine=r.W===9&&r.V===9&&r.S===9&&r.M===0&&r.X===9-a+9*b&&l.X===b&&l.W===0&&l.V===0&&l.S===1&&d.W===1&&d.V===1&&d.S===1;
  const exit14=r.W===14&&r.V===9&&r.S===9&&r.M===0&&r.X===14-a+9*b&&l.X===b&&l.W===1&&l.V===0&&l.S===1&&d.W===1&&d.V===1&&d.S===1;
  const common17=a===7&&r.W===17&&r.X===9&&r.previous_back_X===0&&b===1&&d.X===1&&l.X===0&&l.W===1&&l.V===1&&l.S===1;
  const exit170=common17&&r.V===14&&r.S===9&&r.M===0&&d.W===0&&d.V===1&&d.S===1;
  const exit17p=common17&&r.V===15&&r.S===10+d.V&&r.M===1+2*d.V+d.S&&d.W===1;
  return{index,base:a,classification:nine?"nine":exit14?"exit14":exit170?"exit17_zero":exit17p?"exit17_positive":"UNKNOWN",pass:(a<=3?nine:nine||exit14||exit170||exit17p)&&r.M<=4};
 });
 if(results.some(r=>!r.pass))throw Error("Shared phase formula failed");
 const initial7=input.initial_phase7.every(r=>r.X7===7+9*r.six.back7.X&&r.low8.X===r.six.back7.X&&r.low8.W===0&&r.low8.V===0&&r.low8.S===1&&r.back8.W===1&&r.back8.V===1&&r.back8.S===1);
 const initial6=input.initial_phase6.every(a=>{const r=a.prior;return r.X7===6+9*r.six.back7.X&&r.low8.X===r.six.back7.X&&r.low8.W===0&&r.low8.V===0&&r.low8.S===1&&r.back8.W===1&&r.back8.V===1&&r.back8.S===1;});
 if(!initial7||!initial6)throw Error("Initial phase interface");
 return{schema:"p196-shared-six-seven-nine-phase-data-v1",counts:Object.fromEntries(input.phases.map(a=>[a,{total:rows.filter(r=>r.base===a).length,classes:Object.fromEntries(["nine","exit14","exit17_zero","exit17_positive"].map(c=>[c,results.filter(r=>r.base===a&&r.classification===c).length]))}])),initial:{phase7:input.initial_phase7.length,phase6:input.initial_phase6.length,verified:initial7&&initial6},rows,checks:results,qualification:input.qualification};
};