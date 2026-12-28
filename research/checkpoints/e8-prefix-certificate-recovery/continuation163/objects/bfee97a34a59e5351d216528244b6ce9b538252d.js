(function evaluate(input) {
  "use strict";
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const rotate=(xs,k)=>xs.slice(k).concat(xs.slice(0,k));
  const phase=t=>t%304;
  const shift=t=>Math.floor(10*phase(t)/76)%8;
  const word=t=>rotate(phase(t)%2===0?input.literals.even_word:input.literals.odd_word,shift(t));
  const low=t=>(phase(t)%2===0?input.literals.even_low:input.literals.odd_low)[shift(t)];
  const rotationHigh=t=>(phase(t)%2===0?input.literals.even_high:input.literals.odd_high)[shift(t)];
  function scan(xs,c) {
    const carries=[c], digits=[];
    for(const a of xs){digits.push((a+c)%10);c=Math.floor((a+c)/10);carries.push(c);}
    return {digits,carries,exit:c};
  }
  function rightFrame(t) {
    const f=JSON.parse(JSON.stringify(input.physical_frames[t%76]));
    const hw=scan(word(t).slice().reverse(),rotationHigh(t)).digits.reverse();
    const ha=hw[hw.length-1], nw=word((t+1)%304), vp=nw[nw.length-1];
    f.lowIn=low(t); f.highLeft0=Array(f.highLeft0.length).fill(ha);
    f.highLeft1=Array(f.highLeft1.length).fill(ha);
    f.prefix0=true;f.prefix1=true;f.targetLeft=Array(f.targetLeft.length).fill(vp);
    return f;
  }
  const ports={word8:word(8),word9:word(9),low8:low(8),low9:low(9),
    exit8:scan(word(8),low(8)).exit,exit9:scan(word(9),low(9)).exit,previous8:word(8)[7]};
  const portCheck=ports.exit8===input.preimage.low8_cap_first &&
    ports.exit9===input.preimage.low9_cap_first && ports.previous8===input.preimage.bulk8_previous;
  const fields=["v","u","p","z","r","l1","l2","l3","hz","hp","hu","hv","a","b","q","y","e9","antecedent"];
  const preimageCases=[],solutions=[];
  for(let v=0;v<=input.preimage.v_bound;v++)for(let u=0;u<=input.preimage.u_bound;u++)
  for(let p=0;p<=input.preimage.p_bound;p++)for(const z of input.preimage.z_values)for(const r of input.preimage.r_values){
    const l1=Math.floor((v+input.preimage.low8_cap_first)/10),l2=Math.floor((u+l1)/10),l3=Math.floor((p+l2)/10);
    const hz=Math.floor((z+r)/10),hp=Math.floor((p+hz)/10),hu=Math.floor((u+hp)/10),hv=Math.floor((v+hu)/10);
    const a=(v+input.preimage.low8_cap_first)%10+(input.preimage.bulk8_previous+hv)%10;
    const b=(u+l1)%10+(v+hu)%10,q=(p+l2)%10+(u+hp)%10,y=(z+l3)%10+(p+hz)%10;
    const e9=Math.floor((b+Math.floor((a+input.preimage.low9_cap_first)/10))/10);
    const antecedent=y===10&&((q===13&&e9===1)||(q===14&&e9===0)||q===18);
    const row=[v,u,p,z,r,l1,l2,l3,hz,hp,hu,hv,a,b,q,y,e9,antecedent];
    preimageCases.push(row);if(antecedent)solutions.push(row);
  }
  const triples=[...new Set(solutions.map(x=>JSON.stringify(x.slice(12,15))))].map(JSON.parse)
    .sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);
  function step(t,cap){
    const w=word(t),Q=w.concat(cap),f=rightFrame(t),ls=scan(Q,f.lowIn),rs=scan(Q.slice().reverse(),f.highIn);
    const lh=ls.exit===0?f.lowHead0:f.lowHead1,hl=rs.exit===0?f.highLeft0:f.highLeft1;
    const hr=ls.exit===0?f.highRight0:f.highRight1;
    const left=ls.digits.concat(lh),right=hl.concat(rs.digits.slice().reverse(),hr);
    const window=left.slice(0,Math.min(left.length,right.length)).map((a,i)=>a+right[i]);
    const crop=f.targetLeft.length,N=8+input.scope.width;
    const Z=window.slice(crop,crop+N),nextWord=word(t+1);
    const checks={
      source_bounded:Q.every(a=>Number.isInteger(a)&&0<=a&&a<=18),
      prefix_guard:(rs.exit===0?f.prefix0:f.prefix1)===true,
      suffix_guard:(ls.exit===0?f.suffix0:f.suffix1)===true,
      window_length:window.length===crop+N+f.targetRight.length,
      target_left:eq(window.slice(0,crop),f.targetLeft),
      target_right:eq(window.slice(crop+N),f.targetRight),
      target_bulk:eq(Z.slice(0,8),nextWord),
      target_bounded:Z.every(a=>Number.isInteger(a)&&0<=a&&a<=18)
    };
    return {phase:t,source_cap:cap,source_row:Q,frame:f,low_scan:ls,reverse_scan:rs,
      low_window:left,high_window:right,window,target_row:Z,target_cap:Z.slice(8),
      expected_next_word:nextWord,checks,accepted:Object.values(checks).every(Boolean)};
  }
  const continuations=[];
  for(const triple of triples){
    const initial=triple.concat([input.scope.phase9_fifth_last],input.scope.phase9_last_four);
    let cap=initial.slice();const trace=[];
    for(let t=input.scope.start_phase;t<=input.scope.last_phase_inclusive;t++){
      const row=step(t,cap);trace.push(row);if(!row.accepted)break;cap=row.target_cap;
    }
    continuations.push({initial,trace,first_failure:trace.find(x=>!x.accepted)?.phase??null,
      failed_checks:trace.filter(x=>!x.accepted).flatMap(x=>Object.entries(x.checks).filter(y=>!y[1]).map(y=>y[0]))});
  }
  return {schema:"p196.e8-width-eight-phase-nine-ten-finite-result.v1",status:"COMPUTATIONAL_ONLY_UNCOMPILED",
    ports,portCheck,preimage_case_count:preimageCases.length,fields,preimageCases,solution_count:solutions.length,
    solutions,triples,continuations,
    all_declared_paths_fail:continuations.every(x=>x.first_failure!==null),
    runtime_or_original_actions:0,actual_return_constructed:false};
})

