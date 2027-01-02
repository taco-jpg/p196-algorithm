function checkP53Cut59(data) {
  const findings=[], checks=[];
  function check(label,ok){checks.push({label,pass:!!ok});if(!ok)findings.push(label);}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const next=(s,q,h)=>({overflow:s.overflow,low:Math.floor((q+s.low)/10),high:h,delay:s.overflow===0?-1:(q+h)%10,started:true});
  const transition=(s,q,t)=>q<=18&&(s.started||q>0)&&t.high<=1&&Math.floor((q+t.high)/10)===s.high&&eq(t,next(s,q,t.high));
  const emit=(s,q,h)=>s.overflow===0?(q+s.low)%10+(q+h)%10:(q+s.low)%10+Math.max(s.delay,0);
  check("period is twelve",data.period===12);
  check("cut length is fifty nine",data.length===59);
  check("thirteen complete prefix lists",data.prefixes.length===13);
  check("twelve complete edge traces",data.edges.length===12);
  for(let j=0;j<13;j++)check("prefix length "+j,data.prefixes[j].length===59);
  check("literal prefix return",eq(data.prefixes[0],data.prefixes[12]));
  for(const e of data.edges){
    check("binary overflow "+e.phase,e.overflow===0||e.overflow===1);
    check("full state trace "+e.phase,e.states.length===60);
    check("exact initial state "+e.phase,eq(e.states[0],{overflow:e.overflow,low:0,high:e.overflow,delay:e.overflow===0?-1:1,started:false}));
    check("input placement "+e.phase,eq(e.input,data.prefixes[e.phase]));
    check("output placement "+e.phase,eq(e.output,data.prefixes[e.phase+1]));
    check("exact endpoint "+e.phase,eq(e.port,e.states[59]));
    for(let q=0;q<59;q++){
      check("Transition "+e.phase+":"+q,transition(e.states[q],e.input[q],e.states[q+1]));
      check("emit "+e.phase+":"+q,emit(e.states[q],e.input[q],e.states[q+1].high)===e.output[q]);
    }
    check("nine self-loop Transition "+e.phase,transition(e.port,9,e.port));
    check("nine self-loop emit "+e.phase,emit(e.port,9,e.port.high)===9);
    check("original input column at cut "+e.phase,e.raw_input_at_cut===9);
    check("original output column at cut "+e.phase,e.raw_output_at_cut===9);
  }
  return {schema:"P53_CUT59_FIXED_DATA_CHECKS_V1",status:"EXACT_INTEGER_JAVASCRIPT_CHECKS_ONLY_NOT_LEAN",comparisons:checks.length,findings,checks};
}
