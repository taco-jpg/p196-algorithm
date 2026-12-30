function checkWholeWordPacket(input,result,execution,api,sources,H,raw) {
 const checks=[],ck=(name,pass,details)=>{checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});if(!pass)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("result whole triple pin",eq(H.pin(raw),execution.result));
 ck("one invocation",execution.invocation_count===1||execution.invocations===1||execution.original_invocations===1);
 ck("original complete",result.status==="COMPLETE");
 ck("48 exact scopes",result.cases.length===48&&input.cases.length===48);
 ck("640 states",result.states.length===640);
 ck("12160 retained transitions",result.transitions.length===12160);
 ck("two first transitions",result.first_transitions.length===2);
 ck("97284 original local combinations",result.local_combinations===97284);
 ck("no full cycle",result.full_cycle_claim===false&&result.physical_replays===0);
 const rec=ref=>ref[0]===0?result.first_transitions[ref[1]]:result.transitions[ref[1]];
 for(let i=0;i<result.states.length;i++){
  const s=result.states[i];ck("state shape "+i,s.length===7&&s.slice(0,6).every(x=>x===0||x===1)&&s[6]>=0&&s[6]<=9);
 }
 for(let i=0;i<result.transitions.length;i++){
  const e=result.transitions[i];ck("retained edge identity/domain "+i,e.length===11&&e[0]>=0&&e[0]<640&&e[1]>=0&&e[1]<640&&e.slice(2,5).every(x=>Number.isInteger(x)&&x>=0&&x<=18)&&e.slice(5).every(x=>Number.isInteger(x)&&x>=0&&x<=9));
 }
 let have=0,missing=[];
 for(const c of result.cases){
  const original=input.cases.find(x=>x.id===c.id);
  ck("same fixed case "+c.id,original&&eq([c.base,c.prefixA,c.prefixB,c.prefixC],[original.base,original.prefixA,original.prefixB,original.prefixC]));
  ck("exact reported language "+c.id,c.status==="EXACT_EVENTUAL_LENGTH_LANGUAGE"&&c.eventual_cycle.period===1);
  if(!c.width23_witness){missing.push(c.id);ck("empty retained frontier "+c.id,c.prefix4_paths.length===0&&c.width3.length===0&&c.width4.length===0&&c.eventual_cycle.repeated_states.length===0);continue;}
  have++;const w=c.width23_witness,es=w.path.map(rec);
  ck("23 saved path edges "+c.id,es.length===23&&w.width===23&&w.path[0][0]===0&&w.path.slice(1).every(x=>x[0]===1));
  ck("actual path links "+c.id,es.slice(1).every((e,i)=>es[i][1]===e[0]));
  ck("retained A labels "+c.id,eq(w.A,es.map(e=>e[2])));
  ck("retained B labels "+c.id,eq(w.B,es.map(e=>e[3])));
  ck("delayed C plus scalar "+c.id,eq(w.C,es.slice(1).map(e=>e[4]).concat([w.closure.last_C])));
  ck("case prefix labels "+c.id,eq(w.A.slice(0,3),c.prefixA)&&eq(w.B.slice(0,3),c.prefixB)&&eq(w.C.slice(0,3),c.prefixC));
  ck("whole carry/digit lengths "+c.id,[w.low,w.high,w.low_digits,w.high_digits].every(x=>x.length===3&&x.every(q=>q.length===23)));
 }
 ck("42 saved witnesses",have===42);
 ck("six exact absent cases",eq(missing,[14,15,30,31,46,47]));
 const map=new Map(sources.map(s=>[s.path,s]));
 for(const s of sources)ck("whole source "+s.path,eq(H.pin(s.text),s.pin));
 for(const r of api.own.concat(api.called)){
  const s=map.get(r.source_file);ck("record whole source "+r.qualified_name,s&&eq(s.pin,r.source));
  const lo=r.span.start_byte,hi=r.span.end_byte;
  const bytes=H.utf8(s.text),full=H.utf8(r.full);
  ck("full record bytes "+r.qualified_name,eq(Array.from(bytes.slice(lo,hi)),Array.from(full)));
  ck("record reconstruction "+r.qualified_name,r.type+r.separator+r.body===r.full);
  for(const [k,v]of[["full",r.full],["type",r.type],["body",r.body]])ck(k+" record pin "+r.qualified_name,eq(H.pin(v),r[k+"_pin"]));
 }
 ck("eleven owned declarations",api.own.length===11);
 ck("four print audits",api.prints.length===4);
 ck("no prohibited proof placeholder",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(sources[0].text));
 return {schema:"p196-whole-row-71-73-static-custody-check-v1",status:"PASS",checks,counts:{checks:checks.length,own:api.own.length,called:api.called.length,sources:sources.length},operations:{saved_graph_and_labels_only:true,physical_predicate_calls:0,query_replays:0,lean_or_native:0},limitation:"This is author static custody and retained-label checking; not independent mathematical review or kernel acceptance."};
}