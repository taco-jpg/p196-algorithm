function neutralRightWidth4FirstWindow(load,store,sha256){
"use strict";
const assert=(p,m)=>{if(!p)throw Error(m);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const input=load("p196_neutral_right4_input"),src=load("p196_neutral_right4_query_source"),claim=load("p196_neutral_right4_external_claim");
assert(claim&&claim.status==="CLAIMED_NEVER_AUTO_RETRY","Permanent external claim required");
assert(claim.input_sha256===sha256(JSON.stringify(input,null,2)+"\n")&&claim.source_sha256===sha256(src),"Exact frozen source and input");
assert(load("p196_neutral_right4_attempt")===undefined,"No repeated invocation");
const frames=load("p196_root_right_finite_frames76");
assert(frames.length===76&&sha256(JSON.stringify(frames)+"\n")===input.frames_sha256,"Original frames exact");
assert(input.e_min===0&&input.e_max===18&&same(input.third,[1,3,5,10,12,14])&&same(input.penultimate,[1,10])&&input.last===4&&input.candidate_count===228&&input.start_phase===0&&input.edge_limit_exclusive===12,"Frozen new finite sector");
const checkpoint=load("p196_math_progress03_checkpoint");
assert(sha256(checkpoint)===input.protected_checkpoint_sha256,"Whole current checkpoint protected");
const started_ms=Date.now();let completed_roots=0,transition_calls=0;
const base={schema:"p196-neutral-right4-attempt-v1",source_sha256:claim.source_sha256,input_sha256:claim.input_sha256,claim_commit:claim.commit,started_ms};
store("p196_neutral_right4_attempt",{...base,status:"RUNNING",completed_roots,transition_calls});
const norm=(xs,c)=>{const digits=[],carries=[c];for(const x of xs){const y=x+c;digits.push(y%10);c=Math.floor(y/10);carries.push(c);}return{digits,carries,exit:c};};
const records=[],histogram={};
for(let e=0;e<=18;e++)for(const d of input.third)for(const u of input.penultimate){
 const root=[e,d,u,4],root_index=records.length,trace=[];let R=root.slice(),outcome=null;
 for(let t=0;t<12;t++){
  assert(R.length===4&&R.every(x=>Number.isInteger(x)&&0<=x&&x<=18),"Current free source");
  const f=frames[t],high_free=norm(R.slice().reverse(),f.highIn),c=1-high_free.exit;
  assert(c===0||c===1,"Actual opposition fixes a binary transmitted inlet");
  const Q=[9,9].concat(R),lo=norm(Q,c),hi=norm(Q.slice().reverse(),f.highIn);
  const low=lo.digits.concat(f["lowHead"+lo.exit]);
  const high=Array(f.highLeft0.length).fill(9*c).concat(hi.digits.slice().reverse(),f["highRight"+lo.exit]);
  assert(low.length===Q.length+1&&high.length===low.length,"Full physical window dimensions");
  const window=low.map((x,i)=>x+high[i]),left=Array(f.targetLeft.length).fill(9),right=f.targetRight;
  const cropped=window.slice(left.length,left.length+Q.length),next=cropped.slice(2);
  const tests={bounds:Q.every(x=>0<=x&&x<=18),prefix:true,full_window:same(window,left.concat([9,9],next,right)),suffix:f["suffix"+lo.exit]===true};
  const accepted=Object.values(tests).every(Boolean);
  trace.push({phase:t,source:R.slice(),physical_source:Q,high_free,transmitted_carry:c,low:lo,high:hi,window,target_left:left,target_right:right,cropped,next:accepted?next:null,tests,accepted});
  transition_calls++;
  store("p196_neutral_right4_active_root",{root_index,root,trace});
  store("p196_neutral_right4_attempt",{...base,status:"RUNNING",completed_roots,transition_calls,root_index});
  if(!accepted){outcome={kind:"ORIGINAL_RIGHT_EDGE_REJECTED",failed_phase:t,successful_edges:t,failed_guards:Object.entries(tests).filter(x=>!x[1]).map(x=>x[0])};break;}
  R=next;
 }
 if(outcome===null)outcome={kind:"FIRST12_SURVIVED_ONLY",row12:R.slice(),full_return_claimed:false};
 const rec={root_index,root,trace,outcome};records.push(rec);
 store("p196_neutral_right4_root_"+root_index,rec);
 const key=outcome.kind==="ORIGINAL_RIGHT_EDGE_REJECTED"?String(outcome.failed_phase):"SURVIVED_12";
 histogram[key]=(histogram[key]||0)+1;completed_roots++;
}
assert(checkpoint===load("p196_math_progress03_checkpoint"),"Protected complete physical state unchanged");
const result={schema:"p196-neutral-right4-first-window-actual-v1",status:"COMPLETED_ONCE",...base,completed_roots,transition_calls,histogram,records,survivors:records.filter(r=>r.outcome.kind==="FIRST12_SURVIVED_ONLY").map(r=>({root_index:r.root_index,root:r.root,row12:r.outcome.row12})),seconds:(Date.now()-started_ms)/1000,proof_status:"COMPUTATIONAL_ONLY_PENDING_LEAN",physical_frontiers_unchanged:true,P196_verdict:"UNRESOLVED"};
store("p196_neutral_right4_actual",result);
store("p196_neutral_right4_attempt",{...base,status:"COMPLETED",completed_roots,transition_calls,actual_sha256:sha256(JSON.stringify(result)+"\n")});
return result;
}
