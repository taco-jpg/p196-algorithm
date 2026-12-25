function neutralRightWidth5ReturnBlock(load,store,sha256,a){
"use strict";
const assert=(p,m)=>{if(!p)throw Error(m);},same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
const input=load("p196_neutral_right5_input"),src=load("p196_neutral_right5_query_source"),claim=load("p196_neutral_right5_external_claim");
assert(claim&&claim.status==="CLAIMED_NEVER_AUTO_RETRY","Permanent external claim required");
const input_sha256=sha256(JSON.stringify(input,null,2)+"\n"),source_sha256=sha256(src);
assert(claim.input_sha256===input_sha256&&claim.source_sha256===source_sha256,"Exact frozen source and input");
assert(Number.isInteger(a)&&0<=a&&a<=18,"Frozen unique block");
assert(load("p196_neutral_right5_attempt_"+a)===undefined,"No repeated block");
if(a>0){
 const previous=load("p196_neutral_right5_external_batch_"+(a-1));
 assert(previous&&previous.status==="EXACT_ACTUAL_BYTES_READ_BACK"&&previous.block_a===a-1&&
  previous.input_sha256===input_sha256&&previous.source_sha256===source_sha256&&previous.completed_roots===228,
  "Previous block must be externally preserved before this block");
}
const frames=load("p196_root_right_finite_frames76");
assert(frames.length===76&&sha256(JSON.stringify(frames)+"\n")===input.frames_sha256,"Original frames exact");
assert(input.a_min===0&&input.a_max===18&&input.e_min===0&&input.e_max===18&&
 same(input.third,[1,3,5,10,12,14])&&same(input.penultimate,[1,10])&&input.last===4&&
 input.blocks===19&&input.candidates_per_block===228&&input.total_candidates===4332&&
 input.start_phase===0&&input.edge_limit_exclusive===228,"Frozen new finite sector");
const checkpoint=load("p196_math_progress03_checkpoint");
assert(sha256(checkpoint)===input.protected_checkpoint_sha256,"Whole current checkpoint protected");
const started_ms=Date.now();let completed_roots=0,transition_calls=0;
const base={source_sha256,input_sha256,claim_commit:claim.commit,block_a:a,started_ms};
store("p196_neutral_right5_attempt_"+a,{schema:"p196-neutral-right5-block-attempt-v1",...base,status:"RUNNING",completed_roots,transition_calls});
const norm=(xs,c)=>{const digits=[],carries=[c];for(const x of xs){const y=x+c;digits.push(y%10);c=Math.floor(y/10);carries.push(c);}return{digits,carries,exit:c};};
const records=[],histogram={};
for(let e=0;e<=18;e++)for(const d of input.third)for(const u of input.penultimate){
 const root=[a,e,d,u,4],root_index=records.length,global_root_index=228*a+root_index,trace=[];let R=root.slice(),outcome=null;
 for(let t=0;t<228;t++){
  assert(R.length===5&&R.every(x=>Number.isInteger(x)&&0<=x&&x<=18),"Current free source");
  const f=frames[t%76],high_free=norm(R.slice().reverse(),f.highIn),c=1-high_free.exit;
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
  store("p196_neutral_right5_active_root_"+a,{root_index,global_root_index,root,trace});
  store("p196_neutral_right5_attempt_"+a,{schema:"p196-neutral-right5-block-attempt-v1",...base,status:"RUNNING",completed_roots,transition_calls,root_index});
  if(!accepted){outcome={kind:"ORIGINAL_RIGHT_EDGE_REJECTED",failed_phase:t,successful_edges:t,failed_guards:Object.entries(tests).filter(x=>!x[1]).map(x=>x[0])};break;}
  R=next;
 }
 if(outcome===null)outcome={kind:same(R,root)?"RETURNED_228":"FULL228_NOT_RETURNED",row228:R.slice(),return_equal:same(R,root),left_compatibility_proved:false};
 const rec={root_index,global_root_index,root,trace,outcome};records.push(rec);
 store("p196_neutral_right5_root_"+global_root_index,rec);
 const key=outcome.kind==="ORIGINAL_RIGHT_EDGE_REJECTED"?String(outcome.failed_phase):outcome.kind;
 histogram[key]=(histogram[key]||0)+1;completed_roots++;
}
assert(checkpoint===load("p196_math_progress03_checkpoint"),"Protected complete physical state unchanged");
const result={schema:"p196-neutral-right5-return-block-actual-v1",status:"COMPLETED_ONCE",...base,completed_roots,transition_calls,histogram,records,returned:records.filter(r=>r.outcome.kind==="RETURNED_228").map(r=>({root_index:r.root_index,global_root_index:r.global_root_index,root:r.root})),full228_not_returned:records.filter(r=>r.outcome.kind==="FULL228_NOT_RETURNED").map(r=>({root_index:r.root_index,global_root_index:r.global_root_index,root:r.root,row228:r.outcome.row228})),seconds:(Date.now()-started_ms)/1000,proof_status:"COMPUTATIONAL_ONLY_PENDING_LEAN",physical_frontiers_unchanged:true,P196_verdict:"UNRESOLVED"};
store("p196_neutral_right5_actual_"+a,result);
store("p196_neutral_right5_attempt_"+a,{schema:"p196-neutral-right5-block-attempt-v1",...base,status:"COMPLETED",completed_roots,transition_calls,actual_sha256:sha256(JSON.stringify(result)+"\n")});
return result;
}
