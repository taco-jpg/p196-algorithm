function originalWidth5Suffix3FiniteSector(load,store,sha256) {
 "use strict";
 const a=(p,m)=>{if(!p)throw Error(m);},equal=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const input=load("p196_original_width5_suffix3_input"),source=load("p196_original_width5_suffix3_query_source");
 const inputText=JSON.stringify(input,null,2)+"\n",intent=load("p196_original_width5_suffix3_intent");
 a(intent&&intent.schema==="p196-original-width5-suffix3-first-only-intent-v1","immutable first-only intent");
 a(intent.input_sha256===sha256(inputText)&&intent.source_sha256===sha256(source),"exact input and source");
 a(!load("p196_original_width5_suffix3_actual_attempt"),"never repeat started/completed query");
 a(input.start_phase===0&&input.edge_limit_exclusive===76&&input.phase_table_modulo===false,"literal first76 only");
 const frames=load("p196_cloud_frames76");
 a(sha256(JSON.stringify(frames)+"\n")===input.frames_sha256&&frames.length===76,"checked original frames");
 for(const [k,h] of [["p196_original_next_seam_source",input.canonical_next_seam_sha256],["p196_original_width_four_frames_source",input.canonical_frames_source_sha256],["p196_original_width_four_execution_source",input.canonical_frame_execution_sha256]])a(sha256(load(k))===h,"canonical arithmetic "+k);
 a(equal(input.heads,[8,17,18])&&input.second_min===0&&input.second_max===18&&equal(input.third,[1,3,5,10,12,14])&&equal(input.penultimate,[1,10])&&input.last===4,"exact finite root sector");
 const roots=[];
 for(const h of input.heads)for(let b=0;b<=18;b++)for(const d of input.third)for(const u of input.penultimate)roots.push([h,b,d,u,4]);
 a(roots.length===684&&input.candidate_count===684&&new Set(roots.map(JSON.stringify)).size===684,"exact unique candidate set");
 a(!roots.some(q=>equal(q,input.existing_original_single_root.root)),"old original root is disjoint");
 const cpText=load("p196_authoritative_public_checkpoint_text");
 a(sha256(cpText)===input.protected_current_checkpoint_sha256,"entire protected current checkpoint");
 const started_ms=Date.now();
 let transition_calls=0,completed_roots=0,active_root_index=null;
 const attemptBase={schema:"p196-original-width5-suffix3-actual-attempt-v1",input_sha256:sha256(inputText),source_sha256:sha256(source),intent_sha256:sha256(JSON.stringify(intent,null,2)+"\n"),started_ms};
 store("p196_original_width5_suffix3_actual_attempt",{...attemptBase,status:"RUNNING",completed_roots,transition_calls,active_root_index});
 const normalize=(xs,inlet)=>{let c=inlet;const digits=[],carries=[inlet];for(const x of xs){const n=x+c;digits.push(n%10);c=Math.floor(n/10);carries.push(c);}return{digits,exit:c,carries};};
 const outcomes=[],histogram={};
 for(let rootIndex=0;rootIndex<roots.length;rootIndex++){
   const root=roots[rootIndex];let Q=root.slice(),outcome=null;const trace=[];
   active_root_index=rootIndex;
   store("p196_original_width5_suffix3_active_root",{root_index:rootIndex,root,trace:[]});
   store("p196_original_width5_suffix3_actual_attempt",{...attemptBase,status:"RUNNING",completed_roots,transition_calls,active_root_index});
   for(let t=0;t<76;t++){
     const f=frames[t];a(f&&f.move>=0&&f.move<=1,"literal frame");
     a(Q.length===5&&Q.every(x=>Number.isInteger(x)&&x>=0&&x<=18),"actual source bounds/width");
     const lo=normalize(Q,f.lowIn),hi=normalize(Q.slice().reverse(),f.highIn);
     a((lo.exit===0||lo.exit===1)&&(hi.exit===0||hi.exit===1),"actual binary carries");
     const low=lo.digits.concat(f["lowHead"+lo.exit]);
     const high=f["highLeft"+hi.exit].concat(hi.digits.slice().reverse(),f["highRight"+lo.exit]);
     a(low.length===Q.length+1&&high.length===low.length,"physical window dimensions");
     const window=low.map((x,i)=>x+high[i]);
     const tests={bounds:true,prefix:f["prefix"+hi.exit]===true,left:equal(window.slice(0,f.move),f.targetLeft),right:equal(window.slice(f.move+Q.length),f.targetRight),suffix:f["suffix"+lo.exit]===true};
     const accepted=Object.values(tests).every(Boolean),next=accepted?window.slice(f.move,f.move+Q.length):null;
     trace.push({phase:t,source:Q.slice(),low:lo,high:hi,window,tests,accepted,next});
     transition_calls++;
     store("p196_original_width5_suffix3_active_root",{root_index:rootIndex,root,trace});
     store("p196_original_width5_suffix3_actual_attempt",{...attemptBase,status:"RUNNING",completed_roots,transition_calls,active_root_index});
     if(!accepted){outcome={kind:"ORIGINAL_EDGE_REJECTED",failed_phase:t,successful_edges:t,failed_guards:Object.entries(tests).filter(x=>!x[1]).map(x=>x[0]),source:Q.slice()};break;}
     a(next.length===5,"preserved original width");Q=next;
   }
   if(outcome===null)outcome={kind:"FIRST76_SURVIVED_ONLY",successful_edges:76,row76:Q.slice(),first228_established:false};
   const record={root_index:rootIndex,root,trace,transition_calls:trace.length,outcome};
   store("p196_original_width5_suffix3_root_"+rootIndex,record);
   outcomes.push({root_index:rootIndex,root,transition_calls:trace.length,outcome,record_sha256:sha256(JSON.stringify(record)+"\n")});
   const hk=outcome.kind==="ORIGINAL_EDGE_REJECTED"?String(outcome.failed_phase):"SURVIVED_76";histogram[hk]=(histogram[hk]||0)+1;
   completed_roots++;
   store("p196_original_width5_suffix3_progress",{completed_roots,transition_calls,histogram,outcomes});
 }
 a(load("p196_authoritative_public_checkpoint_text")===cpText,"entire physical frontier and checkpoint untouched");
 const survivors=outcomes.filter(x=>x.outcome.kind!=="ORIGINAL_EDGE_REJECTED");
 const result={schema:"p196-original-width5-suffix3-actual-v1",status:"COMPLETED_ONCE",input_sha256:sha256(inputText),source_sha256:sha256(source),candidate_count:roots.length,completed_roots,transition_calls,histogram,survivors,outcomes,proof_status:"COMPUTATIONAL_ONLY_PENDING_LEAN_KERNEL",original_full_word_scope:true,first76_only:true,original_carries:true,physical_frontiers_unchanged:true,P196_verdict:"UNRESOLVED",seconds:(Date.now()-started_ms)/1000};
 store("p196_original_width5_suffix3_actual",result);
 store("p196_original_width5_suffix3_actual_attempt",{...attemptBase,status:"COMPLETED",completed_roots,transition_calls,active_root_index:null,actual_sha256:sha256(JSON.stringify(result)+"\n")});
 return result;
}