"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto"),root=__dirname;
const read=p=>JSON.parse(fs.readFileSync(path.join(root,p),"utf8"));
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=p=>[p.V,p.K,p.x,p.y].join(",");
const pin=b=>({git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex"),bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex")});
const fingerprint=x=>pin(Buffer.from(JSON.stringify(x)));
const D=read("RESULT_DATA.json"),G=read("inputs/prefix_dag.json"),B=read("inputs/one_column.json"),J=read("inputs/one_column_increment_and_retained144.json"),I=read("inputs/incoming_inverse.json"),boundary=read("BOUNDARY.json"),receipt=read("EXECUTION_RECEIPT.json");
const groups={},failures=[],details={records:[],decisions:[],levels:[],forced_levels:[],input_levels:[]};
function check(g,p,d){const s=groups[g]||(groups[g]={checks:0,passed:0,failed:0});s.checks++;if(p)s.passed++;else{s.failed++;failures.push({group:g,detail:d});}}
const nat=(x,n)=>Number.isSafeInteger(x)&&x>=0&&x<n,maskMax=(1<<19)-1,mask=x=>nat(x,1<<19),pop=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
for(const [name,p]of Object.entries(boundary.inputs)){const f="inputs/"+name+(name==="scalar_spec"?".lean.txt":".json");check("exact_input_identity",same(pin(fs.readFileSync(path.join(root,f))),p),name);}
check("exact_program_identity",same(pin(fs.readFileSync(path.join(root,"PROGRAM.js.txt"))),boundary.program));
check("exact_output_identity",same(pin(fs.readFileSync(path.join(root,"RESULT_DATA.json"))),receipt.data));
check("receipt_counts",same(D.counts,receipt.counts));
check("receipt_exclusions",same(D.new_excluded_parameters,receipt.new_excluded_parameters));
check("complete_computational_scope",D.complete===true&&D.stopped===null&&D.status==="COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED");
check("scope_qualification",D.qualification===receipt.qualification&&boundary.scope.width_at_least===14&&boundary.scope.last_phase===53);
const stages=new Map(G.source_stages.filter(s=>s.phase>=22&&s.phase<=53).map(s=>[s.phase,s])),out=new Map();
check("32_exact_source_stages",stages.size===32&&Array.from(stages.keys()).every((s,i)=>s===22+i));
let edgeCount=0;
for(let t=22;t<=53;t++){
 const s=stages.get(t),depth=12-Math.floor((t-21)/4);
 check("natural_depth_schedule",s.states.every(q=>q.length===depth),{phase:t,depth});
 for(let i=0;i<s.states.length;i++)check("saved_row_domain",s.states[i].every(x=>nat(x,19)),{phase:t,row:i});
 if(t===22)continue;
 const prior=stages.get(t-1),m=new Map();
 for(const [i,c,j]of s.edges){check("saved_edge_indices",nat(i,prior.states.length)&&nat(c,2)&&nat(j,s.states.length),{phase:t,i,c,j});check("saved_edge_determinism",!m.has(2*i+c),{phase:t,i,c});m.set(2*i+c,j);edgeCount++;}
 out.set(t-1,m);
}
const base=new Map(B.levels.map(l=>[l.phase,l])),delta=new Map(J.memo_extension.map(l=>[l.phase,l])),one=new Map();
let baseVisited=0,baseLive=0,addedVisited=0,addedLive=0,mergedVisited=0;
for(let t=22;t<=53;t++){
 const b=base.get(t),d=delta.get(t),n=stages.get(t).states.length;
 check("one_column_array_lengths",b&&d&&[b.visited,b.live,b.witness_eta_one,b.prior_dead,d.visited_added,d.live_added,d.witness_eta_one_added].every(a=>a.length===n),{phase:t,n});
 const v=[],l=[];let bv=0,bl=0,av=0,al=0;
 for(let i=0;i<n;i++){
  check("one_column_mask_domain",[b.visited[i],b.live[i],b.witness_eta_one[i],b.prior_dead[i],d.visited_added[i],d.live_added[i],d.witness_eta_one_added[i]].every(mask),{phase:t,i});
  check("one_column_mask_subsets",(b.live[i]&~b.visited[i])===0&&(b.witness_eta_one[i]&~b.live[i])===0&&(b.prior_dead[i]&~b.visited[i])===0&&(b.prior_dead[i]&b.live[i])===0,{phase:t,i});
  check("delta_mask_subsets",(d.live_added[i]&~d.visited_added[i])===0&&(d.witness_eta_one_added[i]&~d.live_added[i])===0,{phase:t,i});
  check("disjoint_memo_extension",(b.visited[i]&d.visited_added[i])===0,{phase:t,i});
  v[i]=b.visited[i]|d.visited_added[i];l[i]=b.live[i]|d.live_added[i];bv+=pop(b.visited[i]);bl+=pop(b.live[i]);av+=pop(d.visited_added[i]);al+=pop(d.live_added[i]);
 }
 baseVisited+=bv;baseLive+=bl;addedVisited+=av;addedLive+=al;mergedVisited+=v.reduce((a,x)=>a+pop(x),0);one.set(t,{v,l});
 details.input_levels.push({phase:t,rows:n,base_visited:bv,base_live:bl,added_visited:av,added_live:al,base:fingerprint(b),delta:fingerprint(d)});
}
check("base_memo_counts",baseVisited===B.counts.visited_states&&baseLive===B.counts.live_states);
check("delta_memo_counts",addedVisited===J.counts.added_future_states&&addedLive===J.counts.added_live_states);
check("124289_reused_states",mergedVisited===124289&&mergedVisited===D.counts.one_column_classifications_reused);
const knownDead=(t,i,x)=>{const o=one.get(t),bit=1<<x;return !!((o.v[i]&bit)&&!(o.l[i]&bit));};
const levels=new Map(D.levels.map(l=>[l.phase,l])),forcedLevels=new Map(D.forced_levels.map(l=>[l.phase,l]));
check("two_column_level_domains",levels.size===32&&forcedLevels.size===3&&[22,23,24].every(t=>forcedLevels.has(t)));
let visited=0,live=0,wOne=0,terminal=0;
const memoLookup=new Map();
for(let t=22;t<=53;t++){
 const level=levels.get(t),seen=new Set(),m=new Map();let vCount=0,lCount=0,wCount=0,prev=-1;
 for(const a of level.entries){
  const [i,x,v,l,w]=a,k=i*19+x;
  check("new_memo_entry_domain",a.length===5&&nat(i,stages.get(t).states.length)&&nat(x,19)&&mask(v)&&v>0&&mask(l)&&mask(w),{phase:t,i,x});
  check("new_memo_mask_subsets",(l&~v)===0&&(w&~l)===0,{phase:t,i,x});
  check("new_memo_unique_sorted",!seen.has(k)&&k>prev,{phase:t,i,x});seen.add(k);prev=k;
  check("no_reclassification_of_known_dead",!knownDead(t,i,x),{phase:t,i,x});
  if(t===53)check("free_terminal_masks",v===l&&w===0,{phase:t,i,x});
  vCount+=pop(v);lCount+=pop(l);wCount+=pop(w);m.set(k,{v,l,w});
 }
 visited+=vCount;live+=lCount;wOne+=wCount;if(t===53)terminal=vCount;memoLookup.set(t,m);
 details.levels.push({phase:t,entries:level.entries.length,visited:vCount,live:lCount,witness_one:wCount,full_level:fingerprint(level)});
}
check("37607_completed_states",visited===D.counts.completed_future_states&&visited===D.counts.new_future_states);
check("5155_live_states",live===D.counts.completed_future_live);
check("32452_dead_states",visited-live===D.counts.completed_future_dead);
check("134_terminal_states",terminal===D.counts.new_terminal_states);
check("future_attempt_count_from_saved_witness_masks",2*(visited-live)+(live-terminal)+wOne===D.counts.new_future_transitions);
let forcedCount=0,forcedZeroChoice=0,forcedPositive=0;
const forcedLookup=new Map();
for(const t of [22,23,24]){
 const level=forcedLevels.get(t),m=new Map();let positives=0,zeroChoice=0;
 for(const [k,value]of level.entries){
  const code=k%8,q=(k-code)/8,y=q%19,x=Math.floor(q/19)%19,i=Math.floor(q/(19*19));
  check("forced_entry_domain",Number.isSafeInteger(k)&&k>=0&&nat(i,stages.get(t).states.length)&&nat(x,19)&&nat(y,19)&&nat(code,1<<(25-t))&&nat(value,3),{phase:t,k,value});
  check("forced_entry_unique",!m.has(k),{phase:t,k});
  check("forced_does_not_reclassify_known_dead",!knownDead(t,i,x),{phase:t,k});
  m.set(k,value);forcedCount++;if(value>0){positives++;forcedPositive++;}if(value===1){zeroChoice++;forcedZeroChoice++;}
 }
 forcedLookup.set(t,m);details.forced_levels.push({phase:t,entries:level.entries.length,positive:positives,first_eta_zero:zeroChoice,full_level:fingerprint(level)});
}
check("73115_forced_states",forcedCount===D.counts.forced_states);
check("forced_attempt_count_from_saved_choices",2*forcedCount-forcedZeroChoice===D.counts.forced_carry_choices);
check("bounded_completed_work",visited+forcedCount<boundary.scope.max_entered_new_states);
const allowed=new Map(),incomingRows=I.preimages;let pairsTotal=0;
for(const a of D.incoming_pairs){
 const p=incomingRows[a.preimage],seen=new Set();
 check("incoming_group_identity",p&&a.old_index===p.row22_index&&same(a.parameter,[p.V,p.K,p.x,p.y])&&a.c21===p.c21&&a.low21===p.low21,{preimage:a.preimage});
 check("incoming_group_unique",!allowed.has(a.preimage),a.preimage);
 check("actual_source_prefix_fields",p.row21.length===12&&same(p.row21,[9,5,13,6,8,7,9,13,12,p.V,p.a,p.d])&&[p.c21,p.low21].every(x=>nat(x,2))&&[p.V,p.a,p.d,p.x,p.y].every(x=>nat(x,19)),a.preimage);
 const row=stages.get(22).states[p.row22_index];check("actual_target_coordinate_fields",row&&row[10]===p.x&&row[11]===p.y,a.preimage);
 for(const pair of a.pairs){
  const k=pair.x22*19+pair.y22;
  check("incoming_pair_bounds",[pair.x22,pair.y22,pair.x21,pair.y21].every(x=>nat(x,19))&&nat(pair.eta21,2)&&nat(pair.h21_at13,2),{preimage:a.preimage,k});
  check("incoming_pair_unique",!seen.has(k),{preimage:a.preimage,k});seen.add(k);
  check("incoming_pair_not_known_dead",!knownDead(22,p.row22_index,pair.x22),{preimage:a.preimage,k});
 }
 allowed.set(a.preimage,a);pairsTotal+=a.pairs.length;
}
check("152_incoming_groups",allowed.size===D.counts.unique_preimages);
check("29086_distinct_pairs",pairsTotal===D.counts.distinct_allowed_pairs);
check("incoming_choices_count_only",allowed.size*19*19*2===D.counts.incoming_second_column_choices);
const decisions=new Map();let positiveDecisions=0;
for(const d of D.future_decisions){
 const id=d.preimage+"/"+d.future,p=incomingRows[d.preimage],w=p&&p.witnesses[d.future],a=allowed.get(d.preimage);
 check("unique_saved_decision",!decisions.has(id),id);decisions.set(id,d);
 check("decision_same_preimage_and_carries",p&&w&&a&&d.old_index===p.row22_index&&same(d.parameter,[p.V,p.K,p.x,p.y])&&same(d.carries,[w.c22,w.c23,w.c24])&&w.four_ok&&w.future_four_ok,id);
 check("saved_edge22_join",out.get(22).get(2*p.row22_index+w.c22)===w.row23_index,id);
 check("saved_edge23_join",out.get(23).get(2*w.row23_index+w.c23)===w.row24_index,id);
 check("decision_boolean",typeof d.feasible==="boolean",id);
 if(d.feasible){
  positiveDecisions++;const z=d.witness,code=w.c22+2*w.c23+4*w.c24;
  check("positive_witness_shape",z&&z.eta22_23_24.length===3&&z.eta22_23_24.every(v=>nat(v,2))&&z.endpoint.phase===25,id);
  check("same_incoming_pair_witness",a.pairs.some(pair=>Object.entries(pair).every(([k,v])=>z[k]===v)),id);
  const k=((p.row22_index*19+z.x22)*19+z.y22)*8+code;
  check("positive_forced_entry_at22",forcedLookup.get(22).get(k)===z.eta22_23_24[0]+1,id);
  check("saved_edge24_endpoint_join",out.get(24).get(2*w.row24_index+w.c24)===z.endpoint.old_index,id);
  const endpoint=memoLookup.get(25).get(z.endpoint.old_index*19+z.endpoint.first_extra),bit=1<<z.endpoint.second_extra;
  check("positive_endpoint_saved_memo",nat(z.endpoint.first_extra,19)&&nat(z.endpoint.second_extra,19)&&endpoint&&(endpoint.v&bit)!==0&&(endpoint.l&bit)!==0,id);
 }else check("negative_has_no_positive_witness",d.witness===null,id);
 details.decisions.push({preimage:d.preimage,future:d.future,parameter:d.parameter,feasible:d.feasible,exact_saved_decision:fingerprint(d)});
}
check("627_unique_decisions",decisions.size===D.counts.unique_decisions);
const records=[],dropped=[];let futureRequests=0;
for(const r of J.records){
 const retained=[];for(const wi of r.retained_future){futureRequests++;const d=decisions.get(r.preimage+"/"+wi);check("complete_requested_decision",!!d,{preimage:r.preimage,future:wi});if(d&&d.feasible===false)dropped.push({phase16_record:r.phase16_record,preimage:r.preimage,future:wi});else retained.push(wi);}
 if(retained.length)records.push({...r,before_second_persistent_column:r.retained_future,retained_future:retained});
}
check("all596_full_record_projections",same(records,D.records));
check("all303_exact_drops",same(dropped,D.dropped_future_choices));
check("record_counts",J.records.length===D.counts.prior_records&&D.records.length===D.counts.records&&dropped.length===D.counts.dropped_future_choices);
check("decision_cache_hit_accounting",futureRequests-decisions.size===D.counts.decision_cache_hits);
for(let i=0;i<records.length;i++)details.records.push({index:i,preimage:records[i].preimage,phase16_record:records[i].phase16_record,expected:fingerprint(records[i]),actual:fingerprint(D.records[i]),exact:same(records[i],D.records[i])});
const liveKeys=new Set(records.map(r=>key(incomingRows[r.preimage]))),surviving=J.surviving_parameters.filter(p=>liveKeys.has(key(p))),excluded=J.surviving_parameters.filter(p=>!liveKeys.has(key(p)));
check("exact140_surviving_labels",same(surviving,D.surviving_parameters));
check("exact4_excluded_labels",same(excluded,D.new_excluded_parameters));
check("144_label_partition",surviving.length===140&&excluded.length===4&&surviving.length+excluded.length===J.surviving_parameters.length);
check("exact_four_named_exclusions",same(excluded.map(key),["6,0,0,11","6,0,9,1","10,0,9,13","10,0,9,17"]));
const retainedPreimages=new Set(records.map(r=>r.preimage)),retainedChoices=new Set(records.flatMap(r=>r.retained_future.map(w=>r.preimage+"/"+w)));
check("all_retained_choices_positive",Array.from(retainedChoices).every(k=>decisions.get(k)?.feasible===true));
const comparison={schema:"p196-two-column-independent-saved-data-comparison-v1",status:failures.length?"REVIEWER_CHECKS_NEED_INSPECTION":"PASS_SAVED_RECORDS_MASKS_JOINS_NO_TRANSITION_REPLAY",groups,total_checks:Object.values(groups).reduce((a,r)=>a+r.checks,0),failures,derived_counts:{source_stages:stages.size,saved_prefix_edges:edgeCount,baseVisited,baseLive,addedVisited,addedLive,mergedVisited,two_column_visited:visited,two_column_live:live,terminal,forcedCount,forcedPositive,allowed_preimages:allowed.size,pairsTotal,decisions:decisions.size,positiveDecisions,records:records.length,retained_preimages:retainedPreimages.size,retained_unique_future_choices:retainedChoices.size},details,limitations:["No update, future, forced, transition model, original query, or old census was evaluated.","This checks exact saved record filtering, parent identity, old-edge joins, mask domains/accounting and positive witness joins; it does not independently regenerate every transition or negative memo classification.","Source/formula soundness is reviewed separately against exact retained physical definitions. Width14 conditional scope and non-cap-existence qualification remain unchanged."],execution:{query:0,model:0,transition:0,native:0,prior_census:0}};
const text=JSON.stringify(comparison,null,2)+"\n";fs.writeFileSync(path.join(root,"DATA_COMPARISON.json"),text);
console.log(JSON.stringify({status:comparison.status,checks:comparison.total_checks,failures:failures.slice(0,30),failed_total:failures.length,derived_counts:comparison.derived_counts,pin:pin(Buffer.from(text))}));

