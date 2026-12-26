
function verifySavedReturnRecords(raw) {
 const data=JSON.parse(raw),queries=data.further_exploration_only;
 const lookup=(target,clock)=>{const rows=queries.filter(x=>x.clock===clock&&JSON.stringify(x.target)===JSON.stringify(target));if(rows.length!==1)throw Error("Exact saved query missing");return rows[0];};
 const physical=(r,target,clock)=>{
  if(r.q.length!==4||r.low.length!==5||r.high.length!==5||r.low[0]!==0||r.high[0]!==clock)return false;
  if(r.q.some(x=>!Number.isInteger(x)||x<0||x>18)||[...r.low,...r.high].some(x=>x!==0&&x!==1))return false;
  for(let i=0;i<4;i++){
   if(Math.floor((r.q[i]+r.low[i])/10)!==r.low[i+1]||Math.floor((r.q[i]+r.high[i+1])/10)!==r.high[i])return false;
   const out=clock===0?(r.q[i]+r.low[i])%10+(r.q[i]+r.high[i+1])%10:i===0?1+r.q[0]%10:(r.q[i]+r.low[i])%10+(r.q[i-1]+r.high[i])%10;
   if(out!==target[i])return false;
  }
  return true;
 };
 const head=r=>r.q[0]===10&&r.low[1]===1&&((r.q[1]===4&&r.low[2]===0&&r.high[1]===0)||(r.q[1]===13&&r.low[2]===1&&r.high[1]===1));
 const third=r=>(r.q[2]===5&&r.low[3]===0&&r.high[2]===0)||(r.q[2]===14&&r.low[3]===1&&r.high[2]===1);
 const split=(r,lo,hi)=>(r.q[3]===lo&&r.low[4]===0&&r.high[3]===0)||(r.q[3]===hi&&r.low[4]===1&&r.high[3]===1);
 const fourteen=r=>(r.q[2]===5&&r.low[3]===0&&r.high[2]===0&&r.q[3]===9&&r.low[4]===0&&r.high[3]===0&&r.high[4]===0)||(r.q[3]===18&&r.low[4]===1&&r.high[3]===1);
 const thirteenEight=r=>r.q[2]===18&&r.low[3]===1&&r.high[2]===1&&r.q[3]===9&&r.low[4]===1&&r.high[3]===0&&r.high[4]===0;
 const groups=[
 {target:[1,5,9,12],count:16,predicate:r=>head(r)&&third(r)&&split(r,7,16)},
 {target:[1,5,9,9],count:16,predicate:r=>head(r)&&third(r)&&split(r,4,13)},
 {target:[1,5,9,14],count:10,predicate:r=>head(r)&&third(r)&&fourteen(r)},
 {target:[1,5,9,13],count:16,predicate:r=>head(r)&&third(r)&&split(r,8,17)},
 {target:[1,5,13,8],count:2,predicate:r=>head(r)&&thirteenEight(r)}
 ];
 const retained=[];
 for(const g of groups){
  const q=lookup(g.target,1);
  if(q.states.length!==g.count||!q.states.every(r=>physical(r,q.target,q.clock)&&g.predicate(r)))throw Error("Saved oldest correlation "+g.target);
  if(new Set(q.states.map(r=>JSON.stringify(r))).size!==q.states.length)throw Error("Duplicate saved row");
  retained.push({original_query_index:queries.indexOf(q),target:q.target,clock:1,saved_positions_not_reexecuted:q.examined,states:q.states,all_saved_rows_satisfy_exact_profile:true});
 }
 const excluded=[[1,5,14,11],[1,5,14,14],[1,5,14,12]].map(target=>{
  const q=lookup(target,1);if(q.states.length!==0)throw Error("Previously empty branch is not empty");
  return {original_query_index:queries.indexOf(q),target,saved_positions_not_reexecuted:q.examined,existing_state_count:0};
 });
 const thirds=[];
 for(const target of [[2,11,9,4],[2,11,9,9],[2,11,9,6],[2,11,6,17]]){
  const q=lookup(target,0);
  if(!q.states.every(r=>physical(r,q.target,q.clock)))throw Error("Saved third cells");
  const classified=q.states.map(r=>{
   if(r.q[0]!==1||r.q[1]!==5||r.low[1]!==0||r.low[2]!==0||r.high[1]!==0||r.high[2]!==1)throw Error("Inlet mismatch");
   const next=lookup(r.q,1);
   const eliminated=r.q[2]===14;
   if(eliminated&&next.states.length!==0)throw Error("Excluded third still has saved scalar input");
   if(!eliminated&&!groups.some(g=>JSON.stringify(g.target)===JSON.stringify(r.q)))throw Error("Unexpected surviving third");
   if(!eliminated){
    const expected=r.q[2]===13?[1,0,0,0]:r.q[3]===12?[0,1,1,0]:r.q[3]===9?[0,0,1,1]:r.q[3]===14?[0,1,1,1]:[0,1,1,0];
    if(JSON.stringify([r.low[3],r.low[4],r.high[3],r.high[4]])!==JSON.stringify(expected))throw Error("Third cut correlation");
   }
   return {row:r,classification:eliminated?"EXCLUDED_BY_SAME_GROWING_FOURTH_BOUND":"RETAINED_EXACT_CORRELATED_PROFILE",oldest_saved_count:next.states.length};
  });
  thirds.push({original_query_index:queries.indexOf(q),target:q.target,saved_positions_not_reexecuted:q.examined,classified});
 }
 return {schema:"p196-ten-five-nine-nine-four-incoming-saved-record-correspondence-v1",status:"PASS_SAVED_ROWS_ONLY",original_query_count:queries.length,original_examined_positions_not_reexecuted:queries.reduce((n,q)=>n+q.examined,0),selected_saved_queries:12,selected_existing_states:retained.reduce((n,q)=>n+q.states.length,0)+thirds.reduce((n,q)=>n+q.classified.length,0),retained_oldest_states:60,retained_third_states:5,excluded_third_states:3,retained,thirds,excluded,new_queries:0,new_candidate_enumerations:0,whole_row_existence_claim:false};
}
