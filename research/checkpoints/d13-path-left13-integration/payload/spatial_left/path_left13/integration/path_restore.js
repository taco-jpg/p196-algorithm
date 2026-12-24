'use strict';
// Reconstruct remaining DFS cylinders; never choose a new search alternative.
const api=require('./path_reference.js');
const copy=c=>api.decodeState(api.encodeState(c));
const assert=(b,s)=>{if(!b)throw Error('RESTORE_ERROR: '+s);};
function oldNodeDomains(old){const c=copy(old),nodes=new Array(old.stack.length);
 for(let i=old.stack.length-1;i>=0;i--){api.undo(c,old.stack[i].mark);nodes[i]=c.dom.slice();}return nodes;}
function blockers(c,v,options){const out=[];
 for(const x of options){if(c.dom[v]&(1<<x))continue;let witness=null;
  for(const ci of c.adj[v]){const[rid,vs]=c.cons[ci];
   for(let k=0;k<vs.length;k++)if(vs[k]===v&&(c.alive[ci]&c.rels[rid].masks[k][x])===0n){witness={constraint:ci,position:k,value:x};break;}
   if(witness)break;}
  assert(witness!==null,'excluded preserved option lacks a support blocker');out.push(witness);
 }return out;}
function restore(old,c){
 assert(old.status==='UNKNOWN','parent cursor is not active UNKNOWN');
 assert(old.width===c.width&&old.seedPhase===c.seedPhase,'width or seed changed');
 assert(c.trail.length===0&&c.stack.length===0,'fresh root trail/stack must be empty');
 const report={parent_stats:{...old.stats},parent_depth:old.stack.length,parent_descend:old.descend,
  reconstruction_initial_stats:{...c.stats},replayed_ancestor_assignments:0,frames:[],truncation:null};
 if(!c.initialOK){c.status='EXHAUSTED_COMPUTATIONAL_ONLY';c.descend=false;
  report.truncation={kind:'initial_gac_conflict',failure:copy(c.failure)};
 }else{
  const nodes=oldNodeDomains(old),cache=new Map();let stopped=false;
  for(let i=0;i<old.stack.length;i++){
   const f=old.stack[i];
   assert(f.v===old.q[old.seedPhase][f.j]&&f.v===c.q[c.seedPhase][f.j],'branch variable mismatch');
   assert(Number.isInteger(f.next)&&f.next>=0&&f.next<=f.options.length,'invalid next sibling');
   assert(f.options.length>0&&f.options.every((x,j)=>Number.isInteger(x)&&x>=0&&x<19&&(j===0||f.options[j-1]<x)),'invalid option order');
   for(let v=0;v<old.dom.length;v++)assert((c.dom[v]&~nodes[i][v])===0,'strengthening widened an old prefix domain');
   const mark=c.trail.length,frame={v:f.v,j:f.j,options:f.options.slice(),next:f.next,mark};c.stack.push(frame);
   const row={index:i,variable:f.v,j:f.j,old_mark:f.mark,new_mark:mark,options:f.options.slice(),next:f.next,
    domain_at_mark:c.dom[f.v],excluded_option_blockers:blockers(c,f.v,f.options),replayed:false};report.frames.push(row);
   const isTop=i===old.stack.length-1;
   if(isTop&&!old.descend){c.descend=false;row.top_left_at_mark=true;stopped=true;break;}
   assert(f.next>0,'active ancestor has no chosen option');
   const x=f.options[f.next-1];row.chosen=x;row.replayed=true;report.replayed_ancestor_assignments++;
   let okay=false;
   if(c.dom[f.v]&(1<<x)){c.trail.push(['d',f.v,c.dom[f.v]]);c.dom[f.v]=1<<x;
    okay=api.propagate(c,c.adj[f.v],cache);row.propagation_consistent=okay;
   }else{row.propagation_consistent=false;row.chosen_already_excluded=true;}
   if(!okay){const failure=row.chosen_already_excluded?{kind:'chosen_value_excluded',variable:f.v,value:x,domain:row.domain_at_mark}:copy(c.failure);
    api.undo(c,mark);c.descend=false;c.status='UNKNOWN';
    report.truncation={kind:'ancestor_now_impossible',index:i,chosen:x,skipped_descendant_frames:old.stack.length-i-1,failure};stopped=true;break;}
  }
  if(!stopped)c.descend=old.descend;
 }
 report.reconstruction_final_stats={...c.stats};report.reconstruction_failure=copy(c.failure);
 c.stats={...old.stats};c.elapsedMs=old.elapsedMs||0;c.failure=copy(old.failure);
 report.final_depth=c.stack.length;report.final_descend=c.descend;
 report.completed_sibling_indices_preserved=true;report.search_attempts_added=0;
 return{state:c,report};
}
module.exports={restore,copy,oldNodeDomains,blockers};
