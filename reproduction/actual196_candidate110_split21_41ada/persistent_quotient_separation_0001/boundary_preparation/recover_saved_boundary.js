function reconstructForbiddenPairBoundary(corpus,oldResult,pair){
 const N=corpus.nodes.length,rows=Array.from({length:N},()=>Array(19).fill(-1)),parent=Array.from({length:N},(_,i)=>i),pos=Array(N).fill(0),neg=Array(N).fill(0);
 for(let i=1;i<N;i++){const n=corpus.nodes[i];rows[n.parent][n.symbol]=i;}
 for(const w of corpus.positives)pos[w.node]|=1<<w.slot;for(const w of corpus.negatives)neg[w.node]|=1<<w.slot;
 let base={parent,rows,pos,neg},red=[0],accepted=0,promoted=0;
 function root(p,x){let y=x;while(p[y]!==y)y=p[y];while(p[x]!==x){const z=p[x];p[x]=y;x=z;}return y;}
 function materializeRecordedUnion(graph,a,b){
  const p=graph.parent.slice(),r=graph.rows.slice(),po=graph.pos.slice(),ne=graph.neg.slice(),todo=[{a,b,kind:"recorded_root_merge",parent_union:null,symbol:null}],unions=[];let collision=null;
  for(let i=0;i<todo.length;i++){const item=todo[i];let u=root(p,item.a),v=root(p,item.b);if(u===v)continue;if(u>v){const t=u;u=v;v=t;}
   const before=pair.map(x=>root(p,x));p[v]=u;po[u]|=po[v];ne[u]|=ne[v];
   const index=unions.length;unions.push({u,v,kind:item.kind,parent_union:item.parent_union,symbol:item.symbol});
   if(collision===null&&root(p,pair[0])===root(p,pair[1]))collision={union_index:index,before_pair_roots:before,after_pair_root:root(p,pair[0])};
   const row=r[u].slice(),other=r[v];for(let q=0;q<19;q++){if(row[q]===-1)row[q]=other[q];else if(other[q]!==-1)todo.push({a:row[q],b:other[q],kind:"same_symbol_successor_congruence",parent_union:index,symbol:q});}r[u]=row;r[v]=null;
  }
  return{graph:{parent:p,rows:r,pos:po,neg:ne},unions,collision};
 }
 for(let hi=0;hi<oldResult.history.length;hi++){
  red=[...new Set(red.map(x=>root(base.parent,x)))];const rec=oldResult.history[hi];
  if(rec.promote!==undefined){red.push(rec.promote);promoted++;continue;}
  const rebuilt=materializeRecordedUnion(base,rec.merge[0],rec.merge[1]);
  if(rebuilt.unions.length!==rec.congruence_unions)throw Error("Saved accepted union count mismatch");
  if(rebuilt.collision){
   const targetIndex=red.indexOf(rec.merge[0]);if(targetIndex<0)throw Error("Saved target absent from red set");
   const causes=[];let j=rebuilt.collision.union_index;while(j!==null){causes.push({index:j,...rebuilt.unions[j]});j=rebuilt.unions[j].parent_union;}causes.reverse();
   return{schema:"saved-accepted-history-first-forbidden-pair-boundary-v1",status:"DATA_ONLY_BOUNDARY_RECOVERED",pair,history_index:hi,original_record:rec,accepted_history_records_reconstructed:accepted,promotions_reconstructed:promoted,prior_attempts_before_new_rejection:rec.attempt-1,causal_original_attempt:rec.attempt,causal_union:rebuilt.collision,causal_union_chain:causes,all_original_union_records_for_causal_merge:rebuilt.unions,snapshot:{base,red,blue:rec.merge[1],resume_target_index:targetIndex+1,previously_rejected_targets:red.slice(0,targetIndex),newly_forbidden_target:rec.merge[0]},retained_history_prefix:oldResult.history.slice(0,hi),validation_calls:0,old_search_invocations:0,old_product_replays:0,physical_evaluations:0,scope:"Reconstruct recorded accepted union data only to locate the first new forbidden equivalence. No previous rejected merge, finite checker, safety checker, guard product, physical step or old proof is reevaluated."};
  }
  base=rebuilt.graph;accepted++;
 }
 throw Error("Recorded final collision has no accepted-history cause");
}
