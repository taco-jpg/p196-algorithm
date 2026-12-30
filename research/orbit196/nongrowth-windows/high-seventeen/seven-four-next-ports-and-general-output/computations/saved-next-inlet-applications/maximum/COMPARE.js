
const p=input.parent,cols=Object.fromEntries(p.columns.map((n,i)=>[n,i]));
if(p.schema!=="p196-f19-two-column22-extension-v1"||p.rows.length!==28644)throw Error("saved22 required");
const triples=[["M","K","J"],["E","D","U"],["Q","S","V"]],groups=[],union=new Set;
for(const lanes of triples){
 const [q,s,v]=lanes,indices=[],byPair={},oldSubset=[];
 p.rows.forEach((r,i)=>{
  if(r[cols[q]]===9&&r[cols[q+"back"]]===1&&r[cols[q+"low_after"]]===0&&r[cols[v]]+18===2*r[cols[s]]){
   indices.push(i);union.add(i);const k=r[cols[s]]+"/"+r[cols[v]];(byPair[k]??=[]).push(i);if(r[cols[s]]===16&&r[cols[v]]===14)oldSubset.push(i);
  }
 });
 groups.push({lanes,rows:indices.length,indices,byPair,oldSixteenFourteenRows:oldSubset.length,newBeyondSixteenFourteen:indices.length-oldSubset.length,representatives:Object.entries(byPair).map(([pair,ii])=>({pair,row:p.rows[ii[0]],parent:p.states[p.rows[ii[0]][cols.parent_state]]}))});
}
return{schema:"p196-f19-two-saved22-general-max-output-candidate-v1",status:"COMPUTATIONAL_SCOPE_DIAGNOSTIC_SOURCE_PROOF_REQUIRED",input:input.binding,groups,union_rows:union.size,remaining_rows:p.rows.length-union.size,old_transition_reexecutions:0,new_transition_executions:0,native:0,mathematical_candidate:"Growing q_i=9, backq_i=1, lowerq_(i+1)=0 followed by a nongrowing s->v with v_i+18=2*s_i is impossible under original SAME maps/room. Proposed stronger14 application at i+1 after deriving next backs=1."};
