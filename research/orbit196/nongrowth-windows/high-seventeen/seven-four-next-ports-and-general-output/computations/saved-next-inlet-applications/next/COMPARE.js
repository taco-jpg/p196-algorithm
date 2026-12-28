
const p=input.parent, c=Object.fromEntries(p.columns.map((n,i)=>[n,i]));
if(p.schema!=="p196-f19-two-column22-extension-v1"||p.rows.length!==28644||p.states.length!==1940)throw Error("exact saved column22 required");
const pairs=[["M","K"],["F","A"],["A","E"],["E","D"],["Q","S"]], groups=[],affected=new Set;
for(const[q,s]of pairs){
 const one=[],zero=[],oneDeferred=[],zeroDeferred=[];
 for(let j=0;j<p.rows.length;j++){
  const r=p.rows[j],qv=r[c[q]],qb=r[c[q+"back"]],qn=r[c[q+"low_after"]],sn=r[c[s+"back_after"]];
  if(qv===9&&qb===1&&qn===0){if(sn===1){one.push(j);affected.add(j);}else if(sn===null)oneDeferred.push(j);}
  if(qv===9&&qb===0&&qn===1){if(sn===0){zero.push(j);affected.add(j);}else if(sn===null)zeroDeferred.push(j);}
 }
 groups.push({pair:[q,s],stronger14_next:{index:23,rows:one.length,indices:one},shifted13_current:{index:22,rows:zero.length,indices:zero},unknown_reflected_bit:{stronger14:oneDeferred.length,shifted13:zeroDeferred.length,one_indices:oneDeferred,zero_indices:zeroDeferred}});
}
const maximumIndices=new Set(input.maximum.groups.flatMap(g=>g.indices));
const missedMaximum=[...maximumIndices].filter(j=>!affected.has(j));
if(missedMaximum.length)throw Error("maximum-output cases missing from direct existing inlet "+missedMaximum.slice(0,10));
const remainingByF22={};
for(let j=0;j<p.rows.length;j++)if(!affected.has(j)){const n=p.rows[j][c.F];remainingByF22[n]=(remainingByF22[n]||0)+1;}
return{schema:"p196-saved22-next-index-inlet-reuse-v1",status:"CONDITIONAL_LOCAL_DIAGNOSTIC_SOURCE_REVIEWED_LEAN_DEPENDENCIES_NATIVE_PENDING",input:input.binding,groups,affected_rows:[...affected].sort((a,b)=>a-b),affected_count:affected.size,remaining_rows:p.rows.length-affected.size,maximum_subset_rows:maximumIndices.size,additional_beyond_maximum:affected.size-maximumIndices.size,remainingByF22,old_transition_reexecutions:0,new_transition_executions:0,native:0,existing_Lean_applications:{stronger14:"GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible at i=23; q(23-1)=q22, backq(23-1)=backq22, lowerq23=0, backs23=1.",shifted13:"GrowingMatchedNextZeroNineRay.growing_next_zero_nine_ray_impossible at i=22; q22=9, lowerq23=1, backq22=0, backs23=0."},qualification:"Original whole SAME maps, admissibility, growth and exact room are conditional prerequisites. Deferred null bits are not assigned. Saved local rows do not establish actual196 occurrence or exhaust all global branches."};
