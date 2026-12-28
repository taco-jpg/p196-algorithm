
function compareSavedColumn22(input){
 const p=input.parent;
 if(p.schema!=="p196-f19-two-column22-extension-v1"||p.rows.length!==28644||p.states.length!==1940)throw Error("wrong saved result");
 const cols=Object.fromEntries(p.columns.map((n,i)=>[n,i])),names=["M","K","J","C","B","F","A","E","D","U","R","Q","S","V"],ni=Object.fromEntries(names.map((n,i)=>[n,i]));
 const pairs=[["M","K"],["F","A"],["A","E"],["E","D"],["Q","S"]],triples=[["M","K","J"],["E","D","U"],["Q","S","V"]];
 const matched={zeroRay14:[],oneRay14:[],shiftedZero13:[],previousNineStrong14:[],rawTwoFive18:[],rawSixteenFourteen17:[]};
 const details={};
 for(let index=0;index<p.rows.length;index++){
  const r=p.rows[index],st=p.states[r[cols.parent_state]],v=n=>r[cols[n]],low=n=>st.low[ni[n]],prev=n=>st.value[ni[n]],prevBack=n=>st.previousBack[ni[n]];
  if(st.originF18!==13||st.originF19!==2)throw Error("origin changed");
  const push=(type,lanes)=>{matched[type].push({row:index,parent_state:r[cols.parent_state],lanes});const k=type+":"+lanes.join("/");(details[k]??=[]).push(index);};
  for(const [m,k]of pairs){
   if(v(m)===9&&v(k)===9&&low(m)===1&&v(m+"back")===0&&v(k+"back")===0)push("zeroRay14",[m,k]);
   if(v(m)===9&&v(k)===9&&low(m)===0&&v(m+"back")===1&&v(k+"back")===1)push("oneRay14",[m,k]);
   if(prev(m)===9&&low(m)===1&&prevBack(m)===0&&v(k+"back")===0)push("shiftedZero13",[m,k]);
   if(prev(m)===9&&prevBack(m)===1&&low(m)===0&&v(k+"back")===1)push("previousNineStrong14",[m,k]);
  }
  for(const[m,k,u]of triples){
   if(v(m)===9&&v(m+"back")===0&&v(m+"low_after")===1&&v(k)===2&&v(u)===5&&low(k)===1)push("rawTwoFive18",[m,k,u]);
   if(v(m)===9&&v(m+"back")===1&&v(m+"low_after")===0&&v(k)===16&&v(u)===14)push("rawSixteenFourteen17",[m,k,u]);
  }
 }
 const affected=[...new Set(Object.values(matched).flat().map(x=>x.row))].sort((a,b)=>a-b);
 const groups=Object.entries(details).map(([key,indices])=>{
  const states=[...new Set(indices.map(i=>p.rows[i][cols.parent_state]))].sort((a,b)=>a-b);
  const uniquePrev=new Map;
  for(const si of states){const st=p.states[si],key=JSON.stringify([st.value,st.low,st.back,st.previousBack]);if(!uniquePrev.has(key))uniquePrev.set(key,{states:[],...st});uniquePrev.get(key).states.push(si);}
  return{key,count:indices.length,parent_states:states,indices,first_row:p.rows[indices[0]],first_parent:p.states[p.rows[indices[0]][cols.parent_state]],prior_profiles:Array.from(uniquePrev.values())};
 });
 return{schema:"p196-f19-two-saved-column22-existing-inlet-comparison-v1",status:"SAVED_LOCAL_DATA_ONLY_NOT_GLOBAL_REALIZATION",source:input.parent_binding,source_rows:p.rows.length,source_states:p.states.length,checked_pairs:pairs,checked_nongrowing_child_triples:triples,counts:Object.fromEntries(Object.entries(matched).map(([k,v])=>[k,v.length])),union_rows:affected.length,remaining_local_rows:p.rows.length-affected.length,matched,groups,affected_rows:affected,columns:p.columns,old_transition_reexecutions:0,new_transition_executions:0,native:0,scope:"Exact existing theorem antecedents on saved rows. A local diagnostic does not establish actual-orbit occurrence or exhaust global first-palindrome possibilities."};
}
return compareSavedColumn22(input);
