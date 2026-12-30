function inspectSavedF19Two(input){
 const r=input.result,names=r.columns,at=Object.fromEntries(names.map((x,i)=>[x,i]));
 const ix=r.rows.map((row,i)=>({row,i,state:r.states[row[at.parent_state]]})).filter(x=>x.state.value[5]===2);
 const unique=a=>[...new Set(a)].sort((a,b)=>a-b);
 const groups=Object.fromEntries(["originF18",...["M","K","J","C","B","F","A","E","D","U","R","Q","S","V"].flatMap(x=>["previous_"+x,"previousLowNext_"+x,"current_"+x,"currentBack_"+x,"nextLow_"+x,"nextBack_"+x])].map(key=>{
  const v=ix.map(x=>{if(key==="originF18")return x.state.originF18;const [kind,...rest]=key.split("_"),name=rest.join("_"),i=["M","K","J","C","B","F","A","E","D","U","R","Q","S","V"].indexOf(name);if(kind==="previous")return x.state.value[i];if(kind==="previousLowNext")return x.state.low[i];if(kind==="current")return x.row[at[name]];if(kind==="currentBack")return x.row[at[name+"back"]];if(kind==="nextLow")return x.row[at[name+"low_after"]];if(kind==="nextBack")return x.row[at[name+"back_after"]];throw Error(key);});return[key,unique(v)];
 }));
 const selectedStates=[...new Set(ix.map(x=>x.row[0]))].map(i=>({state_id:i,...r.states[i]}));
 return{schema:"p196-f19-two-saved-row-diagnostic-v1",status:"FINITE_SAVED_ROW_OBSERVATION_NOT_LEAN_VERIFIED",source_result:input.whole_result_manifest,row_indices:ix.map(x=>x.i),rows:ix.length,states:selectedStates,groups,statement:"Filter only, no transition enumeration or theorem replay.",new_native_calls:0,new_extension_runs:0};
}
return inspectSavedF19Two(input);
