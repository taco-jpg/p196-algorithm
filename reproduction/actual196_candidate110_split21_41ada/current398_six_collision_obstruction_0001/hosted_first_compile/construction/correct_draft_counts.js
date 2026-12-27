function correctCurrent398DraftCounts(input,finding,H){
 const s=JSON.parse(JSON.stringify(input)),f=s.files,o=s.objects,records=[];
 const add=(p,raw)=>{f[p]={raw,pin:H.pinText(raw)};};
 for(const path of["restore_inputs.py","official/run_same_object.py","run_first_compile.py","plan.json"]){
  const v=f[path];f["history/pre_freeze_count_correction_0001/before/"+path]={...v,existing_blob:false};
 }
 add("history/pre_freeze_count_correction_0001/finding.json",finding.raw);
 function patch(path,changes){
  let raw=f[path].raw;const before=f[path].pin,operations=[];
  for(const[from,to]of changes){const n=raw.split(from).length-1;if(n<1)throw Error("Exact narrow selector "+path);
   const parts=raw.split(from),offsets=[];let next=parts[0];for(let i=1;i<parts.length;i++){offsets.push(next.length);next+=to+parts[i];}
   let inverse=next;for(let i=offsets.length-1;i>=0;i--)inverse=inverse.slice(0,offsets[i])+from+inverse.slice(offsets[i]+to.length);
   if(inverse!==raw)throw Error("Narrow inverse "+path);operations.push({from,to,count:n,result_offsets:offsets,before:H.pinText(raw),after:H.pinText(next)});raw=next;
  }add(path,raw);records.push({path,donor:before,result:f[path].pin,operations,exact_forward_and_inverse:true,subject_executed:false});
 }
 patch("restore_inputs.py",[["len(contents) == int('41')","len(contents) == int('40')"]]);
 patch("official/run_same_object.py",[["int('61')","int('64')"],["'fresh_endpoint_audits': 6","'fresh_endpoint_audits': 3"],["audit six endpoints","audit three endpoints"]]);
 const oldPlan=f["plan.json"].pin;
 o["plan.json"].restorer_sha256=f["restore_inputs.py"].pin.sha256;o["plan.json"].official_wrapper_sha256=f["official/run_same_object.py"].pin.sha256;
 add("plan.json",JSON.stringify(o["plan.json"],null,2)+"\n");
 patch("run_first_compile.py",[[oldPlan.sha256,f["plan.json"].pin.sha256],["'fresh_endpoint_audits': 6","'fresh_endpoint_audits': 3"]]);
 s.delta_derivations=records;
 s.pre_freeze_correction={finding:finding.pin,programs:records.length,source_operations:records.reduce((n,x)=>n+x.operations.length,0),source_substitutions:records.reduce((n,x)=>n+x.operations.reduce((m,y)=>m+y.count,0),0),
 changed_plan_fields:["restorer_sha256","official_wrapper_sha256"],prior_plan:oldPlan,current_plan:f["plan.json"].pin,unresolved_findings:0,subject_calls:0};
 return s;
}
return correctCurrent398DraftCounts;
