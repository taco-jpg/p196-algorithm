function applyFamilySchemaRepairMetadata(previousRequirements,previousStrictPlan,previousWrapper,template,previousRestorer,newFiles,freezerSourceCommit,shaText){
 const clone=x=>JSON.parse(JSON.stringify(x)),dump=x=>JSON.stringify(x,null,2)+"\n";
 const root="/workspace/scratch/41adaf5a294f/",gate=root+"profile_compact_clause_characterization/first_compile/official_gate/";
 const need=(v,m)=>{if(!v)throw Error(m);};
 const req=clone(previousRequirements),plan=clone(previousStrictPlan),deltas=[];
 need(newFiles.length===5,"Exactly five corrected preparation descriptors");
 const fileMap=new Map(newFiles.map(x=>[gate+x.file,x]));
 const payloadChanges=new Map();
 for(const row of req.destinations){const n=fileMap.get(row.path);if(!n)continue;
   payloadChanges.set(row.content_key,{before:clone(req.contents[row.content_key]),after:{...req.contents[row.content_key],blob:n.git_blob,sha256:n.sha256,bytes:n.bytes,commit:freezerSourceCommit,path:n.repository_path}});
   deltas.push({path:row.path,before:clone(row),after:{...row,sha256:n.sha256,bytes:n.bytes,content_key:n.sha256}});
   row.sha256=n.sha256;row.bytes=n.bytes;row.content_key=n.sha256;
 }
 need(deltas.length===5&&payloadChanges.size===5,"Five exact independent destination changes");
 req.contents=Object.fromEntries(Object.entries(req.contents).map(([key,value])=>payloadChanges.has(key)?[payloadChanges.get(key).after.sha256,payloadChanges.get(key).after]:[key,value]));
 req.required_bytes=req.destinations.reduce((n,x)=>n+x.bytes,0);req.unique_bytes=Object.values(req.contents).reduce((n,x)=>n+x.bytes,0);
 need(req.destinations.length===2194&&Object.keys(req.contents).length===1327,"Restoration scope unchanged");
 const strictDeltas=[];
 for(const n of newFiles){const key=(gate+n.file).slice(root.length);if(!Object.hasOwn(plan.files,key))continue;
  strictDeltas.push({path:key,before:clone(plan.files[key]),after:{sha256:n.sha256,bytes:n.bytes}});
  plan.files[key]={sha256:n.sha256,bytes:n.bytes};
 }
 need(strictDeltas.length===4&&Object.keys(plan.files).length===2131,"Four protected descriptors only");
 const oldPlanRaw=dump(previousStrictPlan),oldReqRaw=dump(previousRequirements);
 need(template.split("__ACTUAL_PLAN_SHA__").length===2&&template.replace("__ACTUAL_PLAN_SHA__",shaText(oldPlanRaw).sha256)===previousWrapper,"Exact unchanged wrapper template");
 const requirementRaw=dump(req),planRaw=dump(plan),wrapper=template.replace("__ACTUAL_PLAN_SHA__",shaText(planRaw).sha256);
 const before="REQUIREMENTS_SHA = '"+shaText(oldReqRaw).sha256+"'",after="REQUIREMENTS_SHA = '"+shaText(requirementRaw).sha256+"'";
 need(previousRestorer.split(before).length===2,"Unique literal restorer binding");
 const restorer=previousRestorer.replace(before,after);
 return {requirements:requirementRaw,strict_plan:planRaw,wrapper,restorer,destination_deltas:deltas,strict_file_deltas:strictDeltas,payload_deltas:[...payloadChanges].map(([key,v])=>({old_key:key,...v})),subject_calls:0,freezer_calls:0,proof_calls:0};
}
