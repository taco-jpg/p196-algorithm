function deriveImageSchemaRepairRequirements(original,oldFiles,newFiles,commit,prefix){
 const req=JSON.parse(JSON.stringify(original)),gate='/workspace/scratch/41adaf5a294f/profile_transition_image/first_compile/official_gate/';
 const names=['freeze_actual_plan.py','freezer_derivation.json','source_preparation.json','manifest.json'],changes=[];
 for(const name of names){
  const path=gate+name,old=oldFiles[name],next=newFiles[name],matches=req.destinations.filter(r=>r.path===path);
  if(matches.length!==1||matches[0].sha256!==old.sha256||matches[0].bytes!==old.bytes)throw Error('Exact old descriptor '+name);
  if(!/^[a-f0-9]{40}$/.test(next.git_blob)||!/^[a-f0-9]{64}$/.test(next.sha256)||!Number.isSafeInteger(next.bytes))throw Error('Exact new descriptor '+name);
  const row=matches[0];changes.push({path,old:{...row},new:{path,sha256:next.sha256,bytes:next.bytes,content_key:next.sha256},old_git_blob:old.git_blob,new_git_blob:next.git_blob});
  row.sha256=next.sha256;row.bytes=next.bytes;row.content_key=next.sha256;
  req.contents[next.sha256]={kind:'git_blob',repository:'taco-jpg/p196-algorithm',blob:next.git_blob,sha256:next.sha256,bytes:next.bytes,commit,path:prefix+'/'+name};
 }
 const live=new Set(req.destinations.map(r=>r.sha256));
 for(const change of changes)if(!live.has(change.old.sha256))delete req.contents[change.old.sha256];
 req.contents=Object.fromEntries(Object.entries(req.contents).sort(([a],[b])=>a<b?-1:a>b?1:0));
 req.required_paths=req.destinations.length;req.distinct_payloads=Object.keys(req.contents).length;
 req.required_bytes=req.destinations.reduce((s,r)=>s+r.bytes,0);req.unique_bytes=Object.values(req.contents).reduce((s,r)=>s+r.bytes,0);
 const allowed=new Set(changes.map(r=>r.path));
 for(let i=0;i<original.destinations.length;i++)if(!allowed.has(original.destinations[i].path)&&JSON.stringify(original.destinations[i])!==JSON.stringify(req.destinations[i]))throw Error('Unchanged destination');
 for(const [hash,row]of Object.entries(original.contents))if(live.has(hash)&&JSON.stringify(row)!==JSON.stringify(req.contents[hash]))throw Error('Unchanged content descriptor');
 if(req.required_paths!==1823||req.distinct_payloads!==974||changes.length!==4)throw Error('Scope');
 return{requirements:req,changes,unchanged_destinations:1819,unchanged_original_payloads:970,source_calls:0,restoration_calls:0,proof_calls:0};
}