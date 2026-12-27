function nextEightIntegrationModels(files){
 const clone=x=>JSON.parse(JSON.stringify(x)),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),need=(x,m)=>{if(!x)throw Error(m);},pair=x=>({bytes:x.bytes,sha256:x.sha256});
 const u=Object.fromEntries([94,104,110,111,114].map(n=>[n,JSON.parse(files["PROVIDER_UNION"+n+".json"])]));
 const cert=n=>({status:"VERIFIED",provider_count:n,source_object_files:2*n,providers:Object.fromEntries(u[n].providers.map(r=>[r.module,{source:pair(r.source),object:pair(r.object),imports:r.imports,...(n===94?{}:{accepted_key:r.accepted_key,acceptance_kind:r.acceptance_kind})}]))});
 const phases=[
 {name:"history6",start:104,end:110,local_base:104,local_after:110,extra:6,files:12,status:"VERIFIED_RECEIVED_HISTORY6_DATA_ONLY",restoration:"received_history6"},
 {name:"received174",start:110,end:111,local_base:94,local_after:95,extra:1,files:2,status:"VERIFIED_RECEIVED_GIT1_DATA_ONLY",restoration:"received_git1"},
 {name:"existing3",start:111,end:114,local_base:111,local_after:114,extra:3,files:6,status:"VERIFIED_EXISTING_HISTORY3_DATA_ONLY",restoration:"existing_history3"}];
 const expectedResult=p=>({status:p.status,base_provider_count:p.local_base,provider_count:p.local_after,extra_provider_count:p.extra,source_object_files:p.files,providers:Object.fromEntries(u[p.end].providers.slice(p.start).map(r=>[r.module,{source:pair(r.source),object:pair(r.object),imports:r.imports,accepted_key:r.accepted_key,acceptance_kind:r.acceptance_kind,restoration:r.restoration}]))});
 function merge(p,current,certificate,result){
  need(current.provider_count===p.start&&current.source_object_files===2*p.start,"complete input count");
  need(certificate.status==="VERIFIED"&&certificate.provider_count===p.local_base&&certificate.source_object_files===2*p.local_base,"local base certificate");
  need(eq(Object.keys(current.providers).sort(),[...u[p.start].order].sort()),"complete input membership");
  need(eq(Object.keys(certificate.providers).sort(),[...u[p.local_base].order].sort()),"local certificate membership");
  for(const r of u[p.local_base].providers){const row=certificate.providers[r.module];need(eq(row.source,pair(r.source))&&eq(row.object,pair(r.object))&&eq(row.imports,r.imports),"certificate identity");const original=current.providers[r.module];need(eq({source:original.source,object:original.object,imports:original.imports},{source:row.source,object:row.object,imports:row.imports}),"retained subset identity");if("accepted_key"in row)need(original.accepted_key===row.accepted_key&&original.acceptance_kind===row.acceptance_kind,"retained certificate authority");}
  need(result.status===p.status&&result.base_provider_count===p.local_base&&result.provider_count===p.local_after&&result.extra_provider_count===p.extra&&result.source_object_files===p.files,"added/result count distinction");
  need(eq(Object.keys(result.providers),u[p.end].order.slice(p.start)),"exact extra selection");
  const next=clone(current);for(const r of u[p.end].providers.slice(p.start)){const x=result.providers[r.module];need(!(r.module in current.providers),"no overwrite");need(x.restoration===r.restoration&&x.restoration===p.restoration&&eq(x.imports,r.imports)&&x.accepted_key===r.accepted_key&&x.acceptance_kind===r.acceptance_kind,"authority identities");need(eq(x.source,pair(r.source))&&eq(x.object,pair(r.object)),"selected exact pair");need(r.imports.filter(m=>m.startsWith("P196.")).every(m=>m in next.providers),"selected prior direct imports");next.providers[r.module]={source:x.source,object:x.object,imports:x.imports,accepted_key:x.accepted_key,acceptance_kind:x.acceptance_kind};}
  need(eq(Object.fromEntries(u[p.start].order.map(m=>[m,next.providers[m]])),current.providers),"all prior rows unchanged");
  next.provider_count=p.end;next.source_object_files=2*p.end;need(Object.keys(next.providers).length===p.end,"complete output count");return next;
 }
 const rows=[];let state=cert(104);for(const p of phases){const base=p.local_base===94?cert(94):clone(state),res=expectedResult(p),before=clone(state);state=merge(p,state,base,res);rows.push({phase:p.name,case:"exact positive",pass:true,complete_modules:state.provider_count,complete_source_object_files:state.source_object_files});
  for(const[label,mutate]of[
   ["wrong added-file count",(a,b,c)=>c.source_object_files=2*p.end],
   ["wrong local result count",(a,b,c)=>c.provider_count=p.local_after+1],
   ["wrong local certificate count",(a,b,c)=>b.provider_count=p.local_base+1],
   ["changed existing source",(a,b,c)=>b.providers[u[p.local_base].order[0]].source.sha256="0".repeat(64)],
   ["omitted selected provider",(a,b,c)=>delete c.providers[Object.keys(c.providers)[0]]],
   ["changed selected object",(a,b,c)=>c.providers[Object.keys(c.providers)[0]].object.bytes++],
   ["wrong accepted key",(a,b,c)=>c.providers[Object.keys(c.providers)[0]].accepted_key="0".repeat(64)],
   ["new direct import",(a,b,c)=>c.providers[Object.keys(c.providers)[0]].imports=["P196.Unselected"]]
  ]){const a=clone(before),b=clone(base),c=clone(res);mutate(a,b,c);let rejected=false;try{merge(p,a,b,c);}catch{rejected=true;}rows.push({phase:p.name,case:label,pass:rejected});}}
 need(state.provider_count===114&&state.source_object_files===228,"final exact114/228");
 return {schema:"p196-next-eight-integration-metadata-models-v1",models_passed:rows.filter(x=>x.pass).length,models_failed:rows.filter(x=>!x.pass).length,models:rows,qualification:"Exact source/object/import metadata models for local-result versus complete-context counts. No installer, archive or native process was executed."};
}
