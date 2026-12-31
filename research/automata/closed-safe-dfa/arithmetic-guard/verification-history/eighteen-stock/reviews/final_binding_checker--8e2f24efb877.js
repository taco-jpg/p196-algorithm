function(I,H){
 const c=[],ck=(name,ok,detail)=>c.push({name,ok:!!ok,...(!ok&&detail!==undefined?{detail}: {})}),eq=(name,a,b)=>ck(name,H.equal(a,b),{actual:a,expected:b}),p=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const w=I.wrappers,J=k=>JSON.parse(w[k].raw),cache=I.cache;
 const api=J("api"),idx=J("index"),map=J("map"),app=J("append"),handoff=J("handoff"),m=J("manifest"),inte=J("interface"),dinv=J("data_inverse"),desc=J("descriptor");
 for(const [k,v]of Object.entries(w))eq("artifact."+k,H.textPin(v.raw),p(v.pin));
 for(const n of ["controller","authority","workflow"]){eq("api.author."+n,api.author[n],p(w[n].pin));eq("api.frozen."+n,api.frozen[n],p(w["frozen_"+n].pin));}
 for(const [field,k]of Object.entries({interface:"interface",activation_template:"template",manifest:"manifest",selection:"selection",whole_sources:"source_bundle",complete_public_types:"public_types",dependency_graph:"graph",parent_outcome_overlay:"overlay",stage_map:"map"}))eq("api."+field,api[field],p(w[k].pin));
 eq("api.subjects",api.subjects,m.build_order);eq("api.counts",api.counts,m.counts);eq("api.limits",api.limits,m.limits);
 eq("api.restorer",api.restoration.helper,p(w.helper.pin));eq("api.descriptor",api.restoration.descriptor,p(w.descriptor.pin));eq("api.helper_peer",api.restoration.bounded_distinct_peer.index,"ca40a700e6c42ba379fc1cddf94ca54650626900");
 for(const[field,k]of Object.entries({api:"api",interface:"interface",stage_map:"map",manifest:"manifest",selection:"selection",freeze_join:"freeze_join"}))eq("index."+field,idx[field],p(w[k].pin));
 for(const[field,k]of Object.entries({api:"api",index:"index",stage_map:"map",interface:"interface",root_frozen_controller:"frozen_controller",root_frozen_authority:"frozen_authority",root_frozen_workflow:"frozen_workflow",root_freeze_join:"freeze_join"}))eq("handoff."+field,handoff[field],p(w[k].pin));
 eq("index.counts",idx.counts,m.counts);eq("api.no_execution",api.execution,{controller:0,source:0,provider:0,original_endpoint:0,ref:0});
 eq("map.base_count",map.entries.length,144);eq("map.append_count",app.entries.length,4);eq("map.base_pin",app.base_map,p(w.map.pin));
 const entries=[...map.entries,...app.entries],byPath=new Map(entries.map(x=>[x.path,x])),bySha=new Map(entries.map(x=>[x.sha,x]));
 eq("map.total",entries.length,148);eq("map.unique",byPath.size,148);ck("map.no_live_activation",!byPath.has(inte.activation_path));
 for(let n=0;n<entries.length;n++){
  const e=entries[n];eq("map.pin."+n,e.sha,e.pin.git_blob);eq("map.mode."+n,e.mode,"100644");eq("map.type."+n,e.type,"blob");
  ck("map.safe_path."+n,!e.path.startsWith("/")&&!e.path.split("/").some(x=>[".","..",""].includes(x)));
  if(!e.path.endsWith(".olean")){ck("map.readable."+n,!!cache[e.sha]);if(cache[e.sha])eq("map.bytes."+n,p(cache[e.sha].pin),p(e.pin));}
 }
 const primary={"CONTROLLER.py":"frozen_controller","AUTHORITY.json":"frozen_authority","MANIFEST.json":"manifest","SELECTION.json":"selection","API.json":"api","INDEX.json":"index","HANDOFF.json":"handoff","AUTHOR_MAP.json":"map"};
 for(const[file,k]of Object.entries(primary))eq("map.primary."+file,byPath.get(map.root+"/"+file)?.sha,w[k].pin.git_blob);
 eq("map.workflow",byPath.get(inte.workflow_path)?.sha,w.frozen_workflow.pin.git_blob);
 for(const[n,k]of Object.entries({source_bundle:"source_bundle",public_types:"public_types",graph:"graph",overlay:"overlay",helper:"helper",descriptor:"descriptor",current_inverse:"controller_inverse",freeze_inverse:"freeze_inverse"}))ck("map.required."+n,bySha.has(w[k].pin.git_blob));
 for(const t of m.build_order){
  eq("map.source."+t.module,entries.find(e=>e.sha===t.source.git_blob&&e.path.includes("/sources/"))?.sha,t.source.git_blob);
  ck("map.driver."+t.module,bySha.has(t.public_type_audit.source.git_blob));
  ck("map.api."+t.module,bySha.has(t.author_api.git_blob));
  ck("map.peer."+t.module,bySha.has(t.independent_peer.git_blob));
 }
 for(const row of desc.rows){ck("map.original_binary."+row.index,entries.some(e=>e.path.endsWith(".olean")&&H.equal(p(e.pin),p(row.object))));}
 const frozen=J("freeze_join");for(const n of ["controller","authority","workflow"]){eq("author_freeze."+n,frozen["frozen_"+n],p(w["frozen_"+n].pin));}eq("author_freeze.inverse",frozen.root_whole_inverse,p(w.freeze_inverse.pin));
 const sem=J("workflow_peer");eq("workflow_peer.status",sem.status,"CLOSED_NO_FINDINGS");eq("workflow_peer.findings",sem.open_findings,0);
 for(const n of ["controller","authority","workflow"])eq("workflow_peer.frozen."+n,sem.frozen[n],p(w["frozen_"+n].pin));
 eq("data_inverse.documents",dinv.documents.length,9);eq("data_inverse.format",dinv.format,{indent:2,final_newline:true,preserved_key_order:true});
 for(const doc of dinv.documents){
  const afterRaw=cache[doc.after.git_blob]?.raw;ck("data_inverse.after_read."+doc.name,typeof afterRaw==="string");if(typeof afterRaw!=="string")continue;
  eq("data_inverse.after_pin."+doc.name,H.textPin(afterRaw),p(doc.after));const aft=JSON.parse(afterRaw),bef=JSON.parse(afterRaw);
  eq("data_inverse.after_keys."+doc.name,Object.keys(aft),doc.after_key_order);
  for(const e of doc.top_level_edits){eq("data_inverse.after_presence."+doc.name+"."+e.field,Object.hasOwn(aft,e.field),e.after_present);if(e.after_present)eq("data_inverse.after_value."+doc.name+"."+e.field,aft[e.field],e.after);if(e.before_present)bef[e.field]=e.before;else delete bef[e.field];}
  const b=Object.fromEntries(doc.before_key_order.map(k=>[k,bef[k]])),br=JSON.stringify(b,null,2)+"\n";eq("data_inverse.reverse_pin."+doc.name,H.textPin(br),p(doc.before));
  const forward=JSON.parse(br);for(const e of doc.top_level_edits){eq("data_inverse.before_presence."+doc.name+"."+e.field,Object.hasOwn(forward,e.field),e.before_present);if(e.before_present)eq("data_inverse.before_value."+doc.name+"."+e.field,forward[e.field],e.before);if(e.after_present)forward[e.field]=e.after;else delete forward[e.field];}
  eq("data_inverse.whole_forward."+doc.name,JSON.stringify(Object.fromEntries(doc.after_key_order.map(k=>[k,forward[k]])),null,2)+"\n",afterRaw);
 }
 return {schema:"P196_GUARD13_FINAL_API_MAP_FREEZE_BINDING_CHECKS_V1",counts:{comparisons:c.length,passed:c.filter(x=>x.ok).length,findings:c.filter(x=>!x.ok).length},checks:c,execution:{controller:0,source:0,provider:0,original_endpoint:0}};
}
