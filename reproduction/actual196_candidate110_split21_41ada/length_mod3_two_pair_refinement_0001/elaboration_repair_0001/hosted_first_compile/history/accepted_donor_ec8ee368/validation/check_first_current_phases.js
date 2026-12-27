function checkGenericLengthCurrentPhase(phase,s,donor,sourceInputs,parentRaws,H){
 const checks=[],clone=x=>JSON.parse(JSON.stringify(x));
 function canon(x){if(x===undefined)return"UNDEFINED";if(x===null||typeof x!=="object")return JSON.stringify(x);if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";}
 const ck=(id,actual,expected)=>{const pass=canon(actual)===canon(expected);checks.push({id,phase,status:pass?"PASS":"FAIL",actual:clone(actual===undefined?{undefined:true}:actual),expected:clone(expected===undefined?{undefined:true}:expected)});return pass;};
 const yes=(id,v)=>ck(id,v,true),f=s.files,c=s.config,J=path=>JSON.parse(f[path].raw),DJ=path=>JSON.parse(donor[path].raw),pin=path=>f[path].pin,raw=path=>f[path].raw;
 const plan=J("plan.json"),req=J("requirements.json"),inventory=J("compile_source/harness/import_inventory.json"),sourceInventory=J("reference/accepted_source_inventory.json"),exec=J("compile_source/harness/execution_inputs.json"),accepted=J("accepted_imports.json"),contract=J("acceptance_contracts.json"),binding=J("dependency_binding.json"),root="/workspace/scratch/41adaf5a294f";
 try{
 if(phase==="identities_and_derivatives"){
  for(const[path,v]of Object.entries(f)){yes("pin grammar "+path,/^[a-f0-9]{40}$/.test(v.pin.git_blob)&&/^[a-f0-9]{64}$/.test(v.pin.sha256)&&Number.isInteger(v.pin.bytes)&&v.pin.bytes>=0);if(v.raw!==null)ck("whole bytes "+path,H.pinText(v.raw),v.pin);}
  ck("ten current executable derivatives",s.derivations.length,10);
  for(const d of s.derivations){
   let current=donor[d.path].raw;
   ck("donor identity "+d.path,H.pinText(current),d.donor);
   for(let i=0;i<d.operations.length;i++){
    const o=d.operations[i],expectedBefore=H.pinText(current);
    ck(d.path+" op"+i+" input",expectedBefore,o.before);
    ck(d.path+" op"+i+" occurrences",current.split(o.from).length-1,o.count);
    let next=current.split(o.from).join(o.to);
    ck(d.path+" op"+i+" output",H.pinText(next),o.after);
    let inverse=next;for(let n=o.result_offsets.length-1;n>=0;n--){const at=o.result_offsets[n];if(inverse.slice(at,at+o.to.length)!==o.to)throw Error("inverse span "+d.path);inverse=inverse.slice(0,at)+o.from+inverse.slice(at+o.to.length);}
    ck(d.path+" op"+i+" exact inverse",H.pinText(inverse),expectedBefore);current=next;
   }
   ck("final exact derivative "+d.path,H.pinText(current),pin(d.path));
   ck("operation accounting "+d.path,d.operations.length,d.operation_count);
   ck("substitution accounting "+d.path,d.operations.reduce((n,o)=>n+o.count,0),d.substitutions);
   ck("no subject evaluation "+d.path,d.subject_executed,false);
  }
 }
 if(phase==="source_API_and_parent_custody"){
  ck("exact unchanged source",pin("compile_source/"+c.name+".lean.txt"),sourceInputs.source.pin);
  ck("source complete raw alias",raw("compile_source/"+c.name+".lean.txt"),sourceInputs.source.raw);
  const review=JSON.parse(sourceInputs.Root_source_API.raw);
  for(const path of["compile_source/independent_source_API_review.json","reference/current_Root_source_API_review.json"])ck("one genuine Root record alias "+path,pin(path),sourceInputs.Root_source_API.pin);
  for(const[role,ct]of Object.entries({source_api:contract.source_api,Root_source_api:contract.Root_source_api})){
   const record=J(ct.actual_review.path);ck(role+" exact descriptor",ct.actual_review,{path:ct.actual_review.path,bytes:pin(ct.actual_review.path).bytes,sha256:pin(ct.actual_review.path).sha256});
   for(const[key,expected]of Object.entries(ct.required_fields)){ck(role+" field type "+key,record[key]===null?"null":Array.isArray(record[key])?"array":typeof record[key],expected===null?"null":Array.isArray(expected)?"array":typeof expected);ck(role+" actual field "+key,record[key],expected);}
  }
  ck("Root subject selector",review.reviewed_source_commit,c.source_commit);
  ck("both API roles same actual acceptance commit",plan.source_api_review_commit,plan.Root_source_API_commit);
  ck("same Root acceptance commit",plan.Root_source_API_commit,"f5be6c526dee49c851dc4e43b6feea7edfef68dc");
  ck("dual-role plan declared",plan.source_API_roles_alias_one_exact_Root_record,true);
  ck("dual-role contract declared",contract.source_API_roles_alias_one_exact_Root_record,true);
  ck("dual-role binding declared",binding.source_API_roles_alias_one_exact_Root_record,true);
  const inv=J("history/parent_source_inventory.json");
  ck("current parent commit consumed",inv.commit,c.source_commit);ck("current parent prefix",inv.prefix,c.source_prefix);ck("exact nine parent paths",inv.files.length,9);ck("plan parent count",plan.parent_source_files,9);
  for(const row of inv.files)ck("parent whole pin "+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},parentRaws[row.path].pin);
  ck("parent inventory pin",plan.parent_source_inventory_sha256,pin("history/parent_source_inventory.json").sha256);
  const src=sourceInputs.source.raw;
  ck("direct import literal",src.split("\n").filter(l=>/^import /.test(l)),["import "+c.direct_import]);
  const printNames=src.split("\n").filter(l=>/^#print axioms /.test(l)).map(l=>l.slice("#print axioms ".length).trim());
  ck("five preserved source prints",printNames,c.short_endpoints);
  ck("qualified fresh ordered endpoints",plan.endpoints,c.endpoints);
  ck("fresh exact imported query",plan.fresh_imported_audit_query,"import "+c.module+"\n"+c.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n");
  ck("target source audit mutation",plan.target_source_modified_for_audit,false);
  ck("new target prints",plan.new_target_axiom_print_commands_added,0);
  ck("source remains uncompiled",plan.target_compiled,false);
 }
 if(phase==="imports_restoration_checkout_protections"){
  ck("exact thirteen existing module rows",inventory.modules,DJ("reference/accepted_source_inventory.json").modules);
  ck("matching source inventory rows",sourceInventory.modules,inventory.modules);
  ck("thirteen current imports",inventory.modules.length,13);
  ck("single direct Core import",inventory.direct_p196_imports,[c.direct_import]);
  const byName=Object.fromEntries(inventory.modules.map(x=>[x.module,x])),reached=new Set(),todo=[c.direct_import];
  while(todo.length){const name=todo.pop();if(reached.has(name))continue;if(!byName[name])throw Error("missing current import "+name);reached.add(name);todo.push(...byName[name].direct_p196_imports);}
  ck("exact transitive import closure",Array.from(reached).sort(),Object.keys(byName).sort());ck("target not imported",reached.has(c.module),false);
  ck("13/14 input closure",[accepted.accepted_dependency_modules,accepted.target_closure_modules,inventory.accepted_dependency_modules,inventory.prospective_total_module_closure,req.accepted_dependencies,req.target_closure],[13,14,13,14,13,14]);
  const pairRows=inventory.modules.flatMap(row=>["source","object"].map(role=>({path:root+"/"+row[role],sha256:row[role+"_sha256"],bytes:row[role+"_bytes"]})));
  ck("26 exact physical source/object paths",accepted.protected_files,pairRows);
  ck("26 unique physical paths",new Set(pairRows.map(x=>x.path)).size,26);
  for(const row of pairRows){
   const dst=req.destinations.find(x=>x.path===row.path);ck("current pair destination "+row.path,dst&&{path:dst.path,sha256:dst.sha256,bytes:dst.bytes},row);
   ck("current import content supplier "+row.path,req.contents[dst?.content_key],DJ("requirements.json").contents[dst?.content_key]);
  }
  const priorTools=DJ("requirements.json").destinations.filter(x=>x.path.includes("/toolchain/"));
  ck("exact inherited tool count",priorTools.length,2);
  for(const row of priorTools){ck("current exact tool destination "+row.path,req.destinations.find(x=>x.path===row.path),row);ck("current tool supplier "+row.path,req.contents[row.content_key],DJ("requirements.json").contents[row.content_key]);}
  ck("restoration destinations",req.destinations.length,35);ck("unique restoration destinations",new Set(req.destinations.map(x=>x.path)).size,35);ck("distinct contents",Object.keys(req.contents).length,34);
  ck("metadata current counts",[req.required_paths,req.distinct_payloads,binding.protected_paths,binding.distinct_payloads,plan.protected_paths,plan.distinct_payloads],[35,34,35,34,35,34]);
  ck("required bytes sum",req.required_bytes,req.destinations.reduce((n,x)=>n+x.bytes,0));ck("unique bytes sum",req.unique_bytes,Object.values(req.contents).reduce((n,x)=>n+x.bytes,0));
  for(const row of req.destinations){const value=req.contents[row.content_key];ck("destination content key "+row.path,row.content_key,row.sha256);ck("destination payload identity "+row.path,value&&[value.sha256,value.bytes],[row.sha256,row.bytes]);}
  ck("execution protected map",exec.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
  const apiDest=req.destinations.filter(x=>x.path.endsWith("/source_api_review.json")||x.path.endsWith("/source_Root_API_review.json"));
  ck("two distinct API destinations",apiDest.length,2);ck("one API content identity",new Set(apiDest.map(x=>x.content_key)).size,1);ck("API supplier exact Root record",req.contents[apiDest[0].content_key].blob,c.Root_source_API.git_blob);
  const targetPath=root+"/anchored_successor_normalization/native/lean/"+c.module.replaceAll(".","/");
  ck("new target object excluded",req.destinations.some(x=>x.path===targetPath+".olean"),false);ck("new installed target source excluded before installation",req.destinations.some(x=>x.path===targetPath+".lean"),false);
  const index=J("checkout_payload_index.json"),transport=J("checkout_transport_contract.json"),gitRows=Object.values(req.contents).filter(x=>x.kind==="git_blob").map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
  ck("exact checkout contents",index.entries,gitRows);ck("nineteen checkout bodies",index.entries.length,19);
  let treeBytes=[];for(const row of index.entries){treeBytes.push(...H.utf8Bytes("100644 "+row.sha256+"\0"));for(let i=0;i<40;i+=2)treeBytes.push(parseInt(row.git_blob.slice(i,i+2),16));ck("checkout alias "+row.sha256,pin("checkout_payloads/"+row.sha256),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});}
  const tree=H.sha1Bytes([...H.utf8Bytes("tree "+treeBytes.length+"\0"),...treeBytes]);ck("computed exact checkout tree",index.git_tree,tree);ck("plan checkout tree",plan.checkout_payload_tree,tree);
  for(const[id,a,b]of[["entry count",index.entry_count,19],["byte sum",index.total_payload_bytes,1236002],["maximum",index.maximum_payload_bytes,800836],["plan body count",plan.checkout_payload_count,19],["plan byte sum",plan.checkout_payload_bytes,1236002],["plan max",plan.checkout_maximum_payload_bytes,800836],["transport contents",transport.current_records.payloads,34],["transport destinations",transport.current_records.paths,35]])ck(id,a,b);
  ck("checkout origin requirements",index.origin_requirements,{path:"requirements.json",bytes:pin("requirements.json").bytes,sha256:pin("requirements.json").sha256});
  ck("checkout requirements field",index.requirements_sha256,pin("requirements.json").sha256);
  const shape=J("expected_official_protection_shape.json");
  ck("official exact fixed inputs",shape.original_fixed_files,exec.protected_files);ck("official fixed path list",shape.original_fixed_paths,exec.protected_files.map(x=>x.path));
  ck("official fixed/new/total",[shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count],[35,23,58]);
  ck("compile input plus target count",exec.protected_files.length+1,36);ck("official unique complete paths",new Set([...shape.original_fixed_files.map(x=>x.path),...shape.newly_bound_paths.map(x=>x.path)]).size,58);
  for(const row of shape.newly_bound_paths)ck("future identity remains null "+row.path,[row.bytes,row.sha256],[null,null]);
  ck("both original artifact IDs",req.artifacts.map(x=>x.artifact_id),[17786433755,17789011542]);
  ck("runtime compiler/checker unchanged",req.runtime,DJ("requirements.json").runtime);
 }
 }catch(e){checks.push({id:"CHECKER_EXCEPTION",phase,status:"FAIL",error:String(e),subject_executed:false});}
 return{phase,checks,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status!=="PASS").length,source_programs_executed:0,old_validators_replayed:0};
}
return checkGenericLengthCurrentPhase;
