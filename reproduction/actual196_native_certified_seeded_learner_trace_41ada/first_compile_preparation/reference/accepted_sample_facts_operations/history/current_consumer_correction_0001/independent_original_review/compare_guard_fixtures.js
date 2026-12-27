function inspectCurrentGuardFixtures(files,c,identity,equalData){
 const records=[];
 const ck=(id,observed,expected)=>records.push({id,pass:equalData(observed,expected),observed,expected});
 const j=p=>JSON.parse(files[p]),type=x=>x===null?"null":Array.isArray(x)?"array":typeof x;
 const pin=p=>identity(files[p]),small=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const p=j("plan.json"),a=j("accepted_imports.json"),i=j("compile_source/harness/import_inventory.json"),inp=j("compile_source/harness/execution_inputs.json"),req=j("requirements.json"),add=j("restoration_additions.json"),idx=j("checkout_payload_index.json");
 const dp=j(c.DONOR.plan.path),di=j(c.DONOR.inventory.path),dr=j(c.DONOR.requirements.path),dx=j(c.DONOR.checkout_index.path),api=j(c.SOURCE_API.path);
 for(const [key,value] of Object.entries({module:c.MODULE,source_sha256:c.SOURCE_PIN.sha256,source_bytes:c.SOURCE_PIN.bytes,source_git_blob:c.SOURCE_PIN.git_blob,accepted_dependencies:39,required_dependencies:39,target_closure:40,pending_full_dependencies:0,source_api_review_pending:false,direct_full_acceptance_pending:false}))ck("guard.plan."+key,p[key],value);
 ck("guard.target_source_identity",pin("compile_source/NativeSampleFactsCertificate.lean.txt"),c.SOURCE_PIN);
 ck("guard.source_imports",files["compile_source/NativeSampleFactsCertificate.lean.txt"].split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).split(/\s+/)),c.DIRECT);
 for(const [key,value]of Object.entries({module:c.DONOR_MODULE,accepted_dependencies:38,required_dependencies:38,target_closure:39,protected_paths:117,distinct_payloads:115,checkout_payload_count:85}))ck("guard.donor."+key,dp[key],value);
 ck("guard.donor_commit",p.donor_operations.commit,c.DONOR_COMMIT);
 for(const [key,d]of Object.entries(c.DONOR))ck("guard.donor_pin."+key,pin(d.path),small(d));
 for(const d of c.FULLS){
  const full=j(d.path);ck("guard.FULL.pin",pin(d.path),small(d));ck("guard.FULL.module",full.module,d.module);
  for(const ex of d.required_fields){let value=full,found=true;for(const key of ex.field){if(type(value)!=="object"||!Object.hasOwn(value,key)){found=false;break;}value=value[key];}ck("guard.FULL.selector."+ex.field.join("."),{found,type:type(value),value}, {found:true,type:type(ex.value),value:ex.value});}
  ck("guard.FULL.genuine",d.genuine_full,true);ck("guard.FULL.acceptance",full.full_kernel_acceptance,true);ck("guard.FULL.plan_pin",p[d.plan_sha_field],d.sha256);
 }
 ck("guard.FULL.direct_list",c.FULLS.map(x=>x.module),c.DIRECT);
 ck("guard.API.pin",pin(c.SOURCE_API.path),small(c.SOURCE_API));
 for(const [key,value]of Object.entries(c.API_REQUIRED))ck("guard.API.selector."+key,{present:Object.hasOwn(api,key),type:type(api[key]),value:api[key]},{present:true,type:type(value),value});
 for(const [key,value]of Object.entries({reviewed_commit:c.SOURCE_COMMIT,module:c.MODULE,endpoints:c.ENDPOINTS,current_source_comparisons:22,current_comparisons_all_pass:true,semantic_obligations:10,unresolved_findings:[],all_38_inherited_dependency_rows_exact:true,source_only:true,actual_object:null,full_kernel_acceptance:false,P196:"UNRESOLVED"}))ck("guard.API.final."+key,api[key],value);
 ck("guard.API.endpoint_plan",p.endpoints,c.ENDPOINTS);
 ck("guard.API.alias_descriptor",small(c.ROOT_API),small(c.SOURCE_API));
 ck("guard.API.alias_commit",c.ROOT_API_COMMIT,c.SOURCE_API_COMMIT);
 ck("guard.API.Root_plan_sha",p.source_Root_API_review_sha256,c.ROOT_API.sha256);
 ck("guard.API.Root_plan_commit",p.source_API_Root_review.commit,c.ROOT_API_COMMIT);
 const by=Object.fromEntries(i.modules.map(x=>[x.module,x])),old=Object.fromEntries(di.modules.map(x=>[x.module,x]));
 for(const [key,value]of Object.entries({module:c.MODULE,direct_p196_imports:c.DIRECT,direct_standard_imports:[],accepted_dependency_modules:39,required_dependency_modules:39,pending_full_dependency_modules:0,prospective_total_module_closure:40}))ck("guard.inventory."+key,i[key],value);
 ck("guard.inventory_unique_count",[i.modules.length,Object.keys(by).length,Object.keys(old).length],[39,39,38]);
 ck("guard.inventory_union",Object.keys(by).sort(),[...Object.keys(old),...c.DIRECT].sort());
 ck("guard.direct_new",c.DIRECT.every(x=>!Object.hasOwn(old,x)),true);
 for(const [name,row]of Object.entries(old))ck("guard.inherited_pair."+name,by[name],row);
 for(const d of c.FULLS){const row=by[d.module];for(const k of ["source_sha256","source_bytes","source_git_blob","object_sha256","object_bytes","object_git_blob"])ck("guard.current_pair."+k,row[k],d.module_identity[k]);ck("guard.current_pair.imports",row.direct_p196_imports,d.direct_p196_imports);ck("guard.current_pair.FULL_commit",row.full_acceptance_commit,d.commit);ck("guard.current_pair.FULL",row.full_kernel_acceptance,true);}
 ck("guard.complete_graph",i.modules.every(x=>x.direct_p196_imports.every(n=>Object.hasOwn(by,n))),true);
 const reached=new Set(),todo=c.DIRECT.slice();while(todo.length){const n=todo.pop();if(reached.has(n))continue;reached.add(n);if(by[n])todo.push(...by[n].direct_p196_imports);}
 ck("guard.actual_transitive_graph",Array.from(reached).sort(),Object.keys(by).sort());
 const physical=[];
 for(const row of i.modules)for(const [kind,ext]of [["source",".lean"],["object",".olean"]]){
  const rel="anchored_successor_normalization/native/lean/"+row.module.replaceAll(".","/")+ext;
  ck("guard.canonical_import."+row.module+"."+kind,row[kind],rel);
  physical.push({path:"/workspace/scratch/41adaf5a294f/"+rel,sha256:row[kind+"_sha256"],bytes:row[kind+"_bytes"]});
 }
 physical.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 for(const [key,value]of Object.entries({schema:"p196-native-sample-facts-certificate-accepted-imports-v1",status:"FROZEN_39_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS",accepted_dependency_modules:39,required_dependency_modules:39,pending_full_dependency_modules:0,target_closure_modules:40}))ck("guard.accepted."+key,a[key],value);
 ck("guard.physical_count",physical.length,78);ck("guard.physical_exact",a.protected_files,physical);
 for(const [key,value]of Object.entries({schema:"p196-native-sample-facts-certificate-restoration-requirements-v1",status:"BOUND_EXACT_ACCEPTED_IMPORTS",accepted_dependencies:39,required_dependencies:39,pending_full_dependencies:0,target_closure:40,source_api_review_pending:false,direct_full_acceptance_pending:false}))ck("guard.requirements."+key,req[key],value);
 ck("guard.runtime_unchanged",req.runtime,dr.runtime);ck("guard.artifacts_unchanged",req.artifacts,dr.artifacts);
 const op=Object.fromEntries(dr.destinations.map(x=>[x.path,x])),np=Object.fromEntries(req.destinations.map(x=>[x.path,x])),added=Object.fromEntries(add.additions.map(x=>[x.destination,x.row]));
 ck("guard.old_path_count",[Object.keys(op).length,Object.keys(dr.contents).length],[117,115]);
 ck("guard.current_path_count",[req.destinations.length,Object.keys(np).length,req.required_paths],[126,126,126]);
 for(const [path,row]of Object.entries(op))ck("guard.retained_destination."+path,np[path],row);
 for(const [key,value]of Object.entries(dr.contents))ck("guard.retained_locator."+key,req.contents[key],value);
 ck("guard.additions_count",[Object.keys(added).length,add.additions.length],[9,9]);
 ck("guard.additions_disjoint",Object.keys(added).every(x=>!Object.hasOwn(op,x)),true);
 ck("guard.destinations_union",np,{...op,...added});
 ck("guard.locator_count",[Object.keys(req.contents).length,req.distinct_payloads],[122,122]);
 for(const en of add.additions){ck("guard.addition_binding."+en.destination,{path:en.row.path,key:en.row.content_key,content:req.contents[en.row.content_key]},{path:en.destination,key:en.row.sha256,content:en.content});}
 const ef=Object.values(np).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0).map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}));
 for(const [key,value]of Object.entries({schema:"p196-native-sample-facts-certificate-execution-inputs-v1",status:"FROZEN_FULL_IMPORTS_AND_SAME_LABEL_SOURCE",module:c.MODULE,source_sha256:c.SOURCE_PIN.sha256,source_bytes:c.SOURCE_PIN.bytes,dependency_count:39,complete_closure_count:40}))ck("guard.inputs."+key,inp[key],value);
 ck("guard.complete_protection_map",inp.protected_files,ef);ck("guard.complete_protection_count",[ef.length,p.protected_paths],[126,126]);
 for(const row of physical)ck("guard.protected_import."+row.path,{path:np[row.path]?.path,sha256:np[row.path]?.sha256,bytes:np[row.path]?.bytes},row);
 const needed={};for(const [key,content]of Object.entries(req.contents)){const z=content.kind==="git_blob"?content:content.carrier;if(z){ck("guard.checkout_locator."+key,[z.kind,z.repository],["git_blob","taco-jpg/p196-algorithm"]);const v={bytes:z.bytes,git_blob:z.blob,sha256:z.sha256};if(needed[z.sha256])ck("guard.checkout_alias."+key,v,needed[z.sha256]);needed[z.sha256]=v;}}
 const entries=Object.fromEntries(idx.entries.map(x=>[x.sha256,x]));
 ck("guard.checkout_exact",entries,needed);ck("guard.checkout_count",[idx.entries.length,Object.keys(entries).length,p.checkout_payload_count,c.COUNTS.checkout_payloads],[92,92,92,92]);
 ck("guard.checkout_old_count",dx.entries.length,85);
 for(const row of dx.entries)ck("guard.checkout_old."+row.sha256,entries[row.sha256],row);
 ck("guard.checkout_tree",idx.git_tree,p.checkout_payload_tree);
 ck("guard.checkout_origin",idx.origin_requirements.sha256,p.requirements_sha256);
 const sum=idx.entries.reduce((s,x)=>s+x.bytes,0),max=Math.max(...idx.entries.map(x=>x.bytes));
 ck("guard.checkout_sum",[sum,p.checkout_payload_bytes,c.COUNTS.checkout_bytes,idx.total_payload_bytes],[10095051,10095051,10095051,10095051]);
 ck("guard.checkout_max",[max,p.checkout_maximum_payload_bytes,c.COUNTS.checkout_maximum,idx.maximum_payload_bytes],[3154488,3154488,3154488,3154488]);
 for(const [path,key]of Object.entries({"accepted_imports.json":"accepted_import_receipt_sha256","requirements.json":"requirements_sha256","restoration_additions.json":"restoration_additions_sha256","compile_source/harness/execution_inputs.json":"execution_inputs_sha256","compile_source/harness/import_inventory.json":"inventory_sha256","checkout_payload_index.json":"checkout_payload_index_sha256"}))ck("guard.current_input_pin."+path,pin(path).sha256,p[key]);
 return {schema:"p196-independent-sample-facts-current-guard-fixture-comparisons-v1",subject:"a07a2a3d9e2fa151d171e01dba00d28f6e3526ca",method:"New literal-data and JSON-fixture comparisons; no guard, subject or historical validator evaluation.",records,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,guard_calls:0,old_validator_calls:0,subject_calls:0};
}
return inspectCurrentGuardFixtures;