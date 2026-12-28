function deriveSource02(I,H,G) {
 const clone=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),ser=x=>JSON.stringify(x,null,2)+"\n",pin=s=>G.textPin(s),P=k=>pin(I.texts[k]),c=I.config,t=I.texts;
 const oldOuter=JSON.parse(t.baseline_outer),oldStatic=JSON.parse(t.baseline_static),oldDescriptor=JSON.parse(t.baseline_descriptor),oldPlan=JSON.parse(t.baseline_plan),api=JSON.parse(t.source_api),adapter=JSON.parse(t.source_packet),oldContract=JSON.parse(t.baseline_contract);
 const substitutions=[
  ["research/ci/e8_seven_sixteen_crop623_source_prepare01_v1",c.ci],
  ["research/checkpoints/e8-seven-sixteen-crop623-source-prepare01",c.checkpoint],
  [".github/workflows/research-e8-seven-sixteen-crop623-source-prepare01.yml",c.workflow],
  ["research/e8-seven-sixteen-crop623-source-prepare01",c.branch],
  ["e8-native-source/e8-seven-sixteen-crop623-01",c.local_branch],
  ["seven_sixteen_crop62301", "seven_sixteen_crop62302"],
  ["seven-sixteen-crop62301", "seven-sixteen-crop62302"]
 ];
 function names(x){if(typeof x==="string"){for(const[a,b]of substitutions)x=x.split(a).join(b);return x;}if(Array.isArray(x))return x.map(names);if(x&&typeof x==="object")return Object.fromEntries(Object.entries(x).map(([k,v])=>[names(k),names(v)]));return x;}
 const descriptor=names(clone(oldDescriptor));descriptor.schema="e8-seven-sixteen-crop623-source02-closed-source-descriptor-v1";
 Object.assign(descriptor.targets[0],P("current_source"));
 descriptor.targets[0].intended_types=api.public_types.map(p=>{const d=api.declarations.find(x=>x.name===p.name);return {endpoint:c.namespace+"."+p.name,name:p.name,source_header:p.header,statement:p.header,statement_pin:p.header_pin,start_utf16:d.start_utf16,end_utf16:d.type_end_utf16};});
 descriptor.source_packet=P("source_packet");descriptor.source_api=P("source_api");descriptor.source_dependencies=P("source_dependencies");descriptor.source_inverse=P("source_inverse");
 descriptor.current_source_review=P("source_review");descriptor.current_source_checks=P("source_checks");descriptor.current_source_manifest=P("source_manifest");descriptor.current_source_custody=P("source_custody");
 descriptor.source01_history={source:P("source01_source"),packet:P("source01_packet"),complete_strict_log:P("source01_strict_log"),native_acceptance:false,failed_native_run:52225799175,failed_native_job:161502014900};
 descriptor.historical_author_status_qualification="Source01 author and native-failure evidence are historical. Source02 current genuine review is source-only; all new emitted freeze identities and native result remain null.";
 const out={closed_source_descriptor:ser(descriptor),source_packet:t.source_packet};
 const bindingUpdates={source_packet:P("source_packet"),source_api:P("source_api"),source_dependencies:P("source_dependencies"),source_inverse:P("source_inverse"),source_review:P("source_review"),source_checks:P("source_checks"),source_manifest:P("source_manifest"),source_custody:P("source_custody"),closed_source_descriptor:pin(out.closed_source_descriptor)};
 const staging=names(clone(oldOuter.staging));
 for(const[k,p]of Object.entries(bindingUpdates))Object.assign(staging[k],p);
 staging.source01_source={path:"history/SOURCE01_NATIVE_SOURCE.lean",...P("source01_source")};
 staging.source01_packet={path:"history/SOURCE01_PACKET.json",...P("source01_packet")};
 staging.source01_strict_log={path:"history/SOURCE01_STRICT_FAILURE.log",...P("source01_strict_log")};
 const oldEvidence=new Map(oldOuter.staging.evidence_copies.map(x=>[x.bundle_path,x]));
 const replacePins=new Map();
 for(const[k,p]of Object.entries(bindingUpdates))replacePins.set(staging[k].path,p);
 replacePins.set("source/"+c.module.replaceAll(".","/")+".lean",P("current_source"));
 const staticFiles=names(clone(oldStatic));staticFiles.schema="e8-seven-sixteen-crop623-source02-hosted-static-input-files-v1";
 for(const f of staticFiles.bundle_files){const p=replacePins.get(f.path.slice("bundle/".length));if(p){f.sha256=p.sha256;f.bytes=p.bytes;}}
 for(const k of ["source01_source","source01_packet","source01_strict_log"]){const p=staging[k];staticFiles.bundle_files.push({path:"bundle/"+p.path,sha256:p.sha256,bytes:p.bytes});}
 staging.evidence_copies=staticFiles.bundle_files.filter(f=>!f.path.startsWith("bundle/source/")&&f.path!=="bundle/proof_plan.json").map(f=>({bundle_path:f.path.slice(7),path:c.evidence_prefix+"/"+f.path.slice(7).replaceAll("/","__"),sha256:f.sha256,bytes:f.bytes}));
 // Preserve successful original evidence-path spellings for every existing member.
 for(const e of staging.evidence_copies){const old=oldEvidence.get(e.bundle_path);if(old)e.path=names(old.path);}
 staging.original_bundle_members=staticFiles.bundle_files.length;staging.fresh_data_write_count=staticFiles.bundle_files.length+staging.actual_metadata.length;staging.fresh_write_count=staging.fresh_data_write_count+staging.source_control_bindings.length;
 const plan=names(clone(oldPlan));Object.assign(plan.modules[c.module],{sha256:P("current_source").sha256,bytes:P("current_source").bytes});
 plan.evidence=clone(oldPlan.evidence.slice(0,465)).concat(staging.evidence_copies.concat(staging.actual_metadata).map(({path,sha256,bytes})=>({path,sha256,bytes})));
 const stage=plan.seven_sixteen_crop623_staging;stage.actual_metadata=clone(staging.actual_metadata);stage.current_source_review=clone(staging.source_review);stage.current_source_checks=clone(staging.source_checks);
 out.proof_plan=ser(plan);const pp=pin(out.proof_plan);
 const proof=staticFiles.bundle_files.find(x=>x.path==="bundle/proof_plan.json");proof.sha256=pp.sha256;proof.bytes=pp.bytes;
 staging.proof_plan={path:c.checkpoint+"/bundle/proof_plan.json",sha256:pp.sha256,bytes:pp.bytes};
 staticFiles.bundle_file_count=staticFiles.bundle_files.length;staticFiles.bundle_bytes=staticFiles.bundle_files.reduce((s,x)=>s+x.bytes,0);
 out.static_inputs=ser(staticFiles);const sf=pin(out.static_inputs);staging.static_inputs={path:c.ci+"/STATIC_FILES.json",sha256:sf.sha256,bytes:sf.bytes};
 const target=clone(plan.modules),driverGroups=[];
 let driver=t.baseline_driver;
 function change(label,before,after,expected=null){
  if(before===after)return;
  const regions=[];let from=0,at;
  while((at=driver.indexOf(before,from))!==-1){regions.push({start:at,end:at+before.length});from=at+before.length;}
  if(!regions.length||(expected!==null&&regions.length!==expected))throw Error("Unexpected driver region "+label+" "+regions.length);
  const previous=driver;for(const r of [...regions].reverse())driver=driver.slice(0,r.start)+after+driver.slice(r.end);
  const delta=after.length-before.length;regions.forEach((r,i)=>{r.new_start=r.start+i*delta;r.new_end=r.new_start+after.length;});
  driverGroups.push({label,before,after,regions,before_text:pin(previous),after_text:pin(driver)});
 }
 function lit(x){if(x===null)return "None";if(x===true)return "True";if(x===false)return "False";if(typeof x==="string")return JSON.stringify(x);if(typeof x==="number")return String(x);if(Array.isArray(x))return "["+x.map(lit).join(", ")+"]";return "{"+Object.entries(x).map(([k,v])=>JSON.stringify(k)+": "+lit(v)).join(", ")+"}";}
 function assign(name,value){const re=new RegExp("^"+name+" = [\\s\\S]*?(?=\\n[A-Z][A-Z0-9_]* =|\\n\\ndef )","m"),m=driver.match(re);if(!m)throw Error("Missing global "+name);change("fixed-global:"+name,m[0],name+" = "+lit(value),1);}
 assign("BRANCH",c.branch);assign("WORKFLOW",c.workflow);assign("SCHEMA","e8-seven-sixteen-crop623-source-prepare02-plan-v1");assign("C11",c.ci);assign("STATIC_INPUTS",staging.static_inputs);assign("INPUT_CHECKPOINT",c.checkpoint);assign("STAGING",staging);assign("BUNDLE_BINDINGS",staticFiles.bundle_files);assign("NEW_PLAN",c.source_plan_path);assign("EVIDENCE_PREFIX",c.evidence_prefix);assign("LOCAL_BRANCH",c.local_branch);assign("COHORT_ID",c.cohort);assign("TARGET_BINDINGS",target);
 const left=driver.indexOf('    need(peer["schema"] =='),right=driver.indexOf('    admission, crop_proof, bindings =',left);if(left<0||right<left)throw Error("Authority block boundary");
 change("exact-source02-review-api-inverse-adapter",driver.slice(left,right),t.new_guard,1);
 change("descriptor-fixed-schema",'"e8-seven-sixteen-crop623-closed-source-descriptor-v1"','"e8-seven-sixteen-crop623-source02-closed-source-descriptor-v1"',1);
 change("static-fixed-schema",'"e8-seven-sixteen-crop623-hosted-static-input-files-v1"','"e8-seven-sixteen-crop623-source02-hosted-static-input-files-v1"',1);
 change("complete-source-public-header-schema",'[item["statement"] for item in source_api["public_types"]]','[item["header"] for item in source_api["public_types"]]',1);
 change("historical-complete101-provenance",'complete["source_dependencies"] == text_pin("source_dependencies")','complete["source_dependencies"] == packet["history"]["source01_dependencies"]',1);
 change("complete-current101-record-schema",'len(source_dependencies["original100_records"]) == 100 and\n         complete["records"] == {**source_dependencies["original100_records"],\n             crop_module: source_dependencies["accepted_crop"]["complete_record"]}', 'source_dependencies["schema"] == "p196.e8-leading716-source02-genuine-complete101.v1" and\n         source_dependencies["status"] == "EXACT_ADMITTED_CROP623_RECORDS_SOURCE_ONLY" and\n         source_dependencies["target"] == TARGET_ORDER[0] and source_dependencies["target_source"] == source_pin and\n         source_dependencies["direct_imports"] == TARGET_BINDINGS[TARGET_ORDER[0]]["imports"] and\n         source_dependencies["original100_count"] == 100 and source_dependencies["accepted_crop_count"] == 1 and\n         source_dependencies["accepted_object_union_created"] is False and\n         source_dependencies["historical_source_dependency_descriptor"] == packet["history"]["source01_dependencies"] and\n         source_dependencies["required_records_authority"] == text_pin("complete101_binding") and\n         len(source_dependencies["records"]) == 101 and complete["records"] == source_dependencies["records"] and\n         source_dependencies["source02_emitted_commit"] is None and source_dependencies["source02_emitted_tree"] is None and\n         source_dependencies["source02_emitted_plan"] is None and source_dependencies["source02_emitted_bundle"] is None and\n         source_dependencies["source02_native_acceptance"] is None',1);
 change("fixed-static-member-count",'manifest["bundle_file_count"] == len(manifest["bundle_files"]) == 23','manifest["bundle_file_count"] == len(manifest["bundle_files"]) == '+staticFiles.bundle_file_count,1);
 change("fixed-copy-message","Exact 23-input copy readback differs","Exact "+staticFiles.bundle_file_count+"-input copy readback differs",1);
 change("fixed-fresh-data-count",'len(prepared) == len({name for name, _ in prepared}) == 26','len(prepared) == len({name for name, _ in prepared}) == '+staging.fresh_data_write_count,1);
 change("fixed-complete-write-count",'STAGING["fresh_write_count"] == 33','STAGING["fresh_write_count"] == '+staging.fresh_write_count,1);
 out.driver=driver;
 const outer=names(clone(oldOuter));outer.schema="e8-seven-sixteen-crop623-source-prepare02-plan-v1";outer.staging=staging;outer.runner={path:c.ci+"/hosted_primitive_two_prepare.py",sha256:pin(driver).sha256,bytes:pin(driver).bytes};out.outer_plan=ser(outer);
 let workflow=t.baseline_workflow;const workflowGroups=[];
 function wfChange(label,before,after,expected=null){if(before===after)return;const regions=[];let from=0,at;while((at=workflow.indexOf(before,from))!==-1){regions.push({start:at,end:at+before.length});from=at+before.length;}if(!regions.length||(expected!==null&&regions.length!==expected))throw Error("Unexpected workflow region "+label+" "+regions.length);const prior=workflow;for(const r of [...regions].reverse())workflow=workflow.slice(0,r.start)+after+workflow.slice(r.end);const d=after.length-before.length;regions.forEach((r,i)=>{r.new_start=r.start+i*d;r.new_end=r.new_start+after.length;});workflowGroups.push({label,before,after,regions,before_text:pin(prior),after_text:pin(workflow)});}
 for(const[a,b]of substitutions.slice(0,4))wfChange("fixed-namespace:"+a,a,b);
 wfChange("display-source02","source preparation 01","source preparation 02",1);
 const sparseAnchor="            /"+c.checkpoint+"/bundle/history/SOURCE_AUTHOR_CUSTODY.json\n";
 const sparseExtra=["SOURCE01_NATIVE_SOURCE.lean","SOURCE01_PACKET.json","SOURCE01_STRICT_FAILURE.log"].map(name=>"            /"+c.checkpoint+"/bundle/history/"+name+"\n").join("");
 wfChange("three-exact-source01-history-checkout-leaves",sparseAnchor,sparseExtra+sparseAnchor,1);
 wfChange("exact-outer-plan-digest",pin(t.baseline_outer).sha256,pin(out.outer_plan).sha256);
 if(workflow.includes(pin(t.baseline_driver).sha256))wfChange("exact-driver-digest",pin(t.baseline_driver).sha256,pin(driver).sha256);
 if(workflow.includes(pin(t.baseline_static).sha256))wfChange("exact-static-manifest-digest",pin(t.baseline_static).sha256,sf.sha256);
 // Uppercase producer labels and filenames are source-specific fixed output namespaces.
 for(const[a,b]of [["SevenSixteenCrop623Source01","SevenSixteenCrop623Source02"],["seven-sixteen-crop623-source-prepare01","seven-sixteen-crop623-source-prepare02"]])if(workflow.includes(a))wfChange("fixed-output:"+a,a,b);
 out.workflow=workflow;
 const contract=names(clone(oldContract));contract.schema="p196.e8.seven-sixteen-source-preparation02.contract.v1";contract.fixed_parent=c.parent;contract.baseline_execution=c.baseline_execution;contract.current_source=P("current_source");contract.public_types=descriptor.targets[0].intended_types.map(x=>({name:x.endpoint,statement:x.statement,start_utf16:x.start_utf16,end_utf16:x.end_utf16,pin:x.statement_pin}));contract.proof_plan=pp;contract.runtime_bundle_files=staticFiles.bundle_file_count;contract.fresh_data_writes=staging.fresh_data_write_count;contract.fresh_control_and_data_writes=staging.fresh_write_count;contract.source02_genuine=P("source_review");contract.source02_genuine_custody=P("source_custody");contract.source02_exact_inverse=P("source_inverse");contract.historical_source01_failure={source:P("source01_source"),strict_log:P("source01_strict_log"),status:"FAILED_STRICT_BUILD_0_REJECTED_NOT_RETRIED_BY_AUTHOR"};contract.required_later_gates[3]="imported axiom audit; exact public types bound by source/API and strict compilation";out.contract=ser(contract);
 function family(label,oldText,newText){const a=JSON.parse(oldText),b=JSON.parse(newText);return {label,old_pin:pin(oldText),new_pin:pin(newText),old_keys:Object.keys(a),new_keys:Object.keys(b),groups:[...new Set([...Object.keys(a),...Object.keys(b)])].filter(k=>Object.hasOwn(a,k)!==Object.hasOwn(b,k)||!eq(a[k],b[k])).map(k=>({key:k,old_present:Object.hasOwn(a,k),new_present:Object.hasOwn(b,k),before:a[k]??null,after:b[k]??null}))};}
 const inverse={schema:"p196.e8-seven-sixteen-source-prepare02-exact-inverse.v1",status:"EXACT_SUCCESSFUL_SOURCE01_DERIVATIVE",baseline_execution:c.baseline_execution,driver:{before:pin(t.baseline_driver),after:pin(out.driver),groups:driverGroups},workflow:{before:pin(t.baseline_workflow),after:pin(out.workflow),groups:workflowGroups},json_families:[family("outer_plan",t.baseline_outer,out.outer_plan),family("static_inputs",t.baseline_static,out.static_inputs),family("source_descriptor",t.baseline_descriptor,out.closed_source_descriptor),family("proof_plan",t.baseline_plan,out.proof_plan),family("contract",t.baseline_contract,out.contract)],unchanged_accepted_records:101,unchanged_Lean_source:P("current_source"),original_requests:0,compiler_calls:0,ref_actions:0};out.inverse=ser(inverse);
 return {artifacts:out,staging,static_files:staticFiles,descriptor,proof_plan:plan,outer_plan:outer,contract,inverse,config:c};
}