function verifyHeadsPreparation(I,H,G){
 const checks=[],failures=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const check=(name,ok,detail={})=>{const x={check:name,result:ok?"PASS":"FAIL",detail};checks.push(x);if(!ok)failures.push(x);return ok;};
 const equal=(name,a,b)=>check(name,eq(a,b),{actual:a,expected:b});
 const txt=k=>{if(!I.files[k]||typeof I.files[k].text!=="string")throw Error("missing complete input "+k);return I.files[k].text;};
 const pin=k=>I.files[k].pin,obj=k=>JSON.parse(txt(k)),subpin=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
 const count=(s,p)=>s.split(p).length-1;
 for(const [k,r]of Object.entries(I.files))check("full_input_identity:"+k,eq(G.textPin(r.text),r.pin),{pin:r.pin});
 const C=obj("config"),P=Object.fromEntries(Object.entries(I.files).map(([k,r])=>[k,r.pin]));
 const B=obj("baseline_proof_plan"),BO=obj("baseline_outer"),BS=obj("baseline_static"),N=obj("proof_plan"),O=obj("outer"),ST=O.staging,T=C.target;
 const descriptor=obj("runtime_descriptor"),target=descriptor.targets[0],sourceAPI=obj("current_source_API"),deps=obj("current_source_dependencies"),packet=obj("current_source_packet"),peer=obj("current_genuine");
 const map=obj("actual_map"),parent=obj("parent624_map"),required=obj("required102"),receipt=obj("actual_receipt"),inputPlan=obj("actual_plan"),admission=obj("actual_seam625_admission"),seamRoot=obj("seam_native_root"),contract=obj("input_contract");
 const beforeDriver=txt("baseline_driver"),driver=txt("driver"),wf=txt("workflow"),bw=txt("baseline_workflow"),extract=eval("("+txt("extractor")+")");
 const globals={};for(const m of driver.matchAll(/^([A-Z][A-Z0-9_]*) = (.+)$/gm)){try{globals[m[1]]=JSON.parse(m[2].replace(/\bTrue\b/g,"true").replace(/\bFalse\b/g,"false").replace(/\bNone\b/g,"null"));}catch{}}
 for(const name of ["ORIGINAL_RUNTIME","ORIGINAL_NATIVE_LIMITS"]){const re=new RegExp("^"+name+" = (\\{[\\s\\S]*?^\\})","m"),m=driver.match(re),b=beforeDriver.match(re);if(!m||!b)throw Error("complete multiline global "+name);const parse=s=>JSON.parse(s.replace(/\bTrue\b/g,"true").replace(/\bFalse\b/g,"false").replace(/\bNone\b/g,"null"));globals[name]=parse(m[1]);check("unchanged_complete_runtime_global:"+name,eq(globals[name],parse(b[1])),{});}
 const inv=obj("exact_inverse");
 const locate=(p)=>{const r=Object.values(I.files).find(x=>x.pin.git_blob===p.git_blob);if(!r)throw Error("inverse body missing "+p.git_blob);return r.text;};
 for(const f of inv.text_families){
  let cur=locate(f.before),targetText=locate(f.after);
  for(let gi=0;gi<f.groups.length;gi++){
   const g=f.groups[gi],before=cur;
   for(const [j,p]of g.occurrences.entries())check("text_forward_region:"+f.name+":"+gi+":"+j,cur.slice(p.before_start_utf16,p.before_start_utf16+g.before.length)===g.before,{label:g.label,offset:p.before_start_utf16});
   for(const p of [...g.occurrences].reverse())cur=cur.slice(0,p.before_start_utf16)+g.after+cur.slice(p.before_start_utf16+g.before.length);
   for(const [j,p]of g.occurrences.entries())check("text_after_region:"+f.name+":"+gi+":"+j,cur.slice(p.after_start_utf16,p.after_start_utf16+g.after.length)===g.after,{label:g.label,offset:p.after_start_utf16});
   check("text_group_changed:"+f.name+":"+gi,before!==cur,{regions:g.occurrences.length});
  }
  check("complete_forward:"+f.name,cur===targetText,{pin:f.after,groups:f.groups.length});
  for(let gi=f.groups.length-1;gi>=0;gi--){const g=f.groups[gi];for(const p of [...g.occurrences].reverse()){check("text_inverse_region:"+f.name+":"+gi+":"+p.after_start_utf16,cur.slice(p.after_start_utf16,p.after_start_utf16+g.after.length)===g.after,{label:g.label});cur=cur.slice(0,p.after_start_utf16)+g.before+cur.slice(p.after_start_utf16+g.after.length);}}
  check("complete_inverse:"+f.name,cur===locate(f.before),{pin:f.before});
 }
 for(const f of inv.json_families){
  let cur=JSON.parse(locate(f.before));
  for(const g of f.groups){check("json_root_only:"+f.name+":"+g.path.join("."),g.path.length===1,{path:g.path});const k=g.path[0];check("json_before:"+f.name+":"+k,(k in cur)===g.before_exists&&(!g.before_exists||eq(cur[k],g.before)),{});if(g.after_exists)cur[k]=g.after;else delete cur[k];}
  check("json_complete_forward:"+f.name,eq(cur,JSON.parse(locate(f.after))),{groups:f.groups.length,pin:f.after});
  for(const g of [...f.groups].reverse()){const k=g.path[0];check("json_after:"+f.name+":"+k,(k in cur)===g.after_exists&&(!g.after_exists||eq(cur[k],g.after)),{});if(g.before_exists)cur[k]=g.before;else delete cur[k];}
  check("json_complete_inverse:"+f.name,eq(cur,JSON.parse(locate(f.before))),{pin:f.before});
 }
 const rt=inv.restore_transport,rg=rt.sole_exact_literal_change;
 check("transport_one_global_count",count(locate(rt.before),rg.before)===rg.count,{count:rg.count});
 check("transport_exact_forward",locate(rt.before).split(rg.before).join(rg.after)===locate(rt.after),{before:rt.before,after:rt.after});
 check("transport_exact_reverse",locate(rt.after).split(rg.after).join(rg.before)===locate(rt.before),{});
 const metadataInput={config:C,pins:P,baseline_plan:B,baseline_outer:BO,baseline_static:BS,descriptor,accepted:O.accepted_input,actual_receipt:receipt,required,admission};
 const md=eval("("+txt("metadata_generator")+")")(metadataInput,G.textPin);
 check("reproduce_complete_proof_plan",md.planText===txt("proof_plan"),{pin:pin("proof_plan")});
 check("reproduce_complete_static_manifest",md.staticText===txt("static"),{pin:pin("static")});
 const ci={config:C,metadata:md,pins:P,baseline_assembler:txt("baseline_assembler"),baseline_driver:beforeDriver,baseline_outer:BO,parts:obj("actual_parts"),parts_receipt:obj("parts_receipt"),actual_plan:inputPlan,accepted:O.accepted_input,admission,definitions:extract(beforeDriver,G.textPin),validator_body:txt("validator_body")};
 const dc=eval("("+txt("controls_generator")+")")(ci,G.textPin);
 for(const [k,s]of [["driver",dc.driver],["assembler",dc.assembler],["outer",dc.outerText]])check("reproduce_complete_"+k,s===txt(k),{pin:pin(k)});
 const wc=obj("workflow_derivation_custody");
 const dw=eval("("+wc.generator_text+")")({baseline:bw,old:pin("baseline_outer"),config:C,outer_pin:pin("outer"),paths:obj("runtime_design").checkout_paths},G.textPin);
 check("reproduce_complete_workflow",dw.text===wf,{pin:pin("workflow")});
 check("failed_generator_create_qualified",wc.historical_failed_standalone_generator.generator_standalone_create_response.raw.isError===true&&wc.historical_failed_standalone_generator.read_observation.isError===true&&wc.historical_failed_standalone_generator.standalone_object_readback===false&&wc.historical_failed_standalone_generator.standalone_object_recreation_attempts===0&&wc.selected_generator_full_readback===true,{generator_pin:wc.generator_text_pin});
 check("embedded_generator_identity",eq(G.textPin(wc.generator_text),wc.generator_text_pin),{});
 equal("workflow_derivation_selected_workflow",wc.selected_workflow,pin("workflow"));
 const CA=obj("control_API");
 for(const family of CA.families){
  const bs=locate(family.baseline_source),cs=locate(family.current_source),bd=extract(bs,G.textPin),cd=extract(cs,G.textPin);
  check("API_complete_extraction:"+family.name,eq(bd,family.baseline_definitions)&&eq(cd,family.current_definitions),{before:bd.length,after:cd.length});
  equal("API_top_level_count:"+family.name,cd.filter(x=>x.indent===0).length,family.top_level_header_count);
  equal("API_all_callable_count:"+family.name,cd.length,family.all_callable_header_count);
  const same=[],changed=[];
  for(let i=0;i<cd.length;i++){const a=bd[i],b=cd[i];check("unchanged_header:"+family.name+":"+b.qualified_name,a.qualified_name===b.qualified_name&&a.header===b.header,{header_pin:b.header_pin});for(const [side,s,d]of [["baseline",bs,a],["current",cs,b]]){check("header_coordinate:"+family.name+":"+side+":"+d.qualified_name,s.slice(d.header_start_utf16,d.header_end_utf16)===d.header&&!d.header.endsWith("\n")&&eq(G.textPin(d.header),d.header_pin),{});check("body_coordinate:"+family.name+":"+side+":"+d.qualified_name,s.slice(d.start_utf16,d.end_utf16)===d.body&&eq(G.textPin(d.body),d.body_pin),{});}if(a.body===b.body)same.push(b.qualified_name);else changed.push(b.qualified_name);}
  equal("complete_unchanged_bodies:"+family.name,same,family.unchanged_complete_bodies);
  equal("complete_changed_bodies:"+family.name,changed,family.changed_complete_bodies);
 }
 const dcf=CA.families.find(x=>x.name==="driver");
 equal("driver_42_top_headers",dcf.top_level_header_count,42);
 equal("driver_31_top_bodies_unchanged",dcf.current_definitions.filter(x=>x.indent===0&&dcf.unchanged_complete_bodies.includes(x.qualified_name)).length,31);
 equal("driver_6_nested_bodies_unchanged",dcf.current_definitions.filter(x=>x.indent>0&&dcf.unchanged_complete_bodies.includes(x.qualified_name)).length,6);
 equal("driver_11_changed_functions",dcf.changed_complete_bodies.slice().sort(),["common","intake_plan","original_recovered","restore","accepted_metadata","validate_static","build_actual_specification","validate_primitive_plan","prepare","checked_staging","freeze"].sort());
 equal("complete_current_validator_API",CA.complete_changed_validation_function,txt("validator_body"));
 check("current_validator_inside_driver",count(driver,txt("validator_body"))===1,{pin:pin("validator_body")});
 for(const record of CA.unchanged_input_controllers){const source=locate(record.source);equal("historical_controller_full_definitions:"+record.role,extract(source,G.textPin),record.complete_declarations);check("historical_controller_not_changed:"+record.role,record.modification_by_this_unit===false||record.modification_by_this_unit===0,{value:record.modification_by_this_unit});}
 for(const side of ["baseline","current"]){const text=side==="baseline"?bw:wf;for(const [i,r]of CA.workflow_inline_python[side].entries())check("workflow_inline_full:"+side+":"+i,text.slice(r.start_utf16,r.end_utf16)===r.text&&eq(G.textPin(r.text),r.pin),{});}
 equal("API_current_driver",CA.current.driver,pin("driver"));equal("API_current_workflow",CA.current.workflow,pin("workflow"));equal("API_current_inverse",CA.inverses,pin("exact_inverse"));
 equal("actual_map_count",Object.keys(map).length,625);equal("parent_map_count",Object.keys(parent).length,624);
 const seam=ST.accepted_Seam_module,left=ST.accepted_LEFT_module,crop=ST.context_only_Crop_module;
 equal("sole_added_accepted_module",Object.keys(map).filter(n=>!(n in parent)),[seam]);
 for(const [n,r]of Object.entries(parent))check("all624_parent_record_exact:"+n,eq(r,map[n]),{module:n});
 for(const [n,r]of Object.entries(required.records))check("all102_required_record_exact:"+n,eq(r,map[n]),{module:n});
 equal("required_record_count",Object.keys(required.records).length,102);equal("required102_pin",admission.actual.required102,pin("required102"));
 equal("admitted_added_complete_record",map[seam],admission.actual.added_complete_record);
 equal("input_contract_complete_record",map[seam],contract.accepted_Seam_complete_record);
 equal("actual_plan_pin",admission.actual.plan,pin("actual_plan"));equal("actual_receipt_pin",admission.actual.receipt,pin("actual_receipt"));equal("actual_map_pin",admission.actual.map,pin("actual_map"));
 equal("actual_input_tuple",O.accepted_input,{intake_receipt_sha256:pin("actual_receipt").sha256,modules_sha256:pin("actual_map").sha256,pairs:625,source_plan_sha256:pin("actual_plan").sha256});
 equal("receipt_schema",receipt.schema,"e8-native-after-scalar-moving622-receipt-v1");equal("receipt_status",receipt.status,globals.INTAKE_STATUS);equal("receipt_pairs",receipt.pairs,625);equal("receipt_accepted_count",receipt.accepted_target_count,1);equal("receipt_reused_count",receipt.reused_existing_pair_count,624);equal("receipt_parent_failed",receipt.parent_master_status,"failed");equal("receipt_parent_pin",receipt.parent_intake_receipt_sha256,admission.parent.receipt.sha256);equal("receipt_modules_pin",receipt.modules_sha256,pin("actual_map").sha256);equal("receipt_plan_pin",receipt.source_plan_sha256,pin("actual_plan").sha256);
 for(const k of ["compilers_invoked","checkers_invoked","graph_queries_invoked","new_mathematical_results_in_this_intake"])equal("receipt_zero_"+k,receipt[k],0);
 check("receipt_exact_original_and_no_ancestor_extraction",receipt.all_original_bytes_unchanged===true&&receipt.ancestor_extraction_required===false&&eq(receipt.unaccepted_objects_preserved_but_excluded,{}),{});
 check("receipt_not_synthetic_master",["master","chain_length","completed_targets","workflow_run"].every(k=>!(k in receipt)),{});
 equal("input_plan_schema",inputPlan.schema,"e8-native-passed-prefix-intake-plan-v1");equal("input_plan_status",inputPlan.status,"ORIGINAL_SEAM_PASSED_PREFIX_FROM_FAILED_NATIVE_BATCH_INPUT_PLAN");
 for(const [field,g]of [["intake_path","INPUT_VALIDATOR_PATH"],["intake_sha256","INPUT_VALIDATOR_SHA"],["utility_sha256","UTILITY"],["legacy_intake_sha256","LEGACY"]])equal("input_plan_global:"+field,inputPlan[field],globals[g]);
 equal("original_input_runtime_preserved",inputPlan.runtime,globals.ORIGINAL_RUNTIME);equal("original_input_limits_preserved",inputPlan.limits,globals.ORIGINAL_NATIVE_LIMITS);
 const source=txt("current_source");equal("source_PIN_source_API",sourceAPI.source,pin("current_source"));equal("source_PIN_peer",peer.source,pin("current_source"));equal("source_PIN_packet",packet.source.pin,pin("current_source"));equal("source_PIN_descriptor",subpin(target),pin("current_source"));
 equal("target_order",[T],N.target_order);equal("only_one_target",Object.keys(N.modules),[T]);equal("target_endpoint_count",target.endpoints.length,3);equal("source_imports",[...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),target.imports);equal("source_options",[...source.matchAll(/^set_option .+$/gm)].map(m=>m[0]),target.options);equal("source_namespace",[...source.matchAll(/^namespace (\S+)$/gm)].map(m=>m[1]),[target.namespace]);
 check("source_no_disallowed_raw_tokens",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(source),{});
 check("source_UTF16_BMP_only",[...source].every(c=>c.codePointAt(0)<=65535),{});
 equal("source_declaration_count",sourceAPI.declarations.length,7);equal("source_public_types_count",sourceAPI.public_types.length,3);
 for(const r of sourceAPI.declarations){check("source_exact_header:"+r.name,source.slice(r.start_utf16,r.type_end_utf16)===r.header&&eq(G.textPin(r.header),r.header_pin),{});check("source_exact_complete_body:"+r.name,source.slice(r.start_utf16,r.end_utf16)===r.definition&&count(source,r.definition)===1&&eq(G.textPin(r.definition),r.definition_pin),{});}
 for(const [i,r]of sourceAPI.public_types.entries()){check("source_public_type:"+r.name,source.slice(r.start_utf16,r.type_end_utf16)===r.type&&eq(G.textPin(r.type),r.type_pin)&&r.type_end_utf16<=r.end_utf16,{type_pin:r.type_pin});equal("descriptor_exact_public_type:"+r.name,target.intended_types[i].source_header,r.type);equal("descriptor_exact_public_pin:"+r.name,target.intended_types[i].statement_pin,r.type_pin);}
 equal("source_print_order",sourceAPI.printed_endpoints,target.endpoints);equal("source_API_public_names",sourceAPI.public_types.map(x=>x.name),target.endpoints);
 const suppliers={};
 for(const r of sourceAPI.supplier_source_files){const found=Object.entries(map).filter(([n,v])=>v.source_sha256===r.sha256),file=I.supplier_roles[r.role];check("supplier_unique_accepted_source:"+r.role,found.length===1&&!!file&&eq(pin(file),subpin(r)),{modules:found.map(x=>x[0])});if(found.length===1&&file)suppliers[r.role]={module:found[0][0],pin:subpin(r),text:txt(file)};}
 equal("supplier_source_count",Object.keys(suppliers).length,10);equal("supplier_declaration_count",sourceAPI.complete_supplier_declarations.length,48);
 for(const r of sourceAPI.complete_supplier_declarations){const s=suppliers[r.role];check("supplier_header:"+r.qualified_name,!!s&&eq(s.pin,r.source)&&s.text.slice(r.start_utf16,r.type_end_utf16)===r.header&&eq(G.textPin(r.header),r.header_pin),{});check("supplier_full_body:"+r.qualified_name,!!s&&s.text.slice(r.start_utf16,r.end_utf16)===r.definition&&count(s.text,r.definition)===1&&eq(G.textPin(r.definition),r.definition_pin),{});}
 equal("private_alias_count",sourceAPI.private_aliases.length,7);
 for(const a of sourceAPI.private_aliases){const ss=Object.values(suppliers).filter(x=>eq(x.pin,a.source)),owners=sourceAPI.complete_supplier_declarations.filter(x=>eq(x.source,a.source)&&x.qualified_name===a.target);check("alias_exact_supplier:"+a.token,ss.length===1&&owners.length===1&&owners[0].private===true&&ss[0].module===a.module&&owners[0].header===a.supplier_header&&owners[0].definition===a.supplier_definition&&eq(owners[0].header_pin,a.supplier_header_pin)&&eq(owners[0].definition_pin,a.supplier_definition_pin),{});check("alias_exact_macro:"+a.token,source.slice(a.start_utf16,a.end_utf16)===a.definition&&count(source,a.definition)===1&&eq(G.textPin(a.definition),a.definition_pin)&&a.definition.includes("`"+a.module)&&a.definition.includes("`"+a.target)&&a.definition.includes("Lean.mkPrivateNameCore"),{});}
 const closure=new Set(),missing=[];
 function visit(n){if(closure.has(n))return;if(!map[n]){missing.push(n);return;}closure.add(n);for(const dep of map[n].imports)if(dep.startsWith("P196."))visit(dep);}
 target.imports.forEach(visit);equal("dependency_missing_none",missing,[]);equal("exact_recursive_102_names",[...closure].sort(),Object.keys(required.records).sort());equal("descriptor_recursive_names",[...closure].sort(),target.required_project_dependency_names);equal("staging_recursive_names",[...closure].sort(),ST.required_project_dependency_names);
 check("input_only_accepted_Seam_LEFT",closure.has(seam)&&closure.has(left)&&!N.target_order.includes(seam)&&!N.target_order.includes(left)&&!Object.keys(map).includes(T),{});
 check("Crop_context_only",!closure.has(crop)&&crop in map,{module:crop});
 equal("historical101_names",Object.keys(deps.complete_accepted_records).sort(),Object.keys(required.records).filter(n=>n!==seam).sort());
 for(const [n,r]of Object.entries(deps.complete_accepted_records))check("source_history101_same_complete:"+n,eq(r,required.records[n]),{});
 for(const [n,r]of Object.entries(deps.original100_records))check("source_original100_same_complete:"+n,eq(r,required.records[n]),{});
 equal("source_genuine_schema",peer.schema,"p196.e8.heads-source02.root-genuine.v1");equal("source_genuine_status",peer.status,"PASS_INDEPENDENT_SOURCE_REVIEW_ONLY_UNCOMPILED");equal("source_genuine_count",peer.independent_check_count,824);
 for(const [k,key]of [["packet","current_source_packet"],["API","current_source_API"],["dependencies","current_source_dependencies"],["exact_inverse","source_inverse"],["independent_checks","source_genuine_checks"],["author_manifest","source_author_manifest"],["author_custody","source_author_custody"]])equal("source_genuine_exact_"+k,peer[k],pin(key));
 for(const k of ["blockers","source_changes_requested","metadata_changes_requested"])equal("source_genuine_no_"+k,peer[k],[]);
 const pc=obj("source_genuine_checks");equal("source_checks_schema",pc.schema,"p196.e8.heads-source02.root-independent-checks.v1");check("source_checks_437_PASS",pc.check_count===437&&pc.checks.length===437&&pc.checks.every(x=>x.pass===true),{});
 const custody=obj("source_author_custody");for(const [a,b]of [["manifest","author_manifest"],["source","source"],["packet","packet"],["API","API"],["dependencies","dependencies"]])equal("source_custody_"+a,custody[a],peer[b]);
 check("source_history_pending_fields_preserved",packet.required_Seam_reuse.accepted_object===null&&packet.required_Seam_reuse.root_acceptance===null&&packet.required_Seam_reuse.extended_input===null&&sourceAPI.Seam_native_acceptance===null&&peer.runtime_requirements.Seam_object===null&&deps.required_external_pending_count===1,{qualification:"Historical source metadata remains immutable; current admission is separate."});
 equal("current_Seam_root_source",seamRoot.source,deps.pending_Seam.source);equal("current_Seam_root_map_source",seamRoot.source.sha256,map[seam].source_sha256);equal("current_Seam_root_map_object",seamRoot.object.sha256,map[seam].object_sha256);equal("current_Seam_root_endpoints",seamRoot.endpoints.map(x=>x.name),map[seam].endpoints);
 equal("current_required102_admission",required.actual_map,pin("actual_map"));equal("current_required102_root",required.accepted_native_root,pin("seam_native_root"));
 equal("current_validator_full_identity",globals.INPUT_VALIDATOR_SHA,pin("current_validator").sha256);equal("current_transport_full_identity",globals.PARTITION_TRANSPORT,pin("current_transport").sha256);
 for(const [fname,key]of [["intake_after_scalar_moving622_df79_history.py","historical_df79"],["intake_after_scalar_moving622_c458_history.py","historical_c458"]]){const r=ST.source_control_bindings.find(x=>x.control_path.endsWith("/"+fname));check("mandatory_adjacent_history:"+fname,!!r&&r.sha256===pin(key).sha256&&r.bytes===pin(key).bytes&&txt("current_validator").includes(fname),{pin:pin(key)});}
 equal("new_plan_native_input",N.native_input,O.accepted_input);equal("new_plan_source_branch",N.branch,C.local_branch);equal("new_plan_target_counts",N.target_counts,{modules:1,restoration_modules:0,new_proof_modules:1,literal_data_modules:0,printed_endpoints:3,restored_endpoints:0,new_endpoints:3});
 equal("proof_limits_unchanged",N.limits,B.limits);equal("outer_resource_limits_unchanged",O.limits,BO.limits);equal("original_source_base_preserved",O.source,BO.source);
 check("single_scope_102_no_pending",descriptor.scope.target_count===1&&descriptor.scope.endpoint_count===3&&descriptor.scope.union_dependency_count===102&&eq(descriptor.scope.pending_external_source_dependencies,[])&&eq(descriptor.scope.same_cohort_imports,[]),{});
 equal("483_evidence",N.evidence.length,483);equal("465_original_evidence_exact",N.evidence.slice(0,465),B.evidence.slice(0,465));equal("exact_order_15_copies_then_3_actual",N.evidence.slice(465),[...ST.evidence_copies,...ST.actual_metadata].map(({path,sha256,bytes})=>({path,sha256,bytes})));
 equal("30_support",N.support_files.length,30);equal("21_original_support_exact",N.support_files.slice(0,21),B.support_files.slice(0,21));equal("9_current_support_exact",N.support_files.slice(21),ST.source_control_bindings.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 equal("17_bundle",md.bundle.length,17);equal("15_evidence_copies",ST.evidence_copies.length,15);equal("3_actual_metadata",ST.actual_metadata.length,3);equal("20_data_writes",ST.fresh_data_write_count,20);equal("29_total_writes",ST.fresh_write_count,29);equal("9_control_writes",ST.source_control_bindings.length,9);
 for(const b of md.bundle){const r=I.files[b.key];check("bundle_full_input:"+b.role,!!r&&eq(r.pin,b.pin),{path:b.path,pin:b.pin});}
 const RD=obj("runtime_design"),selected=[...wf.matchAll(/^            \/(.+)$/gm)].map(x=>x[1]);
 equal("all131_exact_sparse_paths",selected,RD.checkout_paths);equal("131_unique_selectors",new Set(selected).size,131);equal("131_runtime_leaves",Object.keys(RD.runtime_leaves).length,131);
 for(const [path,r]of Object.entries(RD.runtime_leaves))check("runtime_selector_binding:"+path,selected.includes(path)&&r.type==="blob"&&r.mode==="100644"&&/^[0-9a-f]{40}$/.test(r.sha),{sha:r.sha,bytes:r.size});
 for(const r of I.runtime_files)check("new_runtime_ordinary_pin:"+r.role,eq(r.pin,pin(r.key))&&RD.runtime_leaves[r.path].sha===r.pin.git_blob&&RD.runtime_leaves[r.path].size===r.pin.bytes,{path:r.path});
 for(const r of ST.source_control_bindings)check("staged_control_checkout:"+r.role,selected.includes(r.control_path)&&Object.values(I.files).some(x=>x.pin.git_blob===RD.runtime_leaves[r.control_path].sha&&x.pin.sha256===r.sha256&&x.pin.bytes===r.bytes),{path:r.control_path});
 for(const r of md.bundle)check("source_bundle_checkout:"+r.role,selected.includes(r.path),{});
 for(const r of obj("actual_parts").parts)check("opaque_part_metadata_selected:"+r.path,selected.includes(r.path)&&RD.runtime_leaves[r.path].sha===r.git_blob_sha&&RD.runtime_leaves[r.path].size===r.bytes,{});
 check("current_workflow_physical_path_selected",selected.includes(C.workflow),{path:C.workflow});
 check("workflow_first_attempt_preserved",wf.includes("github.run_attempt")&&count(wf,"github.run_attempt")===count(bw,"github.run_attempt"),{});
 check("driver_no_math_action_added",dcf.current_definitions.filter(x=>["run_command","preserved_base_parts","unpack_base","verify_source_tree"].includes(x.qualified_name)).every(x=>dcf.unchanged_complete_bodies.includes(x.qualified_name)),{});
 const nulls=["actual_source_commit","actual_source_tree","actual_source_bundle","actual_native_result"];for(const k of nulls)equal("uncreated_actual_slot:"+k,C[k],null);
 for(const k of ["runtime","compiler","checker","original_requests","ownlog_requests","opaque_reads","LOCAL_remote_reads","ref_writes","main_writes"])equal("author_action_zero:"+k,C.actions[k],0);
 const corr=obj("preseal_schema_correction").correction;check("preseal_schema_exact_forward",txt("draft_validator_body").slice(0,corr.start_utf16)+corr.after+txt("draft_validator_body").slice(corr.start_utf16+corr.before.length)===txt("validator_body"),{});check("preseal_schema_exact_inverse",txt("validator_body").slice(0,corr.start_utf16)+corr.before+txt("validator_body").slice(corr.start_utf16+corr.after.length)===txt("draft_validator_body"),{});
 const defs=extract(driver,G.textPin);
 for(const [name,object]of Object.entries({STAGING:ST,TARGET_BINDINGS:N.modules,ACCEPTED:O.accepted_input,INPUT_PLAN_VALUE:inputPlan,ORIGINAL_INTAKE:O.original_intake,HELPERS:O.helpers,ARTIFACTS:O.artifacts})){const re=new RegExp("\\b"+name+"((?:\\[\"[^\"]+\"\\])+)","g");const seen=new Set();for(const m of driver.matchAll(re)){const ks=[...m[1].matchAll(/\["([^"]+)"\]/g)].map(x=>x[1]),id=name+"."+ks.join(".");if(seen.has(id))continue;seen.add(id);let cur=object,ok=true;for(const k of ks){if(cur===null||cur===undefined||!(k in Object(cur))){ok=false;break;}cur=cur[k];}check("driver_static_binding_path:"+id,ok,{});}}
 return {schema:"p196.e8.heads-source02-seam625-preparation-static-checks.v1",status:failures.length?"FAIL":"PASS_SOURCE_ONLY_CONTROLS_NOT_INVOKED",check_count:checks.length,passed:checks.length-failures.length,failed:failures.length,checks,failures,qualification:"Source/API, immutable records, exact derivations and static checkout only. No filesystem restoration, Lean compilation, native replay, artifact retrieval or runtime execution."};
}