(function(){
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
 const ids=load("pg_phase11prep04_ids"),b=load("pg_phase11prep04_build"),c=load("pg_phase11prep04_controls"),oldC=load("pg_phase11prep04_before_constants"),oldP=load("pg_phase11prep04_before_packet_json");
 const constants=Object.fromEntries(Object.entries(oldC).map(([k,v])=>[k,Object.hasOwn(b.constants,k)?b.constants[k]:v.value]));
 const rows=[],canonical=x=>JSON.stringify(H.canon(x)),same=(x,y)=>canonical(x)===canonical(y);
 const view=x=>(x===undefined?{undefined:true}:typeof x==="string"&&x.length>240?{full_text_pin:G.textPin(x)}:x!==null&&typeof x==="object"?{canonical_sha256:H.sha256(canonical(x)),keys:Array.isArray(x)?x.length:Object.keys(x).length}:x);
 const check=(id,pass,details={})=>rows.push({id,pass:pass===true,...details});
 const eq=(id,a,z)=>check(id,same(a,z),{actual:view(a),expected:view(z)});
 const pin=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
 const textOf=p=>load("pg_s1_text_"+p.git_blob);
 const shape=(id,x)=>{eq(id+".keys",Object.keys(x).sort(),["bytes","path","sha256"]);check(id+".path",typeof x.path==="string"&&!x.path.startsWith("/")&&!x.path.split("/").includes(".."));check(id+".sha",typeof x.sha256==="string"&&/^[a-f0-9]{64}$/.test(x.sha256));check(id+".bytes",Number.isInteger(x.bytes)&&x.bytes>=0);};
 eq("baseline.commit",load("pg_phase11prep04_baseline_commit").sha,ids.parent);
 eq("baseline.tree",load("pg_phase11prep04_baseline_commit").tree.sha,ids.parent_tree);
 eq("baseline.sole_parent",load("pg_phase11prep04_baseline_commit").parents.map(x=>x.sha),["79e4dc54d4c43cbfdb21f8304f537088fd4e08dd"]);
 for(const [name,p]of Object.entries(load("pg_phase11prep04_baseline_pins")))eq("baseline.full_body."+name,G.textPin(load("pg_phase11prep04_before_"+name)),p);
 const treeBinding=load("pg_phase11prep04_baseline_tree_binding");
 for(const x of oldP.deployed_aliases){eq("baseline.deployed."+x.path,treeBinding.paths[x.path].sha,x.git_blob);eq("baseline.mode."+x.path,treeBinding.paths[x.path].mode,"100644");}
 eq("baseline.packet_on_executed_tree",treeBinding.paths["research/checkpoints/e8-phase-eleven-carry-sixth-source-prepare03/SOURCE_PACKET.json"].sha,load("pg_phase11prep04_baseline_pins").packet.git_blob);
 for(const n of treeBinding.nodes)eq("baseline.tree_identity."+n.path,G.treeHash(n.entries),n.sha);
 const expectedChanged=["validate_static","build_actual_specification","validate_primitive_plan","prepare"];
 const funcs=load("pg_phase11prep04_functions");
 eq("functions.count",funcs.length,42);eq("functions.changed",funcs.filter(x=>!x.entire_declaration_byte_exact).map(x=>x.name),expectedChanged);
 for(const f of funcs)check("function.scope."+f.name,expectedChanged.includes(f.name)||f.entire_declaration_byte_exact,{before:f.before,after:f.after});
 for(const name of ["first_attempt","restore","checked_staging","freeze","common","pinned","copy_file","run","git","accepted_metadata"]){const f=funcs.find(x=>x.name===name);if(f)check("critical_function.unchanged."+name,f.entire_declaration_byte_exact);}
 for(const [k,v]of Object.entries(oldC)){if(Object.hasOwn(b.constants,k))continue;check("unchanged_global."+k,c.driver.includes(v.text));}
 eq("driver.regions",c.driver_regions.length,18);
 for(const [i,e]of c.driver_regions.entries()){eq("driver.before_region."+i,load("pg_phase11prep04_before_driver").slice(e.before_start,e.before_end),e.before);eq("driver.after_region."+i,c.driver.slice(e.after_start,e.after_end),e.after);}
 let inv=c.driver;for(const e of c.driver_regions.slice().reverse())inv=inv.slice(0,e.after_start)+e.before+inv.slice(e.after_end);
 eq("driver.complete_inverse",inv,load("pg_phase11prep04_before_driver"));
 eq("workflow.stages",c.workflow_stages.length,7);
 let invWF=c.workflow;
 for(const s of c.workflow_stages.slice().reverse()){eq("workflow.stage_after."+s.name,G.textPin(invWF),s.after_pin);for(const p of s.after_positions.slice().reverse()){eq("workflow.span."+s.name+"."+p,invWF.slice(p,p+s.after.length),s.after);invWF=invWF.slice(0,p)+s.before+invWF.slice(p+s.after.length);}eq("workflow.stage_before."+s.name,G.textPin(invWF),s.before_pin);}
 eq("workflow.complete_inverse",invWF,load("pg_phase11prep04_before_workflow"));
 for(const f of load("pg_phase11prep04_inverse").json){eq("json.roots."+f.name,f.groups.length,4);check("json.forward."+f.name,f.forward_byte_exact);check("json.inverse."+f.name,f.inverse_byte_exact);}
 eq("bundle.count",b.bundle.length,76);eq("bundle.unique_paths",new Set(b.bundle.map(x=>x.path)).size,76);
 eq("bundle.closed_bytes",b.bundle.reduce((n,x)=>n+x.bytes,0),b.static_inputs.bundle_bytes);
 for(const [i,x]of b.bundle.entries()){
  const body=textOf(x);check("bundle.available."+x.path,typeof body==="string");if(typeof body==="string")eq("bundle.full_pin."+x.path,G.textPin(body),pin(x));
  eq("bundle.static_projection."+x.path,b.static_inputs.bundle_files[i],{path:x.path,sha256:x.sha256,bytes:x.bytes});
  shape("bundle.pinned."+x.path,b.static_inputs.bundle_files[i]);
 }
 for(const x of b.static_inputs.maintenance_files)shape("maintenance.pinned."+x.path,x);
 eq("maintenance.unchanged",b.static_inputs.maintenance_files,load("pg_phase11prep04_before_static_inputs_json").maintenance_files);
 eq("static.schema",b.static_inputs.schema,"e8-phase-eleven-carry-sixth-hosted-static-input-files-v1");
 eq("static.status",b.static_inputs.status,"EXACT_PINNED_SOURCE_INPUTS_NOT_INVOKED");
 eq("static.helper_invocations",b.static_inputs.helper_invocations,0);eq("static.proof_invocations",b.static_inputs.proof_invocations,0);
 eq("prefix.driver_static",constants.INPUT_CHECKPOINT,b.static_inputs.input_checkpoint_prefix);
 eq("prefix.driver_staging",constants.INPUT_CHECKPOINT,b.staging.input_checkpoint_prefix);
 eq("prefix.driver_outer",constants.INPUT_CHECKPOINT,c.outer_plan.staging.input_checkpoint_prefix);
 eq("prefix.exact_current",constants.INPUT_CHECKPOINT,ids.checkpoint);
 eq("static.bundle_matches_constant",b.static_inputs.bundle_files,constants.BUNDLE_BINDINGS);
 eq("static.matches_staging",constants.STATIC_INPUTS,b.staging.static_inputs);
 eq("static.plan_descriptor",b.staging.proof_plan,{path:ids.checkpoint+"/bundle/proof_plan.json",sha256:b.proof_plan_pin.sha256,bytes:b.proof_plan_pin.bytes});
 eq("current.branch",constants.BRANCH,c.outer_plan.branch);
 eq("current.workflow",constants.WORKFLOW,c.outer_plan.workflow_path);
 eq("current.ci",constants.C11,ids.ci);
 eq("current.plan",constants.NEW_PLAN,ids.source_plan);
 eq("current.source_branch",constants.LOCAL_BRANCH,ids.source_branch);
 eq("current.cohort",constants.COHORT_ID,ids.cohort);
 shape("pinned.STATIC_INPUTS",constants.STATIC_INPUTS);shape("pinned.STAGING.proof_plan",b.staging.proof_plan);shape("pinned.outer.runner",c.outer_plan.runner);
 for(const [k,x]of Object.entries(constants.HELPERS))shape("pinned.HELPERS."+k,x);
 for(const [k,x]of Object.entries(constants.ARTIFACTS))shape("pinned.ARTIFACTS."+k+".parts_manifest",x.parts_manifest);
 shape("pinned.SOURCE_BINDING.bundle",constants.SOURCE_BINDING.bundle);shape("pinned.ORIGINAL_INTAKE.plan",constants.ORIGINAL_INTAKE.plan);
 shape("pinned.NATIVE_RESULT_INTAKE",constants.NATIVE_RESULT_INTAKE);
 for(const x of constants.SOURCE_CONTROL_BINDINGS)shape("pinned.control_projection."+x.path,{path:x.path,sha256:x.sha256,bytes:x.bytes});
 for(const k of ["packet","contract","inverse","api","dependencies","dependency_inverse","review","failure","assessment"])shape("pinned.source05_document."+k,{path:b.cell[k+"_path"],sha256:b.cell[k+"_pin"].sha256,bytes:b.cell[k+"_pin"].bytes});
 shape("pinned.source05_previous",{path:b.cell.previous_path,sha256:b.cell.previous_source.sha256,bytes:b.cell.previous_source.bytes});
 const targets=b.descriptor.targets,order=constants.TARGET_ORDER;
 eq("targets.order",targets.map(x=>x.module),order);eq("targets.count",targets.length,3);eq("targets.endpoint_counts",targets.map(x=>x.endpoints.length),[3,6,1]);
 eq("targets.no_other_modules",Object.keys(b.proof_plan.modules),order);
 eq("targets.print_total",targets.reduce((n,x)=>n+x.endpoints.length,0),10);
 for(const [i,t]of targets.entries()){
  const src=textOf(t);eq("target.full_source."+t.module,G.textPin(src),pin(t));
  eq("target.source_imports."+t.module,[...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]),t.imports);
  eq("target.source_options."+t.module,[...src.matchAll(/^set_option .+$/gm)].map(x=>x[0]),t.options);
  eq("target.current_plan."+t.module,b.proof_plan.modules[t.module],constants.TARGET_BINDINGS[t.module]);
  eq("target.current_stage_descriptor."+t.module,b.staging.source_modules[i],t);
  eq("target.endpoint_contract."+t.module,t.intended_types.map(x=>x.endpoint),t.endpoints);
  for(const h of t.intended_types)check("target.exact_public_type."+h.endpoint,src.includes(h.source_header));
  for(const ep of t.endpoints)check("target.has_print."+ep,src.includes("#print axioms "+ep)||src.includes("#print axioms "+ep.split(".").at(-1)));
  check("target.no_admissions."+t.module,!/\b(sorry|admit|native_decide|by_contra)\b/.test(src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  check("target.not_in_accepted_map."+t.module,!Object.hasOwn(load("pg_phase11prep04_actual622"),t.module));
 }
 const oldD=load("pg_phase11prep04_before_descriptor_json");
 eq("history.source04_target",b.descriptor.source_history.previous_phase11_source04,oldD.targets[0]);
 eq("history.source04_interface",b.descriptor.source_history.previous_source04_interface_binding,oldD.source_revision_compatibility);
 for(const [k,v]of Object.entries(oldD.source_history))eq("history.exact_root."+k,b.descriptor.source_history[k],v);
 for(const i of [1,2])eq("consumer.entire_descriptor_unchanged."+i,targets[i],oldD.targets[i]);
 eq("history.source04_scoping",b.descriptor.source_arithmetic_scoping,oldD.source_arithmetic_scoping);
 eq("history.old_compatibility",b.descriptor.source_revision_compatibility,oldD.source_revision_compatibility);
 const original=load("pg_phase11prep04_original_plan"),plan=b.proof_plan;
 eq("original.evidence_count",original.evidence.length,465);
 for(let i=0;i<465;i++)eq("original.complete_evidence_dictionary."+i,plan.evidence[i],original.evidence[i]);
 eq("original.prefix_complete",plan.evidence.slice(0,465),original.evidence);
 const extra=b.staging.evidence_copies.map(({bundle_path,...x})=>x).concat(b.staging.actual_metadata.map(({filename,...x})=>x));
 eq("evidence.exact_new_suffix",plan.evidence.slice(465),extra);eq("evidence.total",plan.evidence.length,540);
 eq("support_files.complete_unchanged",plan.support_files,load("pg_phase11prep04_before_proof_plan_json").support_files);
 eq("support_files.original_prefix",plan.support_files.slice(0,21),original.support_files);
 eq("control_installations.exact_unchanged",b.staging.source_control_bindings,oldC.SOURCE_CONTROL_BINDINGS.value);
 const closure=load("pg_phase11mem05_dependencies"),records=closure.complete_original_records,map=load("pg_phase11prep04_actual622");
 eq("accepted.input_count",Object.keys(map).length,622);eq("dependencies.count",Object.keys(records).length,102);eq("dependencies.names",Object.keys(records).sort(),closure.required_project_names.slice().sort());
 for(const [name,record]of Object.entries(records)){eq("accepted.complete_record."+name,record,map[name]);for(const imp of record.imports.filter(x=>x.startsWith("P196.")))check("accepted.dependency_present."+name+"."+imp,Object.hasOwn(records,imp));}
 const combined=JSON.parse(textOf(b.bundle.find(x=>x.path==="bundle/dependencies/COMPLETE_ORIGINAL102.json")));
 eq("accepted.complete102_records",combined.records,records);eq("accepted.complete102_count",combined.count,102);
 eq("pending.edges",b.staging.same_cohort_imports,[{module:order[1],imports:[order[0]]},{module:order[2],imports:[order[1]]}]);
 eq("pending.old_edges_unchanged",b.staging.same_cohort_imports,oldC.STAGING.value.same_cohort_imports);
 eq("pending.strict_predecessors_required",b.staging.same_batch_predecessors_require_successful_strict_gates,true);
 for(const [i,t]of targets.entries()){
  const current=new Set(),visit=name=>{if(current.has(name))return;current.add(name);if(records[name])for(const im of records[name].imports.filter(x=>x.startsWith("P196.")))visit(im);else if(order.indexOf(name)>=0&&order.indexOf(name)<i)for(const im of targets[order.indexOf(name)].imports.filter(x=>x.startsWith("P196.")))visit(im);};
  for(const im of t.imports.filter(x=>x.startsWith("P196.")))visit(im);
  const accepted=[...current].filter(x=>Object.hasOwn(records,x)).sort();
  eq("target.complete_original_closure."+t.module,accepted,t.required_project_dependency_names.slice().sort());
  eq("target.dependency_count."+t.module,accepted.length,t.required_project_dependency_count);
  check("target.pending_edges_are_earlier."+t.module,[...current].filter(x=>!Object.hasOwn(records,x)).every(x=>order.indexOf(x)>=0&&order.indexOf(x)<i));
 }
 const writes=load("pg_phase11prep04_write_inventory");
 eq("writes.data_count",writes.writes.filter(x=>x.kind!=="unchanged_validator_profile_installation").length,79);
 eq("writes.total_count",writes.writes.length,86);eq("writes.unique",new Set(writes.writes.map(x=>x.path)).size,86);
 eq("writes.staging_count",b.staging.fresh_write_count,86);
 eq("writes.bundle_count",b.staging.original_bundle_members,76);
 eq("writes.evidence_count",b.staging.evidence_copies.length,72);
 eq("writes.metadata_count",b.staging.actual_metadata.length,3);
 eq("writes.source_control_count",b.staging.source_control_bindings.length,7);
 for(const e of b.staging.evidence_copies){const member=b.bundle.find(x=>x.path==="bundle/"+e.bundle_path);eq("evidence.copy_pin."+e.path,{sha256:e.sha256,bytes:e.bytes},{sha256:member.sha256,bytes:member.bytes});check("evidence.current_prefix."+e.path,e.path.startsWith(ids.evidence+"/"));}
 eq("sparse.count",c.sparse_paths.length,164);eq("sparse.unique",new Set(c.sparse_paths).size,164);
 check("sparse.original_PACK_RECEIPT_materializer",c.sparse_paths.some(x=>x.endsWith("PACK_RECEIPT.json")));
 eq("limits.preparation_unchanged",constants.LIMITS,oldC.LIMITS.value);
 eq("limits.native_unchanged",constants.ORIGINAL_NATIVE_LIMITS,oldC.ORIGINAL_NATIVE_LIMITS.value);
 eq("limits.native_exact",{cpu:constants.ORIGINAL_NATIVE_LIMITS.proof_action_cpu_seconds,wall:constants.ORIGINAL_NATIVE_LIMITS.proof_action_wall_seconds,bytes:constants.ORIGINAL_NATIVE_LIMITS.address_space_bytes,threads:constants.ORIGINAL_NATIVE_LIMITS.threads,cpu_count:constants.ORIGINAL_NATIVE_LIMITS.cpu_affinity_count},{cpu:1200,wall:1210,bytes:8589934592,threads:1,cpu_count:1});
 eq("input.existing_validator",constants.INPUT_VALIDATOR_SHA,"c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231");
 eq("result.continuation",constants.NATIVE_RESULT_INTAKE.sha256,"ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2");
 check("roles.distinct",constants.INPUT_VALIDATOR_SHA!==constants.NATIVE_RESULT_INTAKE.sha256);
 eq("outer.runner_hash",c.outer_plan.runner.sha256,c.driver_pin.sha256);eq("outer.runner_size",c.outer_plan.runner.bytes,c.driver_pin.bytes);
 check("workflow.plan_binding",c.workflow.includes(c.outer_plan_pin.sha256));
 check("workflow.current_failure_plan",c.workflow.includes(ids.source_plan));
 check("workflow.current_failure_evidence",c.workflow.includes(ids.evidence));
 check("workflow.no_old_failure_plan",!c.workflow.includes("phase_eleven_carry_sixth02_source_pins.json"));
 check("workflow.no_old_failure_evidence",!c.workflow.includes("phase_eleven_carry_sixth_from_fixed622_v2"));
 store("pg_phase11prep04_core_checks",rows);
 store("pg_phase11prep04_current_constants",constants);
 return {checks:rows.length,passed:rows.filter(x=>x.pass).length,failures:rows.filter(x=>!x.pass)};
})