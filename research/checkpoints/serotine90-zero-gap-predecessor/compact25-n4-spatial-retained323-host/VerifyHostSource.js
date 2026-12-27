function verifyN4Spatial323Host(x) {
  const U=new Function(x.utility_source+";return P196RawDataBytes;")();
  const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const can=v=>v===null||typeof v!=="object"?v:Array.isArray(v)?v.map(can):Object.fromEntries(Object.keys(v).sort().map(k=>[k,can(v[k])]));
  const eq=(a,b)=>JSON.stringify(can(a))===JSON.stringify(can(b));
  const pin=r=>({bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.computed_git_blob||r.git_blob});
  const checks=[],C=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS"});};
  const inv=x.inverse,s=x.spec,a=x.activation;let stages=0,positions=0;
  C("source-only boundary",!x.python_or_AST_executed&&!x.native_executed&&x.provider_requests===0&&x.reference_changes===0);
  C("complete15 file pairs",inv.files.length===15&&inv.changed_files===4&&inv.unchanged_files===11);
  for(const f of inv.files) {
    C("whole pair identity "+f.path,eq(id(f.before),pin(f.before_record))&&eq(id(f.after),pin(f.after_record)));
    let text=f.before;
    for(const st of f.stages){
      if(!st.positions.every((p,i)=>Number.isSafeInteger(p)&&p>=0&&(i===0||p>st.positions[i-1])))throw Error("position order");
      for(const p of [...st.positions].reverse()){if(text.slice(p,p+st.before_fragment.length)!==st.before_fragment)throw Error("forward "+st.label);text=text.slice(0,p)+st.after_fragment+text.slice(p+st.before_fragment.length);}
      stages++;positions+=st.positions.length;
    }
    C("forward result "+f.path,text===f.after);
    for(const st of [...f.stages].reverse())for(const p of st.positions.map((p,i)=>p+i*(st.after_fragment.length-st.before_fragment.length)).reverse()){if(text.slice(p,p+st.after_fragment.length)!==st.after_fragment)throw Error("inverse "+st.label);text=text.slice(0,p)+st.before_fragment+text.slice(p+st.after_fragment.length);}
    C("inverse result "+f.path,text===f.before);
  }
  C("47 stages66 positions",stages===47&&positions===66&&inv.stage_count===47&&inv.position_count===66);
  const f=p=>{const z=inv.files.find(z=>z.path===p);if(!z)throw Error("missing "+p);return z;},b=p=>f(p).after;
  const host=b(s.workflow.controller_path),workflow=b(s.workflow.inactive_path),dir=s.component.directory;
  const component=b(dir+"/fresh2.py"),scope=JSON.parse(b(dir+"/scope.json")),template=JSON.parse(b(dir+"/run-binding.inactive.json"));
  C("spec and activation bodies",eq(JSON.parse(b(s.workflow.spec_path)),s)&&eq(JSON.parse(b(s.workflow.activation_path)),a));
  C("four final host identities",eq([id(host).computed_git_blob,id(b(s.workflow.spec_path)).computed_git_blob,id(workflow).computed_git_blob,id(b(s.workflow.activation_path)).computed_git_blob],["c6eccdd8decc1b2a3e8d41ef61f04f34bd20a0f2","7ad6364b0d2eaea098adf7eaaa6342049f3269a1","1aafd5006beb6dd69d8cb3678bb8a41cb7dc910d","26000b20b4f7cd51563f0ba388680c186e8af775"]));
  C("10 literal owner component files",x.component_index.selected_runtime.length===10&&x.component_index.selected_runtime.every(r=>f(dir+"/"+r.path).before===b(dir+"/"+r.path)&&eq(pin(r.record),id(b(dir+"/"+r.path)))));
  C("11 source map identities",s.source_files.length===11&&s.source_files.every(r=>eq(pin(r),id(b(r.path)))));
  C("full7 and full9 Foundation-only",scope.targets.length===2&&eq(scope.targets.map(t=>t.full_statements[0].explicit_arguments),[7,9])&&scope.targets.every(t=>eq(t.imports,["P196.Foundations.LychrelDigitSums"])));
  C("six stages25to27 and60to66",eq(s.component.unchanged_scope,{new_modules:2,full_endpoints:2,explicit_arguments:16,native_stages:6})&&scope.counts.retained_parent_objects===25&&scope.counts.retained_parent_context_files===60&&scope.counts.final_context_objects===27&&scope.counts.final_context_files===66);
  C("1190 cumulative and1200 stage caps",scope.targets.every(t=>eq(t.module_limits,{native_wall_seconds:1190,native_cpu_seconds:1190,cleanup_wall_seconds:3})&&eq(t.stage_limits,{wall_seconds:1200,cpu_seconds:1200}))&&eq(s.component.per_module_limits,scope.targets[0].module_limits)&&eq(s.component.per_stage_limits,scope.targets[0].stage_limits));
  C("unchanged native and preparation limits",eq(s.native_limits,scope.limits)&&eq(s.preparation_limits,scope.preparation_limits)&&scope.limits.per_audit_wall_seconds===60&&scope.limits.overall_wall_seconds===1800&&scope.limits.virtual_memory_bytes===8589934592);
  C("actual N4 ilean outside66",scope.targets[0].auxiliary_ilean.part_of_strict_context===false&&scope.targets[0].auxiliary_ilean.required_after_compile===true&&scope.targets[1].auxiliary_ilean===null&&s.component.N4_auxiliary_ilean.path==="child/evidence/"+scope.targets[0].auxiliary_ilean.evidence_path);
  const transport=b(s.transport.path);
  C("cfac unchanged transport helper",id(transport).computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5");
  C("nine inherited methods literal",eq(s.reused_transport_methods,["remaining","auth_headers","current_job","response_parent","acquire","zip_members","read_member","stream_member","normalized_upload_members"])&&x.inherited_methods.length===9&&x.inherited_methods.every(m=>transport.includes(m.body)));
  C("literal file and environment helpers",x.inherited_top_functions.length===4&&x.inherited_top_functions.every(m=>transport.includes(m.body)));
  const p=s.parent,c=s.compact_parent;
  C("only actual323 acquisition identity",eq(p.artifact,{id:17953300472,bytes:1305798291,sha256:"f7485a1328bc9607183d47e614e1eab7ea94b0a7de0fd6d51ff271f972f1888c"})&&!s.forbidden_artifact_ids.includes(p.artifact.id));
  C("actual323 source base run job",p.source_commit==="ae10913c3ba6034d36c095045057ff53528ffadc"&&p.base_commit==="72a6a4175b187fce03269a46b832a5e5f1e4e1ae"&&p.run_id===52051810530&&p.job_id===160944391370&&p.attempt===1);
  C("actual binding4005",eq(pin(p.binding),{bytes:121841,computed_git_blob:"4005d12e8fcbd6e480f04f4ceed8c62da5c5c714",sha256:"ac9d1f5589696ee308860e363b95f125fb97c2c407353fe1676977b431781159"}));
  C("fixed observed prefix and462 files",p.payload_files===461&&p.regular_files===462&&p.upload_prefix==="p196-compact25-fresh2-host-evidence/"&&p.upload_root_observation.exact_line.includes("The least common ancestor is /home/runner/work/_temp."));
  C("exact local320 is forbidden network parent",eq(c.artifact,{id:17951617177,bytes:622486777,sha256:"5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3"})&&s.forbidden_artifact_ids.includes(c.artifact.id)&&p.retained_compact_member==="original/compact320.zip"&&c.selected_files===211&&c.regular_files===212);
  C("historical selection and primary remain distinct",c.selection_record===null&&c.selection_identity_mode==="FIXED_MEMBER_OF_AUTHENTICATED_COMPACT_ZIP"&&c.primary_binding_record.git_blob==="033691bdcc963099ab0754ec3067e1ce2d5011cc"&&c.primary_artifact.id===17951910982);
  const old=x.original323_producer,os=JSON.parse(old.host_spec.body);
  C("literal actual323 producer source",id(old.host_controller.body).computed_git_blob==="46da8a3302d7983133bea3f07e028e78d926bd56"&&id(old.host_spec.body).computed_git_blob==="f3a9bc9ec15c077a54b961cb7905ebfe6447adb2");
  const rec=Object.fromEntries(os.source_files.map(r=>[r.path,pin(r)]));
  for(const [key,g] of [["controller_path","46da8a3302d7983133bea3f07e028e78d926bd56"],["spec_path","f3a9bc9ec15c077a54b961cb7905ebfe6447adb2"],["inactive_path","4a74c70135fe41c27677ae03382247e71eeaa97b"]])rec[os.workflow[key]]=pin(inv.files.find(z=>z.before_record.computed_git_blob===g).before_record);
  C("all14 producer source bindings",Object.keys(rec).length===14&&eq(rec,p.reviewed_source_records));
  C("historical workflow scope and compact source",eq(p.workflow,os.workflow)&&eq(p.native_scope,os.component.unchanged_scope)&&eq(c,os.parent));
  const auth=host.slice(host.indexOf("    def authenticate_current323("),host.indexOf("    def actual_component_binding("));
  const collector=old.host_controller.body.slice(old.host_controller.body.indexOf("def collect("),old.host_controller.body.indexOf("\ndef main("));
  C("new binding field reads match real producer",Array.from(auth.matchAll(/\bbinding\["([^"]+)"\]/g),m=>m[1]).every(k=>collector.includes('"'+k+'":')));
  C("current observed pointers match producer",["observed_parent_validation","observed_fresh2_acceptance","observed_attempt","exact_runtime_zip_retained"].every(k=>collector.includes('"'+k+'":')&&auth.includes('("'+k+'",')));
  C("current result fields match producer",Array.from(auth.matchAll(/\bresult\["([^"]+)"\]/g),m=>m[1]).every(k=>old.host_controller.body.includes('"'+k+'":')));
  C("current success status matches actual component",old.native_component.body.includes('self.status = "'+p.original_host_success_status+'"'));
  C("current raw byte schema exact",auth.includes('set(expected) == {"bytes", "sha256", "computed_git_blob"}')&&transport.includes('rec = {"bytes": total, "sha256": h.hexdigest(), "computed_git_blob": g.hexdigest()}'));
  C("complete full-member set before native",auth.includes('set(members) == set(binding["files"]) | {p["binding"]["member"]}')&&auth.includes('self.stream_member(archive, info, expected, destination)')&&auth.includes('len(records) == p["regular_files"]'));
  C("sole historical compact extraction with full identity",auth.includes('destination = nested')&&auth.includes('destination = None')&&auth.includes('expected_record(self.compact_record, records[p["retained_compact_member"]]')&&auth.includes('h.fingerprint(path.lstat()) == before'));
  C("exact original job and raw metadata joins",auth.includes('job["id"] == p["job_id"]')&&auth.includes('job["head_sha"] == p["source_commit"]')&&auth.includes('projected(job_binding["raw_metadata_record"])'));
  C("current323 precedes historical component binding",host.includes("path = self.acquire(token)\n        self.authenticate_current323(path)\n        self.execute_component()")&&host.includes("require(self.current323_authenticated and self.compact_record is not None,"));
  C("local320 never relabelled323",host.includes('parent = self.spec["compact_parent"]')&&host.includes('whole_compact_carrier_custody=str(self.out / self.spec["paths"]["compact_archive"]))')&&host.includes('prepared.archive == self.out / self.spec["paths"]["compact_archive"],'));
  C("current323 outputs not installed",auth.includes('"current323_native_outputs_installed": 0')&&auth.includes('"new_component_dependency_scope": "EXACT_ORIGINAL317_PARENT25"')&&eq(template.parent,scope.admitted_parent));
  C("inactive owner component state exact",template.state==="INACTIVE_SOURCE_ONLY_OWNER_REVIEW_AND_EXECUTION_UNBOUND"&&host.includes('binding["state"] == "'+template.state+'"'));
  C("component API names defined",["load_spec","check_binding"].every(n=>component.includes("def "+n+"("))&&component.includes("class CompactInput:")&&component.includes("class FreshTwo(g.StandaloneGate):"));
  C("unchanged physical preparation and native delegation",host.includes("prepared.authenticate().materialize_runtime()")&&host.includes("gate = self.component.FreshTwo(self.scope, self.scope_raw, binding, bound_raw, prepared)")&&host.includes("gate.close_receipt(failure)"));
  C("concrete owned component paths",s.paths.materialized_input_directory===scope.paths.input_directory&&s.paths.runtime_directory===scope.paths.runtime_directory&&s.paths.child_work_directory==="p196-original18-standalone");
  C("direct spec parent and path accesses exist",Array.from(host.matchAll(/\bspec\["([^"]+)"\]/g),m=>m[1]).every(k=>Object.hasOwn(s,k))&&Array.from(auth.matchAll(/\bp\["([^"]+)"\]/g),m=>m[1]).every(k=>Object.hasOwn(p,k))&&Array.from(host.matchAll(/\["paths"\]\["([^"]+)"\]/g),m=>m[1]).every(k=>Object.hasOwn(s.paths,k)));
  C("one metadata one current intake zero historical intake",s.current_job_metadata.requests===1&&s.current_job_metadata.original_provider_metadata_calls===0&&s.counts.current323_archive_endpoint_requests===1&&s.counts.historical_compact320_archive_requests===0&&s.counts.historical_archive_requests===0);
  C("counter first and full hash before rename",x.inherited_methods.find(m=>m.name==="response_parent").body.includes('self.counts["parent_archive_endpoint_requests"] = 1')&&x.inherited_methods.find(m=>m.name==="acquire").body.indexOf('require(total == art["bytes"]')<x.inherited_methods.find(m=>m.name==="acquire").body.indexOf("partial.rename(final)"));
  C("collector observes small counter before large reads",host.indexOf("# Observe the small original counter")<host.indexOf("for directory, dirs, names in os.walk(out")&&host.includes("counts is not None"));
  C("current and historical custody explicit",host.includes('"parent_current323_artifact": art')&&host.includes('"retained_compact320_record": compact_record')&&host.includes('"historical_compact320_artifact": spec["compact_parent"]["artifact"]'));
  C("whole child and auxiliary receipt retained",host.includes('("child", "child_work_directory", "child_directory")')&&host.includes('"observed_N4_ilean": files.get(spec["component"]["N4_auxiliary_ilean"]["path"])')&&host.includes('"observed_N4_ilean_receipt": files.get(spec["component"]["N4_auxiliary_ilean"]["receipt"])'));
  C("collector claims no native acceptance",host.includes('"native_acceptance_claimed_by_collector": False')&&host.includes('"collector_provider_requests": 0')&&host.includes('"collector_native_processes": 0'));
  C("always upload all owned evidence roots",workflow.includes("if: always()")&&workflow.includes(s.paths.output_directory)&&workflow.includes(s.paths.child_work_directory)&&workflow.includes(s.paths.materialized_input_directory));
  C("hidden files retained and no runtime installer",workflow.includes("include-hidden-files: true")&&!workflow.includes("elan")&&!workflow.includes("curl "));
  C("own branch and path trigger",workflow.includes("      - "+s.branch)&&workflow.includes("      - "+s.workflow.active_path)&&workflow.includes("cancel-in-progress: false"));
  C("workflow pins exact code and spec",workflow.includes(id(host).computed_git_blob)&&workflow.includes(id(b(s.workflow.spec_path)).computed_git_blob));
  C("AST imports and source preflight precede intake",workflow.indexOf(" preflight")<workflow.indexOf(" run\n")&&host.includes("ast.parse(own_raw")&&host.includes('ast.parse(body.decode("utf-8")')&&host.includes("component.load_spec()"));
  C("bounded workflow memory and thread",workflow.includes("ulimit -v 8388608")&&workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes("timeout-minutes: 60"));
  C("only two activation paths",host.includes('changed == {w["active_path"]: "A", w["activation_path"]: "M"}')&&host.includes("len(delta) == 5"));
  C("activation exact current parent and source pins",a.parent_artifact_id===17953300472&&a.controller_git_blob===id(host).computed_git_blob&&a.spec_git_blob===id(b(s.workflow.spec_path)).computed_git_blob&&a.workflow_git_blob===id(workflow).computed_git_blob);
  C("Root and three owner reviews null until bound",["base_commit","root_host_review","fresh_carrier_clearance","owner_review_82","owner_review_295","owner_review_356"].every(k=>a[k]===null&&host.includes('"'+k+'"'))&&eq(s.dispatch_reviews_required,["82","295","356"]));
  C("future source run and carrier all null",Object.values(s.future).every(v=>v===null));
  const patterns=["/.github/workflows/","/"+s.component.directory+"/","/"+s.workflow.packet_directory+"/"];
  C("all15 paths covered by three sparse roots",patterns.every(p=>workflow.includes(p))&&inv.files.every(z=>patterns.some(p=>("/"+z.path).startsWith(p))));
  C("no32 or31 target substitution",scope.targets.every(t=>!["33a66f183d07ce8a219b345ea4e3015cdb785efc","9004e7b8edf4694d12c615b54ad865fe5803e371"].includes(t.source.git_blob||t.source.computed_git_blob)));
  return {schema:"p196-n4-spatial-current323-host-source-checks-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,failed_count:0,checks,
    selected_host:{controller:id(host),spec:id(b(s.workflow.spec_path)),workflow:id(workflow),activation:id(b(s.workflow.activation_path))},
    inverse:{files:15,changed:4,unchanged:11,stages,positions},
    scope:{modules:2,full_endpoints:2,explicit_arguments:16,native_stages:6,retained_objects:25,final_objects:27,retained_context:60,final_context:66,N4_auxiliary_ilean_outside_context:true},
    transport:{current323_artifact:17953300472,payload_files:461,regular_files:462,local_historical_compact320_artifact:17951617177},
    qualification:"Source byte/inverse/interface checks only. No Python AST, Lean, native controller, provider payload, or prior mathematical verifier executed. Live whole-binding and member authentication remains required."};
}
