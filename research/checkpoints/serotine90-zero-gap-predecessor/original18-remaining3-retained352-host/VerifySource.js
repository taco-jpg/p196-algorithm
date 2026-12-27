function verifyRemainingThreeRetained352Host(input,U){
 const rows=[];function ok(name,value){if(!value)throw Error(name);rows.push({name,pass:true});}
 const eq=(a,b)=>U.equalLosslessValues(a,b),id=raw=>U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes));
 const pin=r=>({bytes:r.bytes===undefined?r.size:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const rawid=r=>U.rawIdentity(r.encoding==="base64"?U.decodeCanonicalBase64(r.body,U.LIMITS.logical_record_bytes):U.utf8Encode(r.body,U.LIMITS.logical_record_bytes));
 const d="research/checkpoints/serotine90-zero-gap-predecessor/original18-remaining3-retained352-host",files=input.selected_files;
 ok("source-only",input.schema==="p196-remaining3-retained352-complete-author-source-input-v1"&&Object.values(input.operations).every(x=>x===0));
 ok("complete111-files",Object.keys(files).length===111);
 for(const[p,r]of Object.entries(files))ok("bytes:"+p,eq(rawid(r),pin(r.record))&&!p.startsWith("/")&&!p.split("/").some(x=>["",".",".."].includes(x)));
 const text=p=>files[p].body,H=text(d+"/remaining3_host.py"),S=JSON.parse(text(d+"/host-spec.json")),W=text(d+"/workflow.inactive.yml"),A=JSON.parse(text(d+"/run-activation.json")),C=S.component.directory,Q=JSON.parse(text(C+"/scope.json")),G=text(C+"/original18_remaining3_after352.py"),T=JSON.parse(text(C+"/inactive-binding.json"));
 const parser=Function("return ("+input.python_function_parser+");")(),functions=parser(H);
 function fn(name,indent){const v=functions.filter(x=>x.name===name&&x.indent===indent);ok("single-function:"+name,v.length===1);return v[0].body;}
 const read=fn("authenticate_current352_primary",4),bind=fn("actual_component_binding",4),prep=fn("source_preflight",0),run=fn("run",4),execute=fn("execute_component",4),collect=fn("collect",0),exp=fn("export_original_component_bindings",0);
 ok("literal-component4",id(G).computed_git_blob==="8a297eb8dfb2d31b494dde9c86924941198cf49c"&&id(text(C+"/scope.json")).computed_git_blob==="4ef858ad7e38f75c9e71d2b817b686a5e106c863"&&id(text(C+"/inactive-binding.json")).computed_git_blob==="c999adb185a0b2dfbd0ab5d0610c5328d62f3457"&&id(text(C+"/helpers/accepted352_prefix.py")).computed_git_blob==="1c1171386699bb2f427e71365b547ccc6aebfc35");
 const needed={};for(const r of [...Q.fixed_input_files,...Q.helpers])needed[C+"/"+r.path]=pin(r.record);
 for(const[p,r]of [["original18_remaining3_after352.py",S.component.controller],["scope.json",S.component.spec],["inactive-binding.json",S.component.binding_template]])needed[C+"/"+p]=r;
 needed[S.transport.path]=pin(S.transport);
 ok("complete107-read-closure",Object.keys(needed).length===107&&eq(needed,Object.fromEntries(S.source_files.map(r=>[r.path,pin(r)])))&&Object.entries(needed).every(([p,r])=>files[p]&&eq(pin(files[p].record),r)));
 ok("scope3-5-60-9",eq(S.component.unchanged_scope,{new_modules:3,full_endpoints:5,explicit_arguments:60,native_stages:9})&&Q.counts.fresh_modules===3&&Q.counts.new_full_endpoints===5&&Q.counts.explicit_arguments===60&&Q.counts.native_stages===9);
 ok("context31-80-86-34-89",Q.counts.retained_parent_objects===31&&Q.counts.retained_parent_context_files===80&&Q.counts.initial_context_files===86&&Q.counts.final_context_objects===34&&Q.counts.final_context_files===89&&Object.keys(Q.accepted352.restored_context).length===80);
 ok("base25-context60",Object.keys(Q.parent_context).length===60&&Object.keys(Q.parent_context).filter(p=>p.endsWith(".olean")).length===25);
 ok("accepted-reruns0",["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"].every(k=>Q.counts[k]===0));
 ok("native-controls",eq(Q.limits,S.native_limits)&&eq(Q.preparation_limits,S.preparation_limits)&&Q.limits.overall_wall_seconds===1800&&Q.limits.overall_cpu_seconds===1800&&Q.limits.virtual_memory_bytes===8589934592&&Q.limits.one_cpu&&Q.limits.threads===1);
 ok("1200-prior662-605",eq(Q.retry_budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(Q.retry_budget.aggregate_debit,{wall_seconds:662,cpu_seconds:605})&&S.component.native_prior_debits.wall_seconds===662&&S.component.native_prior_debits.cpu_seconds===605&&Q.retry_budget.accepted_prefix_cost_refunded===false);
 ok("three-targets",eq(Q.targets.map(r=>r.module),["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88PrefixAgeCertificate","P196.Actual196NongrowthAdjacency.ZeroGapOriginal88UnguardedReturn","P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestIncomingProfile"]));
 ok("parent-failure",Q.accepted352.whole_batch_outcome==="FAILURE"&&Q.accepted352.failed_object_installed===false&&Q.accepted352.after_native_compiler_observation===null&&S.parent.observed_host_status==="FAILED_NO_FULL_FIVE_MODULE_ACCEPTANCE"&&S.parent.observed_acceptance_present===false);
 ok("actual352-primary",eq(S.parent.artifact,{id:17966102054,bytes:3706539217,sha256:"354053b8e49b4b8b0a4541ec4990539ef57cc70c04b9ad2f16ff72860107fe6c"}));
 ok("binding-count1261",eq(S.parent.primary_binding_record,{bytes:410672,computed_git_blob:"ee341afe2511e92c8abcb82f26f2a23bd08e360f",sha256:"2d442ef7d649e890b10db52ea6605fc430e0da19e38a6dd715202c021ca5158b"})&&S.parent.primary_payload_files===1260&&S.parent.regular_files===1261);
 ok("5GiB-custody",S.limits.parent_max_archive_bytes===5368709120&&S.limits.parent_expanded_bytes===5368709120&&S.limits.collection_total_bytes===10737418240&&S.parent.artifact.bytes<S.limits.parent_max_archive_bytes);
 ok("all54-originals",S.accepted352.original_native_records.length===52&&S.accepted352.original_binding_records.length===2&&Object.keys(Q.accepted352.originals).length===54&&read.includes("len(original352_records) == 54"));
 ok("three-physical-inputs",Object.keys(S.restored_current_objects).length===3&&read.includes('for field in ("source","audit","object"):'));
 for(const[m,r]of Object.entries(S.restored_current_objects)){const expected=m===Q.accepted340.module?Q.accepted340.object:Q.accepted352.objects[m];ok("physical-object:"+m,eq(r.object,pin(expected))&&["source_member","audit_member","object_member"].every(k=>r[k].startsWith("child/context/")));}
 for(const name of ["root","peer"]){const r=Q.accepted352.authority[name],value=JSON.parse(text(C+"/"+r.path));ok("authority-bytes:"+name,eq(rawid(files[C+"/"+r.path]),pin(r)));for(let j=0;j<r.checks.length;j++){const c=r.checks[j];let x=value;for(const k of c.path)x=x[k];ok("authority-field:"+name+":"+j,eq(x,c.equals));}}
 const tests=[
 ["read-member-bijection",read.includes('set(members) == {prefix+name for name in files} | {binding_name}')],
 ["stream-every-payload",read.includes('for name in sorted(files,key=lambda x:members[prefix+x].header_offset):')&&read.includes('self.stream_member(archive,members[prefix+name],files[name],destination)')],
 ["preserve-complete349-snapshot",read.includes('== set(old_selected)')&&read.includes('validation["materialized_original_records"] == original_rows')],
 ["no-349-duplicate",S.derived_archive.extract_whole349_copy===false&&!read.includes('destination = self.out/self.spec["paths"]["derived_next18_archive"]')&&!H.includes("def materialize_parent27")&&!H.includes("def retire_derived_next18")],
 ["local-compact-only",read.includes('destination = self.out/self.spec["paths"]["compact_archive"]')&&S.forbidden_artifact_ids.includes(17951617177)&&S.forbidden_artifact_ids.includes(17964920078)],
 ["original-guard-order",prep.indexOf("require_future_parent_ready(spec)")<prep.indexOf("h.current_environment(spec)")&&prep.includes('for name in ("root","peer"):')],
 ["physical-object-binding",bind.includes('accepted352_objects=accepted352')&&bind.includes('accepted340_object=accepted')&&bind.includes('ROOT_BOUND_AUTHENTICATED_CURRENT_CARRIER_MEMBERS')&&bind.includes('location["root_directory"] == accepted340_location["root_directory"]')],
 ["component-entry-state",bind.includes("ROOT_BOUND_COMPACT25_EXISTING_SUPPLIERS_ACCEPTED352_FOR_THREE_FRESH")&&bind.includes("RESTORE_ACCEPTED25_MERGE_EXISTING3_RESTORE340_RESTORE352_BUILD_THREE_NEW")&&T.state==="INACTIVE_SOURCE_ONLY_THREE_REMAINING_CURRENT_CARRIER_AND_EXECUTION_UNBOUND"],
 ["only-three-effective-paths",execute.includes('binding.update(input_root=str(prepared.root), runtime_root=str(prepared.runtime),')&&execute.includes('whole_current_carrier_custody=str(prepared.archive))')&&execute.includes("self.component.OriginalRemainingThree(")],
 ["literal-publication-names",bind.includes('directory / "inactive-binding.json"')&&prep.includes('directory / "original18_remaining3_after352.py"')&&G.includes('g.read_pinned(HERE, "scope.json"')],
 ["intake-before-native",run.indexOf("self.current_job(token)")<run.indexOf("self.acquire(token)")&&run.indexOf("self.acquire(token)")<run.indexOf("self.authenticate_current352_primary(path)")&&run.indexOf("self.authenticate_current352_primary(path)")<run.indexOf("self.execute_component()")],
 ["preserve-whole-primary",collect.includes('spec["paths"]["archive"], spec["paths"]["partial"]')&&!collect.includes(".unlink(")&&collect.includes('"whole349_duplicate_extractions":0')],
 ["bindings-before-large-hash",collect.indexOf("export_original_component_bindings(spec, out)")<collect.indexOf("os.walk(out, followlinks=False)")&&collect.includes('os.rename(path, target)')],
 ["truthful-binding-absence",exp.includes("missing.append(member)")&&exp.includes('identity(raw) == record')&&exp.includes('"COMPLETE_ORIGINAL_BYTES"')&&exp.includes('"native_acceptance_claimed": False')],
 ["no-current-Fifteen-adapter",Q.targets.every(t=>!t.module.endsWith("Fifteen"))&&!execute.includes("parse_axioms")],
 ["primary-only-short-upload",W.includes("include-hidden-files: true")&&!W.includes("steps.compact.outputs.paths")&&!W.includes("id: compact")&&S.companion.enabled===false],
 ["finite-workflow",W.includes("timeout-minutes: 90")&&W.includes("ulimit -v 8388608")&&W.includes('LEAN_NUM_THREADS: "1"')&&W.includes('KERNEL_REPLAY_JOBS: "1"')],
 ["two-path-activation",prep.includes('changed == {w["active_path"]: "A", w["activation_path"]: "M"}')&&prep.includes("len(delta) == 5")&&A.state==="INACTIVE_SOURCE_ONLY"],
 ["future-null",["base_commit","root_host_review","fresh_carrier_clearance"].every(k=>A[k]===null)&&Object.values(S.future).every(v=>v===null)],
 ["hosted-AST-not-run-here",prep.includes('ast.parse(own_raw.decode("utf-8")')&&prep.includes('ast.parse(body.decode("utf-8")')&&input.operations.python_ast_execution===0]];
 for(const[n,v]of tests)ok(n,v);
 const exportCfg=S.host_binding_export;
 ok("separate-binding-contract",eq(exportCfg.members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"])&&exportCfg.native_raw_members_added===0&&exportCfg.missing_originals_synthesized===0&&exportCfg.maximum_files===2&&exportCfg.prefix==="REMAINING3_HOST_BINDING"&&exportCfg.first_transfer_id===8700000000&&exportCfg.per_file_bytes===1048576&&exportCfg.total_original_bytes===2097152&&exportCfg.console_bytes===4194304&&exportCfg.chunk_base64_bytes===16384&&exportCfg.wall_seconds===20);
 ok("selected-byte-pins",A.controller_git_blob===id(H).computed_git_blob&&A.spec_git_blob===id(text(d+"/host-spec.json")).computed_git_blob&&A.workflow_git_blob===id(W).computed_git_blob&&W.includes(A.controller_git_blob)&&W.includes(A.spec_git_blob)&&H.includes('SPEC_GIT = "'+A.spec_git_blob+'"'));
 const native=["compact25-validation.json","accepted28-validation.json","accepted29-prefix340-validation.json","accepted31-prefix352-validation.json","original18-remaining3-acceptance.json","attempt-result.json"];
 for(const p of ["before-native","after-native"]){native.push("compiler-"+p+".json");for(const f of ["started.json","process-result.json","stdout.bin","stderr.bin"])native.push("stages/compiler-"+p+"/"+f);}
 for(let j=1;j<=9;j++){const n=String(j).padStart(2,"0")+"-"+["compile","replay","audit"][(j-1)%3];native.push("stage-inputs/"+n+".json","stage-results/"+n+".json");for(const f of ["started.json","process-result.json","stdout.bin","stderr.bin"])native.push("stages/"+n+"/"+f);}
 ok("exact70-success-only",native.length===70&&eq(native.sort(),S.output_raw_contract.success_native_members)&&S.output_raw_contract.full_success_only&&S.output_raw_contract.missing_on_failure_not_synthesized);
 const transport=text(d+"/helpers/custody_transport.py");
 ok("literal-safe-transport",id(transport).computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"&&transport.includes('self.counts["parent_archive_endpoint_requests"] == 0')&&transport.includes('self.counts["parent_storage_transfers"] = 1')&&transport.includes('name not in names and not info.flag_bits & 1')&&transport.includes('not (set(members) & directories)')&&transport.includes('with archive.open(info, "r") as source:'));
 ok("current-attempt-metadata",S.current_job_metadata.endpoint_template.includes("/attempts/1/jobs?per_page=100")&&S.current_job_metadata.requests===1);
 const J=input.inverse.value;
 ok("complete-five-pair34-stage-inverse",J.pairs.length===5&&J.counts.stages===34&&J.counts.positions===34&&eq(id(JSON.stringify(J,null,2)+"\n"),input.inverse.record));
 for(const p of J.pairs){ok("pair-identities:"+p.path,eq(id(p.before.body),p.before.record)&&eq(id(p.after.body),p.after.record));let value=p.before.body;
  for(const st of p.stages){ok("stage-before:"+st.label,eq(id(value),st.before));for(const at of [...st.positions].reverse()){if(value.slice(at,at+st.old.length)!==st.old)throw Error("old span");value=value.slice(0,at)+st.new+value.slice(at+st.old.length);}ok("stage-after:"+st.label,eq(id(value),st.after));}
  ok("whole-forward:"+p.path,value===p.after.body&&text(p.path)===value);
  for(const st of [...p.stages].reverse()){let delta=0;const positions=st.positions.map(at=>{const x=at+delta;delta+=st.new.length-st.old.length;return x;});for(const at of [...positions].reverse()){if(value.slice(at,at+st.new.length)!==st.new)throw Error("new span");value=value.slice(0,at)+st.old+value.slice(at+st.new.length);}}
  ok("whole-inverse:"+p.path,value===p.before.body);
 }
 return {schema:"p196-remaining3-retained352-author-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_RUNTIME_EXECUTION",count:rows.length,checks:rows,scope:{modules:3,endpoints:5,arguments:60,stages:9,parent_objects:31,parent_files:80,initial_files:86,final_objects:34,final_files:89,success_raw_originals:70,separate_bindings:2},selection:{host:id(H),spec:id(text(d+"/host-spec.json")),workflow:id(W),activation:id(text(d+"/run-activation.json"))},operations:input.operations,old_component_suites_reproduced:0,native_success_claimed:false};
}
