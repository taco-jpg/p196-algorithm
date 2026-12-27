function verifyUnused51Gate({files,rows},H){
 const checks=[],check=(id,ok)=>checks.push({id,passed:!!ok}),eq=(id,a,b)=>check(id,H.canon(a)===H.canon(b));
 const J=n=>JSON.parse(files[n]),F=H.fingerprint,idx=Object.fromEntries(rows.map(r=>[r.path,r]));
 const scope={accepted_inputs:51,new_modules:1,new_endpoints:1,native_stages:3};
 const module="P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenthSupport";
 const prefix="prior/equalities51_actual/",pins=J("gate_pins.json"),old=J(prefix+"gate_pins.json");
 const req=J("CONTROL_REVIEW_REQUIREMENTS.json"),oldreview=J(prefix+"INDEPENDENT_CONTROL_REVIEW.json");
 const oldreq=J(prefix+"CONTROL_REVIEW_REQUIREMENTS.json");
 eq("scope",pins.new_scope,scope);check("disabled",pins.enabled===false);
 check("schema",pins.schema==="p196-r64-eight18-fourteenth-unused-parameters-native-v1");
 check("fresh-owned-route",pins.proposed_branch==="research/f86-eight18-fourteenth-unused-parameters-native-20261225"&&pins.proposed_workflow===".github/workflows/research-f86-eight18-fourteenth-unused-parameters-native-20261225.yml");
 eq("resources-inherited-exact",pins.limits,old.limits);eq("runtime-inherited-exact",pins.runtime,old.runtime);
 eq("resources-exact",pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864});
 check("toolchain-inherited",pins.toolchain===old.toolchain&&pins.toolchain==="leanprover/lean4:v4.19.0");
 check("old-actual51-activation",old.enabled===true&&old.native_task_fence===2&&Object.keys(old.files).length===3280);eq("old-scope",old.new_scope,scope);
 check("old-actual-pins",F(files[prefix+"gate_pins.json"]).sha256==="0eb1bf5eff300c9e48d1f538c281548b346b31e36cc2e112093dfc2086bc1128");
 check("genuine-prior-controls",F(files[prefix+"INDEPENDENT_CONTROL_REVIEW.json"]).bytes===533953&&F(files[prefix+"INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="a0be5fc8994b07c021be5474b212069a688934953a26218fe5ecfeac9d6e6b09");
 check("old-review-status",oldreview.schema===1&&oldreview.status==="PASS_EIGHT18_FOURTEENTH_EQUALITIES51_SOURCE_CONTROL_REVIEW_INACTIVE");
 eq("old-review-scope",oldreview.approved_scope,scope);eq("old-review-limits",oldreview.approved_limits,old.limits);
 eq("old18-code-approval",oldreview.approved_code_sha256,Object.fromEntries(oldreq.approved_code_files.map(n=>[n,old.files[n]])));
 check("old18-code-count",oldreq.approved_code_files.length===18);
 eq("old-complete-immutable-approval",oldreview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(old.files).filter(([n])=>n!=="INDEPENDENT_CONTROL_REVIEW.json")));
 eq("old-closure-approval",oldreview.approved_operative_closure,old.closure);
 check("old-workflow-and-handoff",oldreview.approved_workflow_sha256===old.files["WORKFLOW.yml"]&&oldreview.approved_input_handoff_sha256===old.files["ACCEPTED51_HANDOFF.json"]);
 const base=J("UNUSED_BASELINE_ROWS.json"),pres=J("UNUSED_BASELINE_PRESERVATION.json"),actual=J("UNUSED_ACTUAL_BASELINE_GIT.json");
 check("actual-base-identity",base.commit==="95bcbef832f8d75b6e41ce50956346c382ade14a"&&pres.commit===base.commit);
 check("actual-base-packet",base.packet_tree===pres.packet_tree&&base.packet_tree==="dc29b7f98b7c5ad59b95ab7bbca7b9383d52676c");
 check("actual-base-leaf-count",base.rows.length===3281&&pres.mapping.length===3281);
 const oldRows=Object.fromEntries(base.rows.map(r=>[r.path,r])),mapped=Object.fromEntries(pres.mapping.map(r=>[r.path,r.current_path]));
 const raw=Object.fromEntries(actual.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
 eq("base-pin-path-set",Object.keys(oldRows).sort(),Object.keys(old.files).concat(["gate_pins.json"]).sort());
 check("base-raw-sha-and-completeness",actual.sha===base.packet_tree&&actual.truncated===false&&Object.keys(raw).length===3281);
 check("whole-base-tree-reconstructs",H.buildGitTree(base.rows,H).sha===base.packet_tree);
 for(const r of base.rows){
  const expected=r.path==="gate_pins.json"?F(files[prefix+"gate_pins.json"]).sha256:old.files[r.path];
  check("baseline-authority:"+r.path,r.sha256===expected&&r.mode==="100644");
  check("baseline-Git:"+r.path,raw[r.path]?.sha===r.git_blob_sha1&&raw[r.path]?.mode===r.mode&&raw[r.path]?.size===r.bytes);
  const name=mapped[r.path],now=idx[name];
  check("baseline-preserved:"+r.path,now&&now.bytes===r.bytes&&now.sha256===r.sha256&&now.git_blob_sha1===r.git_blob_sha1&&now.mode===r.mode);
 }
 check("complete-current-row-count",rows.length===Object.keys(idx).length&&Object.keys(pins.files).length===rows.length-1);
 for(const r of rows){
  check("current-regular:"+r.path,r.mode==="100644"&&Number.isInteger(r.bytes)&&r.bytes>=0&&/^[a-f0-9]{64}$/.test(r.sha256)&&/^[a-f0-9]{40}$/.test(r.git_blob_sha1));
  check("current-pin:"+r.path,r.path==="gate_pins.json"||pins.files[r.path]===r.sha256);
 }
 for(const name of Object.keys(files)){
  const r=idx[name],p=F(files[name]);
  check("complete-current-text:"+name,!!r&&r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob_sha1===p.git_blob_sha1);
 }
 const excluded=["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"];
 const expectedRows=rows.filter(r=>!excluded.includes(r.path)).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 eq("complete-body-map",J("BODY_BINDINGS.json").rows,expectedRows);
 eq("complete-source-manifest",J("SOURCE_MANIFEST.json").files,expectedRows);
 const review=J("INDEPENDENT_CONTROL_REVIEW.json");
 check("pending-current-review",review.status==="PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW"&&review.approved_scope===null&&review.author_is_not_approver===true);
 eq("two-key-review-descriptor",pins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:pins.files["INDEPENDENT_CONTROL_REVIEW.json"]});
 check("current-review-required-status",req.required_approval_status==="PASS_EIGHT18_FOURTEENTH_UNUSED_PARAMETERS51_SOURCE_CONTROL_REVIEW_INACTIVE");
 check("current-review-counts",req.current_file_count===rows.length&&req.pin_count===rows.length-1&&req.immutable_approval_count===rows.length-2);
 check("current19-code-count",req.approved_code_files.length===19&&req.approved_code_files.includes(prefix+"run_gate.py"));
 eq("current19-code-approval-target",req.approved_code_sha256,Object.fromEntries(req.approved_code_files.map(n=>[n,pins.files[n]])));
 eq("requirements-scope",req.scope,scope);eq("requirements-limits",req.limits,pins.limits);
 check("root-genuine-reviewer-role",req.roles.current_controls_author==="root/audit_existing"&&req.roles.designated_current_controls_reviewer==="root"&&req.roles.current_source_author==="root");
 const claim=J("ACTUAL_NATIVE_CLAIM.json");
 check("exact-current-claim-task",claim.task.taskId==="p196-r64-fourteenth-unused-native-51-1-1"&&claim.task.agentNumber===64&&claim.task.owner==="bowen");
 check("exact-current-fence",claim.task.fence===1&&pins.native_task_fence===1&&req.fence_snapshot===1);
 check("genuine-issued-snapshot",claim.task.updatedAt===1798336233086&&claim.task.expiresAt===1798337133086&&claim.task.expiresAt-claim.task.updatedAt===900000&&claim.task.status==="active"&&claim.task.resultEventId===null);
 check("snapshot-not-live-assertion",claim.snapshot_not_live_lease_assertion===true&&claim.activation_delegated===false&&claim.native_authorization===false);
 eq("claim-scope",claim.scope,scope);
 function inverse(file,beforeName,afterName){
  const d=J(file);let s=files[beforeName];check(file+":before-hash",F(s).sha256===d.before.sha256);
  for(let i=0;i<d.groups.length;i++){const g=d.groups[i];check(file+":forward-count:"+i,s.split(g.before).length-1===g.occurrences);s=s.split(g.before).join(g.after);}
  eq(file+":whole-forward",s,files[afterName]);
  for(let i=d.groups.length-1;i>=0;i--){const g=d.groups[i];check(file+":inverse-count:"+i,s.split(g.after).length-1===g.occurrences);s=s.split(g.after).join(g.before);}
  eq(file+":whole-inverse",s,files[beforeName]);check(file+":after-hash",F(files[afterName]).sha256===d.after.sha256&&d.whole_inverse===true);
 }
 inverse("UNUSED_CONTROLLER_DELTA.json",prefix+"run_gate.py","run_gate.py");
 inverse("UNUSED_WORKFLOW_DELTA.json",prefix+"WORKFLOW.yml","WORKFLOW.yml");
 check("exact-code-delta-counts",J("UNUSED_CONTROLLER_DELTA.json").group_count===13&&J("UNUSED_WORKFLOW_DELTA.json").group_count===4);
 const noFiles=p=>Object.fromEntries(Object.entries(p).filter(([k])=>k!=="files")),config=J("UNUSED_CONFIG_DELTA.json");
 eq("full-config-before",config.before,noFiles(old));eq("full-config-after",config.after,noFiles(pins));
 let restored=JSON.parse(JSON.stringify(config.after));for(const g of config.groups){if(g.before_present)restored[g.field]=g.before;else delete restored[g.field];}eq("whole-config-inverse",restored,config.before);
 eq("configured-inverse-counts",req.inverse_groups,{controller:13,workflow:4,config_non_file:config.groups.length});
 const native=s=>s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])',s.indexOf("        def stage(")));
 eq("native-unit-exact-inverse",native(files["run_gate.py"]),native(files[prefix+"run_gate.py"]));
 check("native3921",F(native(files["run_gate.py"])).bytes===3921&&F(native(files["run_gate.py"])).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 const main=s=>s.slice(s.indexOf("def bind_restored("));eq("whole-restoration-and-native-main-unchanged",main(files["run_gate.py"]),main(files[prefix+"run_gate.py"]));
 for(const name of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","accepted_imports.json","ACCEPTED51_HANDOFF.json","CURRENT_NATIVE_ADMISSION_BINDING.json","PREFIX_ACCEPTED_COMPONENTS.json","PREFIX_PROVIDER_ADAPTER.json","PREFIX_DEPENDENCY_ADMISSION_RESOLUTION.json","PREFIX_CACHE_TRANSPORT_BINDING.json"]){
  check("unchanged-critical:"+name,pins.files[name]===old.files[name]);
 }

 const grafts=J("UNUSED_GRAFT_CONTRACT.json").grafts;
 check("four-complete-grafts",grafts.length===4);
 for(const g of grafts){
  const m=J(g.tag+"_BINDINGS.json"),r=J(g.tag+"_GRAFT.json");
  check("graft-authority:"+g.prefix,r.commit===g.commit&&r.packet_tree===g.tree&&r.files===g.count&&m.current_prefix===g.prefix+"/"&&m.rows.length===g.count);
  const current=rows.filter(r=>r.path.startsWith(g.prefix+"/")).map(r=>({...r,path:r.path.slice(g.prefix.length+1)}));
  eq("whole-graft-members:"+g.prefix,current.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0),m.rows.slice().sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0));
  check("whole-graft-tree:"+g.prefix,H.buildGitTree(m.rows,H).sha===g.tree);
  for(const r of m.rows){const s=files[g.prefix+"/"+r.path];check("graft-whole-body:"+g.prefix+"/"+r.path,typeof s==="string"&&H.canon(F(s))===H.canon(Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,r[k]]))));}
 }
 const target=pins.targets[0],end=J("ENDPOINTS.json").endpoints[0],authority=pins.source_authorities[module];
 check("only-new-target",pins.targets.length===1&&target.module===module&&target.endpoints.length===1&&end.module===module&&end.endpoint===target.endpoints[0]);
 check("new-source-path",target.source_file==="unused_source/OuterElevenTenEightEighteenFourteenthSupport.lean.txt"&&target.audit_file==="unused_source/FullTypeAudit.lean.txt");
 const sr=J(authority.file),pub=J(authority.public_file),src=files[target.source_file],aud=files[target.audit_file];
 check("genuine-current-source-review",authority.review_commit==="33408c72f4e448ed09b5b16be001fa1895bb5bfd"&&authority.candidate_commit==="68734c56359dfce5433e1661fba8cf7e5e65661b"&&F(files[authority.file]).bytes===34708&&F(files[authority.file]).sha256==="304e3601bf8921dddeccbcee9e1e061c334b0824dcb27f9945f131b39e39aa9a");
 check("actual-source-review-schema",sr.schema===1&&sr.status==="PASS_UNCOMPILED"&&sr.candidate.commit===authority.candidate_commit&&sr.module===module&&sr.endpoint===target.endpoints[0]&&sr.native_acceptance===false);
 eq("source-review-scope",sr.exact_source_scope,{new_modules:1,endpoints:1});
 eq("current-source-cone",sr.current_source_scope,{accepted_inputs:51,pending_inputs:0,new_modules:1,endpoints:1,prospective_native_stages:3});
 eq("current-exact-cone",sr.exact_closure,{accepted_inputs:51,new_modules:1,total_nodes:52,project_edges:88,standard_edges:5});
 check("actual-source-check-count",sr.static_verification.check_count===authority.check_count&&authority.check_count===422&&sr.static_verification.failed===0);
 check("exact-current-source",F(src).bytes===77780&&F(src).sha256==="22877a0c76c987ad380f5ec53f6231640312e53ff5552376200f1764d6f89a14"&&target.source_bytes===F(src).bytes&&target.source_sha256===F(src).sha256);
 check("exact-unchanged-audit",F(aud).bytes===8441&&F(aud).sha256==="fe9e41f472f8b608ff4074d6d61aad2a512fe9d32c2aef21455dfe10b7fa6fe9"&&target.audit_bytes===F(aud).bytes&&target.audit_sha256===F(aud).sha256);
 const marker="theorem "+target.endpoints[0].split(".").pop(),typ=src.split(marker)[1].split(" := by")[0],atype=aud.split("\nexample")[1].split(" :=")[0],telescope=typ.split(" :\n")[0];
 check("exact-type-markers",src.split(marker).length===2&&aud.split("\nexample").length===2);
 check("initial-LF-source-and-audit",typ.startsWith("\n")&&!typ.startsWith("\n\n")&&atype.startsWith("\n")&&!atype.startsWith("\n\n"));
 for(const [key,value] of [["complete_source_type",typ],["complete_literal_audit_type",atype],["public_telescope",telescope]]){eq("review-full-type:"+key,sr[key],value);eq("public-full-type:"+key,pub[key],value);}
 eq("endpoint-full-source-type",end.literal_type,typ);eq("endpoint-full-audit-type",end.audit_literal_type,atype);eq("endpoint-full-telescope",end.public_telescope,telescope);
 check("full-type-hashes",F(typ).sha256===end.literal_type_sha256&&F(atype).sha256===end.audit_literal_type_sha256);
 eq("audit-telescope",atype.split(" :\n")[0],telescope);
 for(const record of [sr,pub,end])check("original17-14-five:"+([sr,pub,end].indexOf(record)),record.original_binders===17&&record.original_premises===14&&record.conclusion_implications===5);
 check("no-new-public-premises",sr.new_public_premises===0&&pub.new_public_premises===0);
 const imp=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);eq("exact-source-imports",imp(src),target.source_imports);eq("exact-audit-import",imp(aud),[module]);
 check("no-proof-escape",!/\b(?:sorry|admit|sorryAx|native_decide|ofReduceBool|unsafe|run_tac|implemented_by)\b|^axiom\b/m.test(src));
 check("strict-warning-policy",!src.includes("linter.unusedVariables false")&&!src.includes("warningAsError false"));
 const oldsrc=files["unused_source/prior/FailedSource.lean.txt"],ops=J("unused_source/REPAIR_OPERATIONS.json").operations;
 eq("exact-five-operations",ops,[{theorem:"raw_first_fourteen_scalar",old:"hr",new:"_hr",offset:19985},{theorem:"raw_second_fourteen_scalar",old:"hu",new:"_hu",offset:22785},{theorem:"eighteen_after_eight",old:"hc",new:"_hc",offset:26360},{theorem:"third_u15_nine_scalar",old:"hp",new:"_hp",offset:28993},{theorem:"third_u15_nine_scalar",old:"hP",new:"_hP",offset:29008}]);
 check("no-astral-offset-ambiguity",Array.from(oldsrc).length===oldsrc.length&&Array.from(src).length===src.length);
 let sourceForward=oldsrc;for(let i=0;i<ops.length;i++){const o=ops[i];check("source-forward-token:"+i,sourceForward.slice(o.offset,o.offset+o.old.length)===o.old);sourceForward=sourceForward.slice(0,o.offset)+o.new+sourceForward.slice(o.offset+o.old.length);}eq("whole-five-name-forward",sourceForward,src);
 for(let i=ops.length-1;i>=0;i--){const o=ops[i];check("source-inverse-token:"+i,sourceForward.slice(o.offset,o.offset+o.new.length)===o.new);sourceForward=sourceForward.slice(0,o.offset)+o.old+sourceForward.slice(o.offset+o.new.length);}eq("whole-five-name-inverse",sourceForward,oldsrc);
 check("five-added-source-bytes",F(src).bytes===F(oldsrc).bytes+5);
 check("actual-previous-source",F(oldsrc).sha256===old.targets[0].source_sha256&&F(oldsrc).bytes===old.targets[0].source_bytes);
 eq("entire-public-suffix-unchanged",src.slice(src.indexOf(marker)),oldsrc.slice(oldsrc.indexOf(marker)));
 const rootAuth=J("unused_root_authentication/ROOT_SOURCE_AUTHENTICATION.json");
 check("genuine-root-source-authentication",rootAuth.status==="PASS_ROOT_GENUINE_FOURTEENTH_UNUSED_PARAMETER_SOURCE_AUTHENTICATION"&&rootAuth.source_commit===authority.candidate_commit&&rootAuth.genuine_review.commit===authority.review_commit&&rootAuth.genuine_review.sha256===authority.sha256&&rootAuth.genuine_review.bytes===authority.bytes);
 eq("root-source-object",rootAuth.source,sr.source);eq("root-audit-object",rootAuth.audit,sr.audit);
 eq("root-full-source-type",rootAuth.complete_source_type,typ);eq("root-full-audit-type",rootAuth.complete_literal_audit_type,atype);
 check("root-reproduced-genuine-source-data",rootAuth.actual_root_reproduction.independent_checks===422&&rootAuth.actual_root_reproduction.exact_author_records===44&&rootAuth.actual_root_reproduction.operative_schema_checks===19&&rootAuth.actual_root_reproduction.whole_report_byte_identical===true&&rootAuth.native_acceptance===false);
 const manifest=J("accepted_imports.json"),graph=J("EXACT_SOURCE_CLOSURE.json"),admission=J("accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json");
 check("same51-accepted",manifest.imports.length===51&&new Set(manifest.imports.map(x=>x.module)).size===51&&!manifest.imports.some(x=>x.module===module));
 eq("same51-accepted-manifest-pin",pins.files["accepted_imports.json"],old.files["accepted_imports.json"]);
 check("same-root-prefix-admission",F(files["accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json"]).bytes===87852&&F(files["accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json"]).sha256==="3a335e83200fe47c60101f9b57fd002da42e9d5cba265079b4c8160bb7021b85"&&admission.status==="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"&&admission.accepted_modules===2&&admission.accepted_endpoints===2&&admission.branch_closure_count_after===51);
 eq("source-accepted-boundary",sr.current_accepted_boundary,J("CURRENT_NATIVE_ADMISSION_BINDING.json"));
 const oldgraph=J(prefix+"EXACT_SOURCE_CLOSURE.json");eq("source-graph-unchanged",graph.graph,oldgraph.graph);
 check("52-88-5-counts",graph.accepted_inputs===51&&graph.new_modules===1&&graph.total_nodes===52&&graph.project_edges===88&&graph.standard_edges===5&&Object.keys(graph.graph).length===52);
 let pe=0,se=0;for(const [m,deps] of Object.entries(graph.graph)){for(const d of deps){if(d.startsWith("P196.")){pe++;check("project-edge:"+m+"->"+d,Object.hasOwn(graph.graph,d));}else{se++;check("standard-edge:"+m+"->"+d,d==="Std");}}}
 check("all-edge-counts",pe===88&&se===5);
 for(const r of manifest.imports){eq("accepted-source-graph:"+r.module,r.imports,graph.graph[r.module]);for(const kind of ["source","object"])check("accepted-provider:"+r.module+":"+kind,r[kind].bytes>0&&/^[a-f0-9]{64}$/.test(r[kind].sha256));}
 eq("new-target-graph",graph.target_graph,{[module]:target.source_imports});
 check("accepted-prefix-never-a-new-target",admission.targets.every(t=>!pins.targets.some(x=>x.module===t.module)));
 const failure=J("actual_equalities51_failure/original/r64-eight18-fourteenth-equalities-native/evidence/run.json"),log=files["actual_equalities51_failure/original/r64-eight18-fourteenth-equalities-native/evidence/OuterElevenTenEightEighteenFourteenthSupport.compile.log"];
 check("exact-actual-failed-head",failure.source_commit==="95bcbef832f8d75b6e41ce50956346c382ade14a"&&failure.status==="failed"&&failure.targets.length===0&&failure.stages.length===1&&failure.native_processes_started===1);
 check("actual-five-errors",failure.stages[0].returncode===1&&failure.stages[0].stage==="compile"&&failure.stages[0].log_sha256===F(log).sha256&&(log.match(/: error: unused variable /g)||[]).length===5&&(log.match(/: error:/g)||[]).length===5&&!log.includes("sorryAx"));
 check("actual-preserved-51-runtime",failure.stages[0].postcheck.accepted_import_count===51&&failure.stages[0].postcheck.status==="passed"&&failure.stages[0].postcheck.runtime.actual_entries===5151&&failure.stages[0].postcheck.runtime.status==="passed");
 eq("actual-no-new-original-object",failure.stages[0].postcheck.new_object_hashes,{});
 check("prior-standard-axioms-not-native-admission",J("unused_source/SOURCE_REPAIR_SCOPE.json").native_acceptance===null&&sr.native_acceptance===false);
 const projection=J("UNUSED_PROJECTION_CONTRACT.json"),workflow=files["WORKFLOW.yml"];
 check("nine-exact-projection-members",Object.keys(projection.paths).length===9&&projection.member_count===9);
 check("same16MiB-projection-limits",projection.max_member_bytes===16777216&&projection.max_aggregate_bytes===16777216);
 check("sealed-before-projection",projection.sealed_zip_before_projection===true&&projection.projection_failure_preserves_complete_zip===true&&workflow.indexOf("with zipfile.ZipFile")<workflow.indexOf("projection_error"));
 const sourceExport=Object.entries(projection.paths).filter(([n])=>n.includes("/lean/P196/"));check("new-original-source-projection",sourceExport.length===1&&sourceExport[0][1].bytes===77780&&sourceExport[0][1].sha256===target.source_sha256&&workflow.includes(JSON.stringify(sourceExport[0][1])));
 check("retained-generic-upload-label",projection.actual_upload_label==="f86-eight18-zero-tail-${{ github.run_id }}-${{ github.run_attempt }}"&&workflow.includes(projection.actual_upload_label)&&projection.historical_temp_prefix_retained===true);
 check("fresh-workflow-route-and-schema",workflow.includes("branches: ["+pins.proposed_branch+"]")&&workflow.includes("pins.get('schema')!='"+pins.schema+"'")&&workflow.includes(pins.proposed_workflow));
 const finalization=J("FINALIZATION_CONTRACT.json");eq("finalization-scope",finalization.scope,scope);eq("finalization-limits",finalization.limits,pins.limits);
 check("root-sole-finalization",finalization.roles.designated_current_controls_reviewer==="root"&&finalization.roles.finalizer_activator_original_collector==="root"&&finalization.allowed_root_finalization.active_workflow.includes("fence1"));
 check("no-author-native-or-ref-execution",Object.values(req.roles.execution).every(x=>x===0)&&req.native_execution===0&&req.ref_mutations===0);
 const code=files["run_gate.py"];
 const authorityLine=code.match(/^EXACT_SOURCE_AUTHORITIES = (.+)$/m);eq("strict-operative-code-authority",JSON.parse(authorityLine[1]),pins.source_authorities);
 check("strict-new-code-claim",code.includes("TASK = 'p196-r64-fourteenth-unused-native-51-1-1'")&&code.includes('and claim["fence"] == pins.get("native_task_fence") == 1'));
 check("prior-fence-and-status-remain-historical",code.includes('old_pins["native_task_fence"] == 2')&&code.includes('old_review["status"] == "PASS_EIGHT18_FOURTEENTH_EQUALITIES51_SOURCE_CONTROL_REVIEW_INACTIVE"'));
 check("current-code-review-status",code.includes('review.get("status") == "PASS_EIGHT18_FOURTEENTH_UNUSED_PARAMETERS51_SOURCE_CONTROL_REVIEW_INACTIVE"'));
 check("strict-genuine-source-and-failure-guard",code.includes('root_auth["genuine_review"]["commit"] == "33408c72f4e448ed09b5b16be001fa1895bb5bfd"')&&code.includes('failure["source_commit"] == "95bcbef832f8d75b6e41ce50956346c382ade14a"')&&code.includes("    validate_unused_successor(packet, pins)"));
 const failed=checks.filter(x=>!x.passed);
 return {schema:1,status:failed.length?"FAIL_UNUSED_PARAMETERS51_AUTHOR_DATA":"PASS_UNUSED_PARAMETERS51_AUTHOR_DATA_ONLY",check_count:checks.length,failed:failed.length,checks,scope,source_candidate:"68734c56359dfce5433e1661fba8cf7e5e65661b",genuine_source_review:"33408c72f4e448ed09b5b16be001fa1895bb5bfd",baseline_commit:"95bcbef832f8d75b6e41ce50956346c382ade14a",native_execution:0,controller_execution:0,helper_execution:0,model_execution:0,original_endpoint_calls:0,ref_mutations:0,current_independent_control_approval:false};
}
