"use strict";
function verifyZeroTailRetryControls(input,H,buildGitTree) {
 const f=input.files,rows=input.rows,g=input.git,pins=JSON.parse(f["gate_pins.json"]),checks=[];
 const ck=(id,pass,evidence)=>checks.push({id,passed:!!pass,...(pass?{}:{evidence})});
 const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
 const eq=(a,b)=>canon(a)===canon(b),J=p=>JSON.parse(f[p]),memo=new Map();
 const fp=s=>{if(!memo.has(s))memo.set(s,H.fingerprint(s));return memo.get(s);};
 const bare=r=>({bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode});
 const rowMap=Object.fromEntries(rows.map(r=>[r.path,r])),actual=Object.fromEntries(g.currentPacket.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 ck("candidate.exact",g.candidate.sha==="531206148a075e436bf081faf5ef797c441fb0fd"&&g.candidate.tree.sha==="53b483c3229fc62ba9b57c9b92c2ed7193c6e955"&&eq(g.candidate.parents.map(x=>x.sha),["bbbc28c3b74904256ed7c7c3b669a26274318e42"]));
 ck("candidate.early_parent",g.early.sha==="bbbc28c3b74904256ed7c7c3b669a26274318e42"&&eq(g.early.parents.map(x=>x.sha),["d61326eeeebfc5ec8096f73d2da4f1c04c0e0a19"]));
 ck("candidate.packet",g.currentPacket.sha==="84487b2680d7ea8649a1023faa2e18b49341e4eb"&&!g.currentPacket.truncated&&g.currentPacket.tree.length===2471&&Object.keys(actual).length===2066);
 ck("candidate.files_total",rows.length===2066&&new Set(rows.map(r=>r.path)).size===2066&&rows.reduce((s,r)=>s+r.bytes,0)===138742762);
 for(const r of rows){
  const a=actual[r.path];
  ck("actual.identity:"+r.path,a&&a.sha===r.git_blob_sha1&&a.size===r.bytes&&a.mode===r.mode&&r.mode==="100644"&&/^[a-f0-9]{64}$/.test(r.sha256));
  ck("pin.identity:"+r.path,r.path==="gate_pins.json"?!Object.hasOwn(pins.files,r.path):pins.files[r.path]===r.sha256);
 }
 ck("actual.no_extra_blobs",eq(Object.keys(actual).sort(),rows.map(r=>r.path).sort()));
 ck("actual.computed_tree",buildGitTree(rows,H).sha===g.currentPacket.sha);
 for(const [p,s]of Object.entries(f))ck("whole.current:"+p,rowMap[p]&&eq(fp(s),bare(rowMap[p])));
 const body=J("BODY_BINDINGS.json"),manifest=J("SOURCE_MANIFEST.json");
 ck("maps.body_exclusions",body.total_packet_files===2066&&eq(body.excluded_paths,["BODY_BINDINGS.json","SOURCE_MANIFEST.json","gate_pins.json"])&&body.files.length===2063);
 ck("maps.source_exclusions",manifest.total_packet_files===2066&&eq(manifest.excluded_paths,["SOURCE_MANIFEST.json","gate_pins.json"])&&manifest.files.length===2064);
 for(const [label,map]of [["body",body],["source",manifest]]){
  ck("maps."+label+".coverage",eq(map.files.map(r=>r.path).sort(),rows.filter(r=>!map.excluded_paths.includes(r.path)).map(r=>r.path).sort()));
  for(const r of map.files)ck("maps."+label+":"+r.path,rowMap[r.path]&&eq(bare(r),bare(rowMap[r.path])));
 }
 ck("pins.complete",Object.keys(pins.files).length===2065&&Object.keys(pins.files).filter(p=>p!=="INDEPENDENT_CONTROL_REVIEW.json").length===2064);
 const oldPins=J("prior_failed/gate_pins.json"),oldReview=J("prior_failed/INDEPENDENT_CONTROL_REVIEW.json"),pres=J("RETRY_BASELINE_PRESERVATION.json");
 const baseline=g.baselinePacket.tree.filter(x=>x.type==="blob"),bm=Object.fromEntries(baseline.map(x=>[x.path,x]));
 ck("baseline.genuine_active",g.baseline.sha==="67b4f612540276e33628c9f616bb6466c65a0046"&&eq(g.baseline.parents.map(x=>x.sha),["0a9746ba9a426b5c7cb7dbf9afa621d945e215de"]));
 ck("baseline.genuine_review",g.baselineReview.sha==="0a9746ba9a426b5c7cb7dbf9afa621d945e215de"&&oldReview.schema===1&&oldReview.status==="PASS_EIGHT18_ZEROTAIL46_SOURCE_CONTROL_REVIEW_INACTIVE"&&oldReview.candidate.commit==="cb1751426cc193f7603024ddb904b21aed231be5");
 ck("baseline.genuine_immutable_map",eq(oldReview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(oldPins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 ck("baseline.review_descriptor",eq(oldPins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:fp(f["prior_failed/INDEPENDENT_CONTROL_REVIEW.json"]).sha256}));
 ck("baseline.actual1933",g.baselinePacket.sha==="53dd8ea6fcce34416f0b6c8ec7504b4a0e9de7e2"&&!g.baselinePacket.truncated&&baseline.length===1933&&Object.keys(oldPins.files).length===1932);
 const aliases=Object.fromEntries(pres.exact_original_aliases.map(r=>[r.original_path,r])),modified=[];
 ck("baseline.alias23",pres.exact_original_aliases.length===23&&Object.keys(aliases).length===23&&eq(pres.allowed_modified_paths.slice().sort(),Object.keys(aliases).sort()));
 for(const old of baseline){
  const hash=old.path==="gate_pins.json"?fp(f["prior_failed/gate_pins.json"]).sha256:oldPins.files[old.path],now=rowMap[old.path],alias=aliases[old.path];
  if(now&&now.git_blob_sha1!==old.sha)modified.push(old.path);
  if(alias){
   const retained=rowMap[alias.path];
   ck("baseline.retained_alias:"+old.path,alias.path==="prior_failed/"+old.path&&retained&&retained.bytes===old.size&&retained.git_blob_sha1===old.sha&&retained.sha256===hash&&retained.mode===old.mode&&eq(bare(alias),bare(retained)));
  } else ck("baseline.unchanged:"+old.path,now&&now.bytes===old.size&&now.git_blob_sha1===old.sha&&now.sha256===hash&&now.mode===old.mode);
 }
 ck("baseline.exact_modified23",eq(modified.sort(),Object.keys(aliases).sort()));
 ck("baseline.no_deletion",baseline.every(r=>rowMap[r.path]));
 const additions=rows.filter(r=>!bm[r.path]);
 ck("baseline.exact133_additions",additions.length===133&&additions.filter(r=>r.path.startsWith("repaired_source/")).length===105&&additions.filter(r=>r.path.startsWith("prior_failed/")).length===23);
 ck("baseline.new_root_metadata5",eq(additions.filter(r=>!r.path.includes("/")).map(r=>r.path).sort(),["ORIGINAL_NATIVE_FAILURE_BINDING.json","REPAIR_SOURCE_BINDINGS.json","RETRY_BASELINE_PRESERVATION.json","RETRY_PREPARATION_STATUS.json","ROOT_DATA_HASH_HELPERS.js"].sort()));

 const sourceRows=rows.filter(r=>r.path.startsWith("repaired_source/")).map(r=>({...r,path:r.path.slice(16)}));
 ck("source.genuine105_tree",sourceRows.length===105&&buildGitTree(sourceRows,H).sha==="d259d40b82150425de0185e93a142c3d2fd5b987");
 const sr=J("repaired_source/INDEPENDENT_SOURCE_REVIEW.json"),pub=J("repaired_source/PUBLIC_TYPES.json"),target=pins.targets[0],end=J("ENDPOINTS.json").endpoints[0];
 ck("source.current_genuine_approval",sr.schema===1&&sr.status==="PASS_UNCOMPILED"&&sr.candidate.commit==="635a98cc7b08e84f38dfd44d6eb1113252e01fa0"&&fp(f["repaired_source/INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="e66d750016623b3d9c1da30ef8b79630d33dbc364f68d8032b951bb29021265d");
 ck("source.actual_current_scope",eq(sr.scope,{accepted_inputs:46,pending_inputs:0,new_modules:1,endpoints:1,source_nodes:47,project_edges:83,standard_edges:5,current_native_acceptance:false})&&eq(sr.exact_source_scope,{new_modules:1,endpoints:1}));
 const src=f[target.source_file],audit=f[target.audit_file],failed=f["repaired_source/failure/ORIGINAL_SOURCE.lean.txt"];
 ck("source.selected_pair_exact",src===f["repaired_source/draft/OuterElevenTenEightEighteenQFiveNineZeroTail.lean.txt"]&&audit===f["repaired_source/draft/FullTypeAudit.lean.txt"]&&fp(src).sha256===target.source_sha256&&fp(audit).sha256===target.audit_sha256&&fp(src).bytes===28061&&fp(audit).bytes===3769);
 const before="      exact not_compatible_fourteen_seventeen hbad",after="      exact False.elim (not_compatible_fourteen_seventeen hbad)";
 ck("source.exact_one_term",failed.split(before).length===2&&src.split(after).length===2&&src===failed.replace(before,after)&&audit===f["repaired_source/failure/ORIGINAL_FULL_TYPE_AUDIT.lean.txt"]);
 const marker="theorem "+sr.endpoint.split(".").pop(),literal=src.split(marker)[1].split(" := by")[0],al=audit.split("\nexample")[1].split(" :=")[0],tel=literal.split(" :\n")[0];
 ck("source.full_types_initialLF",literal.startsWith("\n")&&!literal.startsWith("\n\n")&&al.startsWith("\n")&&!al.startsWith("\n\n")&&literal===sr.complete_source_type&&literal===pub.complete_source_type&&literal===end.literal_type&&al===sr.complete_literal_audit_type&&al===pub.complete_literal_audit_type&&al===end.audit_literal_type&&tel===sr.public_telescope);
 ck("source.full17_14_five",sr.original_binders===17&&sr.original_premises===14&&sr.conclusion_implications===5&&sr.new_universal_premises===0&&eq([...tel.matchAll(/\(([A-Za-z0-9_]+)\s*:/g)].map(x=>x[1]),["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
 ck("source.support_and_tail",eq(sr.unchanged_mathematical_scope.conditional_tail,pub.conditional_tail)&&eq(pub.conditional_tail,end.conditional_tail)&&eq(sr.unchanged_mathematical_scope.retained_support,{original_rows:33,refined_rows:31,tuple_exclusions:[],current_both_supports_accepted:true})&&eq(pub.tuple_exclusions,[]));
 ck("source.failure_unaccepted",sr.actual_failed_original.custody_commit==="9aab44d163ba2efde1180a2a71176bd336cd8506"&&sr.actual_failed_original.compile_returncode===1&&sr.actual_failed_original.accepted_new_modules===0&&!sr.actual_failed_original.new_object&&!sr.actual_failed_original.replay&&!sr.actual_failed_original.audit&&sr.actual_failed_original.original_log_acquisitions===1&&sr.actual_failed_original.original_artifact_acquisitions===0);
 const code=f["run_gate.py"],oldCode=f["prior_failed/run_gate.py"],workflow=f["WORKFLOW.yml"],delta=J("CONTROLLER_DELTA.json"),wd=J("WORKFLOW_DELTA.json");
 function inverse(text,d,label){for(const [i,r]of [...d.groups.entries()].reverse()){ck("inverse.count:"+label+":"+i,text.split(r.after).length-1===r.count);text=text.split(r.after).join(r.before);}return text;}
 ck("controller.only7groups",delta.groups.length===7&&inverse(code,delta,"controller")===oldCode&&eq(fp(code),delta.after)&&eq(fp(oldCode),delta.before));
 ck("workflow.only2groups",wd.groups.length===2&&inverse(workflow,wd,"workflow")===f["prior_failed/WORKFLOW.yml"]&&eq(fp(workflow),wd.after)&&eq(fp(f["prior_failed/WORKFLOW.yml"]),wd.before));
 const cd=J("CONFIG_DELTA.json"),config={...pins};delete config.files;
 const oldConfig={...oldPins};delete oldConfig.files;
 ck("config.exact9fields",cd.configuration_changes.length===9&&eq(Object.keys(config).filter(k=>!eq(config[k],oldConfig[k])).sort(),cd.configuration_changes.map(r=>r.field).sort()));
 for(const row of cd.configuration_changes){ck("config.field:"+row.field,eq(config[row.field],row.after)&&eq(oldConfig[row.field],row.before));config[row.field]=row.before;}
 ck("config.complete_inverse",eq(config,oldConfig));
 const native=J("NATIVE_BODY_BINDING.json"),span=code.slice(code.indexOf(native.begin_marker),code.indexOf(native.end_marker));
 ck("native.unchanged3921",eq(fp(span),native.body)&&native.body.bytes===3921&&native.body.sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 ck("native.restoration_through_end_unchanged",code.slice(code.indexOf("def bind_restored("))===oldCode.slice(oldCode.indexOf("def bind_restored(")));
 ck("preservation.restore_failclosed",code.includes('if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"'));
 ck("preservation.mode_failclosed",code.includes('if result["mode_failures"]:\n            result["status"] = "failed"'));
 ck("preservation.runtime_failclosed",code.includes('if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"'));
 const scope={accepted_inputs:46,new_modules:1,new_endpoints:1,native_stages:3},limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
 ck("scope.exact46_1_1_3",eq(pins.new_scope,scope)&&pins.targets.length===1&&target.endpoints.length===1&&eq(oldReview.approved_scope,scope));
 ck("limits.per_process_unchanged",eq(pins.limits,limits)&&eq(oldReview.approved_limits,limits)&&workflow.includes("    timeout-minutes: 90\n"));
 ck("runtime.exact_pin_unchanged",eq(pins.runtime,oldPins.runtime)&&pins.files["runtime_manifest.json"]===oldPins.files["runtime_manifest.json"]);
 const runtime=J("runtime_manifest.json");
 ck("runtime5145_historical_fields",runtime.files.length===5145&&runtime.files.filter(r=>r.type==="file").length===4672&&runtime.files.filter(r=>r.type==="symlink").length===12&&runtime.files.filter(r=>r.type==="symlink").every(r=>!Object.hasOwn(r,"mode")));
 ck("runtime5151_check_retained",f["runtime_helpers.py"].includes("and len(paths) == 5151")&&f["runtime_helpers.py"].includes('allowed = set(expected) | set(parents)'));
 const codeNames=[...code.match(/^CODE = (.*)$/m)[1].matchAll(/"([^"]+)"/g)].map(x=>x[1]);
 ck("code_set13_unchanged",codeNames.length===13&&code.match(/^CODE = (.*)$/m)[1]===oldCode.match(/^CODE = (.*)$/m)[1]);
 for(const p of codeNames)ck("code.current_approved_boundary:"+p,p==="run_gate.py"?pins.files[p]===fp(code).sha256:pins.files[p]===oldReview.approved_code_sha256[p]&&pins.files[p]===oldPins.files[p]);

 const imports=J("accepted_imports.json"),closure=J("EXACT_SOURCE_CLOSURE.json"),graph=Object.fromEntries(imports.imports.map(r=>[r.module,r.imports])),targetGraph={[target.module]:target.source_imports},full={...graph,...targetGraph};
 ck("accepted.original46_unchanged",imports.imports.length===46&&pins.files["accepted_imports.json"]===oldPins.files["accepted_imports.json"]&&imports.pending_roots.length===0&&imports.pending_producers.length===0&&imports.context_conflicts.length===0);
 ck("closure.exact47_83_5",eq(graph,closure.accepted_graph)&&eq(targetGraph,closure.target_graph)&&eq(full,closure.graph)&&Object.keys(full).length===47&&Object.values(full).flat().filter(n=>n.startsWith("P196.")||n.startsWith("P196Research13.")).length===83&&Object.values(full).flat().filter(n=>n==="Std").length===5);
 const active=new Set(),seen=new Set();let acyclic=true;
 function visit(n){if(n==="Std")return;if(!Object.hasOwn(full,n)||active.has(n)){acyclic=false;return;}if(seen.has(n))return;active.add(n);for(const d of full[n])visit(d);active.delete(n);seen.add(n);}
 visit(target.module);ck("closure.complete_reach_no_extra",acyclic&&seen.size===47);
 ck("accepted.qfive_root_admission",sr.dependency_admission.commit==="29f704970ef7f267155239172c9de8d8e8c19e07"&&sr.dependency_admission.current_accepted_inputs===46&&sr.dependency_admission.pending_inputs===0);
 const claim=J("ACTUAL_NATIVE_CLAIM.json");
 ck("claim.exact_root_supplied_snapshot",eq(claim.task,input.expectedClaim)&&claim.task.taskId==="p196-r64-eight18-zero-tail-repaired-native-46-1-1"&&claim.task.agentNumber===64&&claim.task.owner==="bowen"&&claim.task.fence===1&&claim.task.status==="active"&&claim.task.resultEventId===null&&claim.task.expiresAt-claim.task.updatedAt===900000&&pins.native_task_fence===1);
 ck("claim.historical_not_live",claim.snapshot_is_live_preflight===false&&claim.root_renews_and_checks_live_before_activation===true&&claim.source_task_fence_is_not_native_authority===true);
 const control=J("INDEPENDENT_CONTROL_REVIEW.json");
 ck("inactive.honest_pending",pins.enabled===false&&pins.activation_blockers.length===2&&control.status==="PENDING_INDEPENDENT_CURRENT_REPAIRED_ZEROTAIL_CONTROL_REVIEW"&&control.native_proof_execution_approved===false);
 ck("inactive.review_descriptor_exact",eq(pins.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:fp(f["INDEPENDENT_CONTROL_REVIEW.json"]).sha256}));
 ck("route.current_schema_matches",pins.proposed_branch==="research/f86-eight18-zero-tail-repaired-native-20261225"&&pins.proposed_workflow===".github/workflows/research-f86-eight18-zero-tail-repaired-native-20261225.yml"&&code.includes("SCHEMA = 'p196-r64-eight18-zero-tail-native-v1'")&&workflow.includes("pins.get('schema')!='p196-r64-eight18-zero-tail-native-v1'"));
 ck("workflow.permissions_unchanged",workflow.includes("permissions:\n  contents: read\n  actions: read\n")&&workflow.includes("persist-credentials: false"));
 ck("workflow.preflight_before_provider",workflow.indexOf(" --check\n")<workflow.indexOf("actions/artifacts/17786433755/zip")&&workflow.includes("live.read_bytes()!=(packet/'WORKFLOW.yml').read_bytes()"));
 ck("workflow.first_attempt_no_rerun",workflow.includes("github.run_attempt == 1")&&code.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
 ck("workflow.failure_evidence_retained",workflow.includes("- name: Preserve every actual input and diagnostic\n        if: always()")&&workflow.includes("- uses: actions/upload-artifact@v4\n        if: always()"));
 ck("workflow.exact_projected_source",workflow.includes('"bytes":28061,"sha256":"8e16e5407a3d7e2f109592178c772c3625a7d00210a15327863a213434562aba"')&&workflow.includes('"bytes":3769,"sha256":"874eabf232df94b8b80704ac1244f3b104c4f4dd0bae2f4001a3ecd2c7301611"'));
 const finalization=J("FINALIZATION_CONTRACT.json");
 ck("finalization.independent_roles",finalization.author_roles.current_control_author==="root"&&finalization.author_roles.current_control_reviewer==="root/audit_existing pending"&&eq(finalization.operative_review_descriptor_exact_keys,["file","sha256"]));
 for(const level of ["root","research","checkpoints"]){
  const a=g.ancestors.current[level],b=g.ancestors.parent[level],allowed=level==="root"?"research":level==="research"?"checkpoints":"f86-eight18-zero-tail-repaired-native-20261225";
  const am=Object.fromEntries(a.tree.map(r=>[r.path,{mode:r.mode,type:r.type,sha:r.sha}])),bm=Object.fromEntries(b.tree.map(r=>[r.path,{mode:r.mode,type:r.type,sha:r.sha}]));
  ck("attachment."+level+".complete",!a.truncated&&!b.truncated);
  for(const [p,v]of Object.entries(bm))if(p!==allowed)ck("attachment."+level+":"+p,eq(v,am[p]));
  ck("attachment."+level+".only_allowed_difference",eq(Object.keys(am).filter(p=>!eq(am[p],bm[p])).sort(),[allowed]));
 }
 ck("attachment.current_packet_leaf",g.ancestors.current.checkpoints.tree.find(r=>r.path==="f86-eight18-zero-tail-repaired-native-20261225").sha===g.currentPacket.sha);
 ck("checks.unique_ids",new Set(checks.map(c=>c.id)).size===checks.length);
 return {schema:1,status:checks.every(c=>c.passed)?"PASS_INDEPENDENT_CURRENT_CONTROL_DATA":"FAILED_INDEPENDENT_CURRENT_CONTROL_DATA",check_count:checks.length,passed:checks.filter(c=>c.passed).length,failed:checks.filter(c=>!c.passed),checks,execution:{DATA_JavaScript:true,Python_AST:0,controller:0,project_helper:0,Lean:0,replay:0,model:0,original_provider:0,ref_mutation:0}};
}
