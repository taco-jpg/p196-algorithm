function verify239Current(B,BS,I,F,refs,L,E,D,baseIndex,H){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),P=H.fingerprint,J=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
 const check=(id,ok,evidence)=>{rows.push({id,pass:!!ok,evidence});},pinEq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
 const input=JSON.parse(F["INPUT_BINDINGS.json"]),template=JSON.parse(F["ACTIVATION.TEMPLATE.json"]),manifest=JSON.parse(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),identity=JSON.parse(F["ACCEPTED_OBJECT_IDENTITIES_55.json"]),query=JSON.parse(F["QUERY_INVENTORY.json"]),authority=JSON.parse(F["CURRENT_SOURCE_AUTHORITY.json"]),scope=JSON.parse(F["PREPARATION_SCOPE.json"]),graph=JSON.parse(F["SOURCE_IMPORT_CLOSURE.json"]),accounting=JSON.parse(F["CURRENT_PREPARATION_ACCOUNTING.json"]);
 for(const[k,expected]of [["source","60e8ea16d8b4961fa01e8100abe5ec48b96a9aba"],["audit","bfe1518e4f2fc83e95c819f3fc6abf026abd25e5"],["source_peer_main","25e8504e06f29b8bfb05b7cf9496c7281e80bcae"]])check("exact_"+k,P(I[k]).git_blob_sha1===expected,P(I[k]));
 check("actual_runner_baseline",I["baseline238r2/HOSTED_RUNNER.py"]===B["HOSTED_RUNNER.py"],P(B["HOSTED_RUNNER.py"]));
 check("actual_workflow_baseline",I["baseline238r2/HOSTED_WORKFLOW.yml.txt"]===B["HOSTED_WORKFLOW.yml.txt"],P(B["HOSTED_WORKFLOW.yml.txt"]));
 check("actual_genuine_peer_alias",I["baseline238r2/CURRENT_CONTROL_REVIEW.json"]===I["baseline238r2/INDEPENDENT_CONTROL_REVIEW.json"],P(I["baseline238r2/CURRENT_CONTROL_REVIEW.json"]));
 const activation=JSON.parse(I["baseline238r2/ACTIVATION.json"]);
 check("actual_consumed_runner_binding",activation.approved_runner_sha256===P(B["HOSTED_RUNNER.py"]).sha256,activation.approved_runner_sha256);
 check("actual_consumed_workflow_binding",activation.approved_workflow_sha256===P(B["HOSTED_WORKFLOW.yml.txt"]).sha256,activation.approved_workflow_sha256);
 check("actual_consumed_manifest_binding",eq(activation.closed_manifest_pin,[P(BS.manifest).bytes,P(BS.manifest).sha256]),activation.closed_manifest_pin);
 const exec=JSON.parse(F["EXACT_CONTROLLER_DELTA.json"]);
 for(const[k,path]of [["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"]]){
  const groups=exec[k+"_groups"];let forward=B[path];
  for(const[g,n]of groups.map((g,n)=>[g,n])){const count=forward.split(g.before).length-1;check(k+"_forward_group_"+n,count===g.count,{label:g.label,count});forward=forward.split(g.before).join(g.after);}
  check(k+"_whole_forward",forward===F[path],P(forward));
  let inverse=F[path];for(const[g,n]of groups.map((g,n)=>[g,n]).reverse()){const count=inverse.split(g.after).length-1;check(k+"_inverse_group_"+n,count===g.count,{label:g.label,count});inverse=inverse.split(g.after).join(g.before);}
  check(k+"_whole_inverse",inverse===B[path],P(inverse));
 }
 const apply=(raw,g,backward)=>{
  let x=JSON.parse(raw),ops=backward?[...g.operations].reverse():g.operations;
  for(const o of ops){let typ=o.op,val=o.after;if(backward){typ=o.op==="add"?"remove":o.op==="remove"?"add":"replace";val=o.before;}
   if(o.path.length===0){x=clone(val);continue;}
   let p=x;for(const k of o.path.slice(0,-1))p=p[k];const k=o.path.at(-1);
   if(typ==="remove"){if(Array.isArray(p))p.splice(k,1);else delete p[k];}else if(typ==="add"&&Array.isArray(p))p.splice(k,0,clone(val));else p[k]=clone(val);
  }
  for(const o of [...g.object_key_orders].sort((a,b)=>b.path.length-a.path.length)){let p=x;for(const k of o.path)p=p[k];const keys=backward?o.before:o.after;if(!eq([...Object.keys(p)].sort(),[...keys].sort()))throw Error("Metadata key-set inverse "+g.path);const y={};for(const k of keys)y[k]=p[k];if(o.path.length===0)x=y;else{let q=x;for(const k of o.path.slice(0,-1))q=q[k];q[o.path.at(-1)]=y;}}
  return J(x);
 };
 for(const g of D.groups){const before=refs[g.baseline_path],after=F[g.path];check("metadata_before_pin_"+g.path,pinEq(P(before),g.before),g.before);check("metadata_after_pin_"+g.path,pinEq(P(after),g.after),g.after);check("metadata_forward_"+g.path,apply(before,g,false)===after,{operations:g.operations.length,orders:g.object_key_orders.length});check("metadata_inverse_"+g.path,apply(after,g,true)===before,g.baseline_path);}
 const declaredT=JSON.parse(F["HOSTED_RUNNER.py"].split("\n").find(l=>l.startsWith("TARGETS = ")).slice(10));
 check("one_target_and_all_target_copies",declaredT.length===1&&eq(declaredT,input.ordered_targets)&&eq(declaredT,E.targets),declaredT[0].module);
 const t=declaredT[0],commandLines=s=>s.split("\n").filter(l=>/^#(?:check|print axioms) /.test(l));
 check("source_commands_full_exact",eq(commandLines(I.source),t.source_commands)&&eq(t.source_commands,query.source_commands),t.source_commands);
 check("audit_commands_full_exact",eq(commandLines(I.audit),t.audit_commands)&&eq(t.audit_commands,query.audit_commands),t.audit_commands);
 check("source_outputs2",t.source_queries.length===2&&input.source_scope.source_outputs===2&&scope.source_outputs===2,t.source_queries);
 check("audit_outputs2",t.audit_queries.length===2&&input.source_scope.audit_outputs===2&&scope.audit_outputs===2,t.audit_queries);
 check("one_full17_literal",t.literal_declarations===1&&query.literal_declarations===1&&eq(query.public_arities,[17])&&eq(query.full_literal_arities,[17])&&eq(authority.public_arities,[17]),query.full_literal_gate);
 check("unchanged_source_bytes",F["source/"+t.module+".lean.txt"]===I.source&&pinEq(authority.source,P(I.source)),P(I.source));
 check("unchanged_audit_bytes",F["source/"+t.module+"Audit.lean.txt"]===I.audit&&pinEq(authority.full_literal_audit,P(I.audit)),P(I.audit));
 check("genuine148_21_current",authority.current.comparisons===148&&authority.current.assessments===21&&pinEq(authority.current.main,P(I.source_peer_main)),authority.current);

 const oldM=JSON.parse(BS.manifest),oldId=JSON.parse(BS.identity);
 check("all36_original_carrier_rows_exact",eq(manifest.objects.slice(0,36),oldM.objects),{count:36});
 check("all52_original_identity_rows_exact",eq(identity.objects.slice(0,52),oldId.objects),{count:52});
 for(const[n,deps]of Object.entries(oldM.accepted_imports))check("prior_import_edge_"+n,eq(manifest.accepted_imports[n],deps),deps);
 check("provider55_unique",identity.objects.length===55&&new Set(identity.objects.map(x=>x.module)).size===55,55);
 check("provider39_unique",manifest.objects.length===39&&new Set(manifest.objects.map(x=>x.module)).size===39,39);
 check("94_original_parts",manifest.objects.reduce((n,r)=>n+r.parts.length,0)===94,94);
 check("90069624_original_bytes",manifest.objects.reduce((n,r)=>n+r.expected_object.bytes,0)===90069624,90069624);
 check("current_identity_whole_join",manifest.physical_custody_sha256===P(F["ACCEPTED_OBJECT_IDENTITIES_55.json"]).sha256&&template.physical_custody_sha256===manifest.physical_custody_sha256,manifest.physical_custody_sha256);
 check("manifest_template_join",eq(template.closed_manifest_pin,[P(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,P(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]),template.closed_manifest_pin);
 const order=manifest.objects.map(r=>r.module),declaredProviders=JSON.parse(F["HOSTED_RUNNER.py"].split("\n").find(l=>l.startsWith("SELECTED_PROVIDERS = ")).slice(21));
 check("runner_provider_order",eq(order,declaredProviders)&&eq(order,graph.topological_order)&&eq(order,input.provider_selection.selected39),order);
 const visited=new Set(),active=new Set(),G={...manifest.accepted_imports,[t.module]:t.source_imports};let cyclic=false,missing=false;const visit=n=>{if(n==="Std"||visited.has(n))return;if(active.has(n)){cyclic=true;return;}if(!G[n]){missing=true;return;}active.add(n);for(const d of G[n])visit(d);active.delete(n);visited.add(n);};visit(t.module);
 check("minimal_import_closure",!cyclic&&!missing&&visited.size===40&&order.every(n=>visited.has(n)),{nodes:visited.size,cyclic,missing});
 let available=new Set(["Std"]),topological=true;for(const n of order){if(manifest.accepted_imports[n].some(d=>!available.has(d)))topological=false;available.add(n);}
 check("topological_provider_order",topological,true);
 check("target_not_provider",!order.includes(t.module)&&!order.includes("OneEightLow111SmallThreeTripleNine"),order.slice(-3));
 check("accepted_graph_target_separation",Object.keys(graph.accepted_imports).length===39&&!Object.hasOwn(graph.accepted_imports,t.module)&&eq(graph.full_import_graph,G),{accepted:39,full:40});
 for(const [n,k]of [["OneEightLow111SmallFourFiniteExit","231"],["OneEightLow111SmallSevenLowerFour","232"],["OneEightLow111TwelveMiddleSuccessor","238"]]){
  const a=JSON.parse(I["accepted"+k+"/ROOT_COMPONENT_ADMISSION.json"]),tr=JSON.parse(I["accepted"+k+"/OBJECT_TRANSPORT.json"]),row=manifest.objects.find(r=>r.module===n),id=identity.objects.find(r=>r.module===n),o=a.actual_generated_object;
  check("accepted_status_"+k,a.module===n&&a.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT",a.component_status);
  check("actual_original_object_"+k,pinEq(o,row.expected_object)&&pinEq(o,id)&&eq(o,tr.original_object),o);
  check("source_and_audit_original_"+k,P(I["accepted"+k+"/source.lean"]).git_blob_sha1===a.exact_source&&P(I["accepted"+k+"/audit.lean"]).git_blob_sha1===a.exact_audit,{source:a.exact_source,audit:a.exact_audit});
  check("whole_opaque_receipt_binding_"+k,pinEq(row.admission.actual_receipt,P(I["accepted"+k+"/LEAN_VERIFICATION.redacted.json"]))&&row.admission.actual_receipt.raw_preserved===true,P(I["accepted"+k+"/LEAN_VERIFICATION.redacted.json"]));
  check("no_new_physical_claim_"+k,id.exists===null&&id.resolved_path===null&&id.unchanged_during_read===null&&id.binding_match===true,id.identity_scope);
  check("actual_transport_parts_"+k,tr.verified_roundtrip===true&&row.encoding==="base64"&&eq(row.parts.map(({commit,...p})=>p),tr.parts),{parts:tr.parts.length});
  for(const[p,i]of row.parts.map((p,i)=>[p,i]))check("encoded_part_metadata_"+k+"_"+i,p.order===i+1&&p.commit===row.admission.commit&&p.path.startsWith(row.admission.path.slice(0,-"ROOT_COMPONENT_ADMISSION.json".length)+"objects_encoded/")&&p.bytes>0&&/^[a-f0-9]{64}$/.test(p.sha256)&&/^[a-f0-9]{40}$/.test(p.git_blob_sha1),p);
 }
 const countChecks=[
 ['require(len(recorded) == 55 and len({row["module"] for row in recorded}) == 55,',"historical"],
 ['require(len(SELECTED_PROVIDERS) == 39 and len(set(SELECTED_PROVIDERS)) == 39 and',"selected"],
 ['require(len(carriers) == 39 and len({row["module"] for row in carriers}) == 39 and',"carriers"],
 ['require(len(self.provider_paths) == 39, "Selected accepted providers did not all restore")',"restored"],
 ['len(self.report["restored_accepted_objects"]) == 39)',"finalized"],
 ['"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 39,',"authority"]
 ];
 for(const[s,k]of countChecks)check("live_count_join_"+k,F["HOSTED_RUNNER.py"].includes(s)&&input.count_joins[k]===(k==="historical"?55:39)&&scope.counts[k]===input.count_joins[k],s);
 check("authority_provider_count",template.provider_restoration.accepted_modules===39&&template.provider_restoration.provider_compile_count===0&&template.provider_restoration.provider_replay_count===0,template.provider_restoration);
 const fn=(raw,name)=>{const at=raw.indexOf("\ndef "+name+"(");if(at<0)return null;const stop=raw.slice(at+1).search(/\n(?:def |class )/);return stop<0?raw.slice(at):raw.slice(at,at+1+stop);};
 for(const name of ["parse_queries","emit_public_evidence","emit_leaf_failure","main"]){const b=fn(B["HOSTED_RUNNER.py"],name),n=fn(F["HOSTED_RUNNER.py"],name);if(b&&n&&name!=="main")check("unchanged_engine_function_"+name,b===n,P(b));}
 check("exact_limits",eq(input.resources,JSON.parse(B["INPUT_BINDINGS.json"]).resources)&&eq(template.limits,JSON.parse(B["ACTIVATION.TEMPLATE.json"]).limits)&&eq(scope.resources,input.resources),input.resources);
 check("unchanged_runtime_inventory",eq(input.runtime,JSON.parse(B["INPUT_BINDINGS.json"]).runtime),input.runtime);
 check("root797_exact_guard",F["HOSTED_RUNNER.py"].includes('task["owner"] == "bowen" and task["agentNumber"] == 797'),797);
 check("budgets_750_30_14_13",input.runner_budget_seconds===750&&input.final_reserve_seconds===30&&input.job_minutes===14&&input.step_minutes===13&&F["HOSTED_WORKFLOW.yml.txt"].includes("timeout-minutes: 14")&&F["HOSTED_WORKFLOW.yml.txt"].includes("timeout-minutes: 13"),[750,30,14,13]);
 check("bootstrap_review_root_alias",F["HOSTED_WORKFLOW.yml.txt"].includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")')&&!F["HOSTED_WORKFLOW.yml.txt"].includes("independent_review/"),"CURRENT_CONTROL_REVIEW.json");

 const availablePins=new Map(baseIndex.members.map(r=>[r.path,r]));for(const[path,raw]of Object.entries(refs))availablePins.set(path,P(raw));for(const[path,raw]of Object.entries(F))availablePins.set(path,P(raw));
 for(const[key,pin]of Object.entries(input.pins)){const path=input.pin_paths[key],observed=availablePins.get(path);check("current_input_pin_"+key,pinEq(pin,observed),{path,expected:pin,observed:observed?{bytes:observed.bytes,sha256:observed.sha256,git_blob_sha1:observed.git_blob_sha1}:null});}
 check("all_input_pin_paths_named",eq(Object.keys(input.pins).sort(),Object.keys(input.pin_paths).sort()),Object.keys(input.pins).length);
 check("historical11_paths_only",JSON.parse(F["HISTORICAL_PIN_PATH_RESOLUTION.json"]).changes.length===11&&JSON.parse(F["HISTORICAL_PIN_PATH_RESOLUTION.json"]).changed_pin_values===0,11);
 check("current_disabled_template",template.enabled===false&&template.activation_id===null&&template.approved_preparation_commit===null&&template.approved_task_id===null&&template.task===null&&template.current_control_review_pin===null,template.status);
 check("current_null_native_authority",input.authority.task===null&&input.authority.grant===null&&input.authority.activation_id===null&&input.authority.current_control_review===null&&input.authority.operative_ledger===null,input.authority);
 check("current_no_activation_body",!Object.hasOwn(F,"ACTIVATION.json"),false);
 check("fresh_deduplication_unresolved",template.deduplication.no_other_selected_target_launch_active===false&&template.deduplication.no_observed_selected_target_acceptance===false&&template.deduplication.selected_target_scope_checked===false,template.deduplication);
 check("operative_accounting_null",template.prior_accounting.prior_consumed_seconds===null&&template.prior_accounting.all_column50_seconds===null&&template.prior_accounting.all_column50_known_lower_bound_seconds===null,template.prior_accounting.old70705_status);
 check("permanent_unknown_preserved",accounting.exact_total_seconds===null&&accounting.old70705==="INTERRUPTED_UNKNOWN"&&accounting.unknown_remainder==="UNQUANTIFIED"&&template.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN",accounting.known_lower_bound_seconds);
 check("whole_root_accounting_observation",accounting.known_lower_bound_seconds===JSON.parse(I["currentRoot/ACCOUNTING.json"]).all_column50_known_lower_bound_seconds&&pinEq(accounting.whole_canonical_accounting,P(I["currentRoot/ACCOUNTING.json"])),accounting.whole_canonical_accounting);
 const late=JSON.parse(F["LATE_ROOT_ACCOUNTING_OBSERVATION.json"]);check("late_closed_accounting_separate",late.known_lower_bound_seconds==="10015.0597478219926"&&late.frozen_preparation_observation_seconds===accounting.known_lower_bound_seconds&&late.added_again===false&&pinEq(late.whole_accounting,P(refs["reference/lateRoot/ACCOUNTING.json"])),late);
 check("baseline238_charge_once",accounting.accepted238repair02.whole_seconds==="52.327372058"&&accounting.accepted238repair02.counted_once===true&&accounting.accepted238repair02.added_again===false,accounting.accepted238repair02);
 check("closed240_charge_once",accounting.closed_original240.whole_seconds==="629.656233649"&&accounting.closed_original240.leaf_seconds_included_not_added==="600.028005673"&&accounting.closed_original240.added_again===false,accounting.closed_original240);
 const oldT=JSON.parse(B["ACTIVATION.TEMPLATE.json"]);check("all_previous_cost_evidence_exact",eq(template.prior_accounting.historical_evidence.slice(0,oldT.prior_accounting.historical_evidence.length),oldT.prior_accounting.historical_evidence),oldT.prior_accounting.historical_evidence.length);
 check("source_status_no_native_claim",authority.native_admission===null&&authority.current.source_only===true&&input.source_scope.source_status.startsWith("SOURCE_ONLY"),authority.status);
 check("historical_failed_source_notes_retained",JSON.parse(I.source_peer_main).supplier_status.supplier231repair01.status==="ROOT_REPORTED_ACTUAL_SOURCE_COMPILE_FAILED_NO_ADMISSION"&&JSON.parse(I.source_peer_main).supplier_status.supplier238.status==="ROOT_REPORTED_ACTUAL_SOURCE_COMPILE_TIMEOUT_NO_ADMISSION",P(I.source_peer_main));
 check("no_provider_or_source_execution",Object.values(scope.execution).every(v=>v===0)&&input.source_scope.old_source_suite_repeated===0&&input.provider_selection.provider_compile_replay_allowed===false,scope.execution);
 return{schema:"p196-sole239-current-author-control-comparisons-v1",status:rows.every(r=>r.pass)?"PASS_AUTHOR_DATA_ONLY_INDEPENDENT_REVIEW_REQUIRED":"FAIL_CURRENT_DATA",comparisons:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,rows,execution:{native:0,controller:0,helper:0,provider:0,source_proof_suite:0,prior_control_suites:0,probe:0,ref_mutation:0},qualification:"Only current control, custody, query-selection and exact-delta DATA comparisons. Existing148/21 source and331/16 actual-baseline control authorities were reused without rerun. No independent approval is claimed."};
}
