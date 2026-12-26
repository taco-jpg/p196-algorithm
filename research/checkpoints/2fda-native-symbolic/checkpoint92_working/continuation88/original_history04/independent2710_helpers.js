{
  "schema": "history04-original-independent-evidence-audit-helpers-v1",
  "execution": "PURE_V8_DATA_ONLY_NO_PROOF_NATIVE_HELPER_BINARY_DECODE",
  "context_builder": "function(){\n const ix=load(\"history04_original_history_compact_text_index\"),texts=Object.fromEntries(ix.filter(x=>x.key).map(x=>[x.path,load(x.key)])),groups={};\n for(const g of [\"history\",\"earlier_clock\",\"finite_rows\",\"selectors\"]){\n  const records=load(\"history04_original_other_evidence_index\").filter(x=>x.group===g&&x.path.startsWith(\"gate/\"));\n  groups[g]={master:load(\"history04_original_master_\"+g),compact:load(\"history04_original_\"+g+\"_compact\"),receipt:load(\"history04_original_\"+g+\"_receipt\"),tree:load(\"history04_original_group_\"+g).json,failed_records:Object.fromEntries(records.map(x=>[x.path,load(x.key)])),plan:load(\"history04_plan_\"+g)};\n }\n const maps={};for(const x of load(\"history04_original_report_ancestry_maps\"))maps[x.sha]=load(\"history04_original_tree_\"+x.sha).json;\n const extra=load(\"history04_original_history_extra_index\");\n return{run:load(\"history04_original_run_observation\").json,chain:load(\"history04_original_commit_chain\"),maps,pathmaps:load(\"history04_original_report_ancestry_maps\"),directories:load(\"history04_original_group_directory_bindings\"),groups,texts,textIndex:ix,plan:load(\"history04_plan_history\"),cut:load(\"history04_source_cut\"),inner:load(\"history04_inner_manifest\"),registry:load(\"history04_registry140\"),metadata:load(\"history04_metadata140\"),bootstrap:load(extra.find(x=>x.path.includes(\"bootstrap-result\")).key),checkout_plan:load(extra.find(x=>x.path.includes(\"checkout-plan\")).key),controller:load(\"history04_runtime_controller\"),collector:load(\"history04_runtime_collector\"),bootstrap_source:load(\"history04_runtime_bootstrap\"),pins:load(\"history04_final_pins\"),authorities:{selection:load(\"history04_root_selection_review\").pin,runtime:load(\"history04_current_runtime_review\").pin,restoration:load(\"history04_current_restoration_review\").pin,inner:load(\"history04_current_inner_review\").pin},raw_boundary:{all_compact_records:19,all_compact_raw_bytes:3518022,new_object:{blob:\"bf9816b6b0a48591afac0f3261d446c394e5ab94\",sha256:\"d2b9244c25e006d10d5fe73ba23f28020bad30809d39fc666cb83a783746ba84\",bytes:2904016},root_reported_all19_raw_bound:true,root_reviewer:\"/root\",our_new_object_decodes:0,our_old_object_decodes:0,our_compact_inflations:0}};\n}",
  "functions": {
    "binding": "function(c){\n const a=[],ck=(name,pass,detail)=>a.push({name,pass:!!pass,detail}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),j=x=>JSON.parse(x.raw);\n const p=j(c.plan),m=j(c.groups.history.master),r=j(c.groups.history.receipt),b=j(c.bootstrap),d=j(c.texts[\"context/driver-result.json\"]),cut=j(c.cut);\n ck(\"one original terminal push\",c.run.id===51953122505&&c.run.run_attempt===1&&c.run.event===\"push\"&&c.run.status===\"completed\"&&c.run.conclusion===\"failure\"&&c.run.head_sha===\"6c42b6163d302568337690a9561e3039c2762c28\"&&c.run.workflow_id===469185407);\n for(const [label,x]of Object.entries({plan:c.plan,cut:c.cut,inner:c.inner,registry:c.registry,metadata:c.metadata,bootstrap:c.bootstrap,checkout:c.checkout_plan,controller:c.controller,collector:c.collector,bootstrap_source:c.bootstrap_source,pins:c.pins})){const h=pinOf(x.raw);ck(label+\" full text identity\",h.blob===x.pin.blob&&h.sha256===x.pin.sha256&&h.bytes===x.pin.bytes,x.pin);}\n ck(\"runtime and checkout plans exact\",c.plan.raw===c.checkout_plan.raw&&c.plan.raw===c.texts[\"context/runtime-plan.json\"].raw);\n ck(\"fixed140/280/13/28 scope\",p.input_pair_count===140&&p.input_member_count===280&&p.input_raw_bytes===73743076&&p.new_target_count_total===13&&p.new_endpoint_count_total===28);\n ck(\"source/registry/metadata pointers\",p.source_cut.sha256===c.cut.pin.sha256&&p.registry_sha256===c.registry.pin.sha256&&p.accepted_module_metadata.sha256===c.metadata.pin.sha256);\n ck(\"exact group order\",eq(p.target_order,cut.groups.history.target_order)&&eq(m.target_order,p.target_order));\n ck(\"no old proof rebuilt/replayed\",m.existing_modules_recompiled===false&&m.existing_modules_replayed===false&&b.accepted_proofs_rebuilt===false);\n ck(\"strict resources exact\",eq(m.strict_limits,p.strict_limits));\n ck(\"one original controller invocation\",b.invocation_count===1&&d.gate_invocation_count===1&&b.gate_invoked===true&&d.old_native_attempt_reinvoked===false&&eq(b.command,d.command));\n ck(\"controller/utility digests\",p.controller_sha256===c.controller.pin.sha256&&m.controller_sha256===p.controller_sha256&&b.controller_sha256===p.controller_sha256&&d.controller_sha256===p.controller_sha256&&m.strict_utility_sha256===p.utility_sha256);\n ck(\"collector/bootstrap/pins digests\",r.collector_sha256===c.collector.pin.sha256&&b.bootstrap_sha256===c.bootstrap_source.pin.sha256&&b.hosted_pins_sha256===c.pins.pin.sha256);\n ck(\"plan digest all original layers\",[m,b,d].every(x=>x.source_plan_sha256===c.plan.pin.sha256)&&r.expected_plan_sha256===c.plan.pin.sha256);\n ck(\"compiler/checker observed identities\",r.data_validation.runtime.compiler.sha256===p.compiler_sha256&&r.data_validation.runtime.checker.sha256===p.checker_sha256&&m.compiler_sha256===p.compiler_sha256&&m.checker_sha256===p.checker_sha256&&m.checker_commit===p.checker_commit);\n ck(\"original group failure retained\",b.status===\"failed\"&&b.returncode===1&&d.returncode===1&&m.status===\"failed\");\n ck(\"driver and bootstrap original digests\",b.driver_result_sha256===c.texts[\"context/driver-result.json\"].pin.sha256&&r.sha256[\"context/bootstrap-result-history.json\"]===c.bootstrap.pin.sha256);\n ck(\"restoration140/280/73743076\",b.restored_original_dependency_pairs===140&&b.restored_input_members===280&&b.restored_raw_bytes===73743076&&b.restoration_manifest_sha256===p.restoration_manifest.sha256);\n ck(\"shared transport original no retry\",b.dependency_transport_policy===\"SAME_ENDPOINT_IDENTITY_CLASSIFIED_RATE_LIMIT_ONLY\"&&b.dependency_transport_retries_started===0&&b.dependency_transport_diagnostics.length===0);\n ck(\"collector no proof/helper/mutation\",r.proof_tool_invocations===0&&r.project_helper_invocations===0&&r.query_invocations===0&&r.original_files_modified===false);\n ck(\"collector clean validations\",r.capture_errors.length===0&&r.validation_errors.length===0&&r.captured_originals_still_match===true&&r.runtime_plan_hash_verified===true);\n ck(\"original artifact manifest clean\",r.original_artifact_manifest_check.original_bytes_preserved===true&&r.original_artifact_manifest_check.mismatches.length===0);\n ck(\"collector no admission\",r.acceptance_claimed===false);\n return a;\n}",
    "stages": "function(c){\n const a=[],ck=(name,pass,detail)=>a.push({name,pass:!!pass,detail}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),j=x=>JSON.parse(x.raw);\n const p=j(c.plan),m=j(c.groups.history.master),r=j(c.groups.history.receipt),t=j(c.texts[\"gate/target-0.json\"]),spec=p.targets[t.module],mod=\"P196.Actual196AZeroInterior\",root=\"/home/runner/work/_temp/p196-hosted-actual196-a0-history04\",out=root+\"/outputs/hosted_actual196_a0_history04_history_attempt01\",art=j(c.texts[\"context/original-artifact-files.json\"]);\n ck(\"exact original complete target\",t.module===mod&&t.status===\"passed\"&&t.stage===\"complete\"&&eq(m.targets[mod],t)&&eq(m.completed_targets,[mod]));\n ck(\"exact source/object paths\",t.source===out+\"/payload/\"+spec.source&&t.object===out+\"/payload/\"+spec.object);\n ck(\"no new predecessor target used\",eq(t.completed_predecessors,[])&&eq(t.predecessor_objects,{}));\n ck(\"only admitted direct dependencies\",eq(spec.imports,[\"P196.Actual196AZeroNineRun\",\"P196.Actual196OverflowPredecessor\"])&&spec.imports.every(x=>p.modules[x]));\n const src=c.texts[\"gate/payload/\"+spec.source].raw,h=pinOf(src);\n ck(\"current reviewed original source\",h.blob===spec.source_blob&&h.sha256===spec.source_sha256&&h.bytes===spec.source_bytes&&spec.source_blob===\"a7cbb2508f14d263439f7b94b1a26fa987b77e04\"&&t.source_sha256===h.sha256);\n ck(\"exact source imports/options\",eq(src.split(\"\\n\").filter(x=>x.startsWith(\"import \")).map(x=>x.slice(7)),spec.imports)&&eq(src.split(\"\\n\").filter(x=>x.startsWith(\"set_option \")),spec.resource_options));\n ck(\"exact source print literals\",eq(src.split(\"\\n\").filter(x=>x.startsWith(\"#print axioms \")).map(x=>x.slice(14)),spec.printed_endpoint_literals));\n ck(\"exact raw guard\",!/\\b(sorry|admit|native_decide|unsafe)\\b|^\\s*axiom\\s/m.test(src));\n for(const x of spec.source_reviews){const v=c.texts[\"context/runtime-controls/\"+x.control_path];ck(\"source review \"+x.control_path,!!v&&v.pin.blob===x.blob&&v.pin.sha256===x.sha256&&v.pin.bytes===x.bytes);}\n for(const f of [\"source_unchanged\",\"object_unchanged\",\"strict_object_and_replayed_object_identical\",\"object_unchanged_after_replay\"])ck(f,t[f]===true);\n const names=[\"strict-build-0\",\"official-same-object-replay-0\",\"audit-imported-endpoints-0\"],fields=[\"build\",\"replay\",\"endpoint_audit\"],compiler=root+\"/\"+p.compiler_path,checker=root+\"/\"+p.checker_path,commands=[[compiler,\"-j1\",\"-DwarningAsError=true\",\"-o\",t.object,t.source],[checker,mod],[compiler,\"-j1\",\"-DwarningAsError=true\",out+\"/AuditTarget0.lean\"]];\n for(let i=0;i<3;i++){\n  const name=names[i],s=t[fields[i]],x=c.texts[\"gate/\"+name+\".json\"],log=c.texts[\"gate/\"+name+\".log\"];\n  ck(name+\" exact receipt\",eq(s,j(x))&&eq(m.actions[i],s));\n  ck(name+\" exact command\",eq(s.command,commands[i]),s.command);\n  ck(name+\" passed with fixed resources\",s.status===\"passed\"&&s.exit_code===0&&!s.wall_timeout&&s.cpu_limit_seconds===1200&&s.wall_limit_seconds===1210&&s.address_space_limit_bytes===8589934592&&s.seconds<1210);\n  ck(name+\" same object directory and thread\",s.cwd===out+\"/payload/sources\"&&s.LEAN_PATH===out+\"/payload/lib\"&&s.LEAN_NUM_THREADS===\"1\"&&eq(s.cpu_affinity,[0]));\n  ck(name+\" log/artifact identity\",s.log_sha256===log.pin.sha256&&art[name+\".json\"]===x.pin.sha256&&art[name+\".log\"]===log.pin.sha256);\n }\n ck(\"empty replay log\",c.texts[\"gate/official-same-object-replay-0.log\"].raw===\"\");\n const auditSource=\"import \"+mod+\"\\n#print axioms \"+spec.endpoints[0]+\"\\n\";\n ck(\"imported audit source exact\",c.texts[\"gate/AuditTarget0.lean\"].raw===auditSource&&pinOf(auditSource).sha256===t.audit_source_sha256);\n const ax={};for(const line of c.texts[\"gate/audit-imported-endpoints-0.log\"].raw.trim().split(\"\\n\")){const k=line.match(/^'([^']+)' depends on axioms: \\[([^\\]]*)\\]$/);if(k)ax[k[1]]=k[2]?k[2].split(\",\").map(s=>s.trim()):[];}\n ck(\"one exact imported endpoint\",eq(Object.keys(ax),spec.endpoints)&&spec.endpoints.length===1&&eq(t.endpoints,spec.endpoints));\n ck(\"exact clean axioms\",eq(ax,t.axioms)&&eq(ax,t.build_axioms)&&Object.values(ax).every(v=>v.every(x=>[\"propext\",\"Classical.choice\",\"Quot.sound\"].includes(x))));\n ck(\"build and imported print logs identical\",c.texts[\"gate/strict-build-0.log\"].raw===c.texts[\"gate/audit-imported-endpoints-0.log\"].raw);\n return a;\n}",
    "inputs": "function(c){\n const a=[],ck=(name,pass,detail)=>a.push({name,pass:!!pass,detail}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),j=x=>JSON.parse(x.raw);\n const p=j(c.plan),m=j(c.groups.history.master),r=j(c.groups.history.receipt),inner=j(c.inner),reg=j(c.registry),meta=j(c.metadata),art=j(c.texts[\"context/original-artifact-files.json\"]),root=\"/home/runner/work/_temp/p196-hosted-actual196-a0-history04\",out=root+\"/outputs/hosted_actual196_a0_history04_history_attempt01\",leaves=new Map(c.groups.history.tree.tree.filter(x=>x.type===\"blob\").map(x=>[x.path,x]));\n ck(\"all exact140 registry entries\",reg.count===140&&reg.pairs.length===140&&new Set(reg.pairs.map(x=>x.module)).size===140&&eq(Object.keys(p.modules).sort(),reg.pairs.map(x=>x.module).sort()));\n ck(\"all current metadata records preserved\",eq(p.modules,meta.modules));\n ck(\"original140/280 readonly flags\",m.all140_inputs_bound_to_root_registry===true&&m.all280_readonly_inputs_verified===true&&m.all_preflight_inputs_verified===true&&m.accepted_inputs_materialization===\"verified_readonly_copies\");\n ck(\"receipt has exact140 input pairs\",Object.keys(r.data_validation.input_pairs).length===140);\n let total=0;\n for(const pair of reg.pairs){\n  const mod=pair.module,md=meta.modules[mod],v=r.data_validation.input_pairs[mod];\n  ck(\"accepted pair \"+mod,!!md&&!!v&&pair.source_sha256===md.source_sha256&&pair.object_sha256===md.object_sha256&&eq(md,p.modules[mod]));\n  for(const kind of [\"source\",\"object\"]){\n   const w=v[kind],sha=md[kind+\"_sha256\"],bytes=md[kind+\"_bytes\"],relative=md[kind],inv=r.original_gate_inventory[\"payload/\"+relative];total+=bytes;\n   ck(mod+\" \"+kind+\" readonly input\",w.expected_sha256===sha&&w.original.sha256===sha&&w.original.bytes===bytes&&w.original.mode===292);\n   ck(mod+\" \"+kind+\" readonly copied payload\",w.payload.sha256===sha&&w.payload.bytes===bytes&&w.payload.mode===292);\n   ck(mod+\" \"+kind+\" disjoint copy paths\",w.input_path===root+\"/\"+md[kind+\"_input_path\"]&&w.payload_path===out+\"/payload/\"+relative&&!(w.original.device===w.payload.device&&w.original.inode===w.payload.inode));\n   ck(mod+\" \"+kind+\" original artifact authority\",!!inv&&inv.sha256===sha&&inv.bytes===bytes&&inv.report_bytes_exported===false&&art[\"payload/\"+relative]===sha);\n  }\n }\n ck(\"exact73743076 input bytes\",total===73743076);\n ck(\"exact233 nonplan controls\",Object.keys(p.control_hashes).length===233&&Object.keys(r.data_validation.control_files).length===233);\n for(const [path,sha]of Object.entries(p.control_hashes)){\n  const pin=inner.files[path],v=r.data_validation.control_files[path],leaf=leaves.get(\"context/runtime-controls/\"+path),ex=r.raw_exports[\"context/runtime-controls/\"+path];\n  ck(\"control frozen \"+path,!!pin&&pin.sha256===sha);\n  ck(\"control readonly \"+path,!!v&&v.sha256===sha&&v.bytes===pin.bytes&&v.mode===292);\n  ck(\"control Git leaf \"+path,!!leaf&&leaf.sha===pin.blob&&leaf.size===pin.bytes&&leaf.mode===\"100644\");\n  ck(\"control exported identity \"+path,!!ex&&ex.sha256===sha&&ex.bytes===pin.bytes&&r.sha256[\"context/runtime-controls/\"+path]===sha);\n }\n ck(\"all178 provenance hashes\",Object.keys(p.provenance_hashes).length===178&&Object.entries(p.provenance_hashes).every(([path,sha])=>p.control_hashes[path]===sha));\n ck(\"current plan extra control\",leaves.get(\"context/runtime-controls/plans/history.json\")?.sha===c.plan.pin.blob&&r.observations[\"runtime-controls/plans/history.json\"]?.sha256===c.plan.pin.sha256);\n return a;\n}",
    "packet": "function(c){\n const a=[],ck=(name,pass,detail)=>a.push({name,pass:!!pass,detail}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),j=x=>JSON.parse(x.raw),co=j(c.groups.history.compact),r=j(c.groups.history.receipt),t=j(c.texts[\"gate/target-0.json\"]),leaves=new Map(c.groups.history.tree.tree.filter(x=>x.type===\"blob\").map(x=>[x.path,x]));\n ck(\"compact exact original identifiers\",co.group===\"history\"&&co.source_commit===c.run.head_sha&&co.run_id===\"51953122505\"&&co.run_attempt===\"1\"&&co.source_plan_sha256===c.plan.pin.sha256);\n ck(\"compact exact completed prefix\",eq(co.captured_complete_targets,[t.module])&&eq(co.original_completed_targets,[t.module])&&eq(r.exported_complete_targets,[t.module]));\n ck(\"compact does not self-admit\",co.acceptance_claimed===false&&co.original_master_was_not_rewritten===true&&co.terminal_or_missing_outcomes_were_not_synthesized===true);\n ck(\"compact retains original failure\",co.original_master_status===\"failed\"&&co.original_process_returncode===1);\n ck(\"compact excludes accepted binaries\",co.accepted_input_count===140&&co.accepted_dependency_payloads_embedded===false&&r.accepted_dependency_binary_copies_in_report===0);\n ck(\"exact19 compact entries\",Object.keys(co.files).length===19);\n ck(\"exact one new object stream\",Object.keys(co.files).filter(x=>x.endsWith(\".olean\")).length===1);\n ck(\"exact one pair/one print\",co.captured_complete_pairs.length===1&&co.captured_endpoint_count===1&&co.captured_complete_pairs[0].object_sha256===t.object_sha256&&co.captured_complete_pairs[0].source_sha256===t.source_sha256&&eq(co.captured_complete_pairs[0].axioms,t.axioms));\n ck(\"compact packet receipt identity\",r.complete_prefix_packet.sha256===c.groups.history.compact.pin.sha256&&r.complete_prefix_packet.bytes===c.groups.history.compact.pin.bytes);\n let bytes=0;\n for(const [path,x]of Object.entries(co.files)){\n  bytes+=x.bytes;const leaf=leaves.get(path),ex=r.raw_exports[path];\n  ck(\"compact Git size \"+path,!!leaf&&leaf.size===x.bytes&&leaf.mode===\"100644\");\n  ck(\"compact exported digest \"+path,!!ex&&ex.sha256===x.sha256&&ex.bytes===x.bytes&&r.sha256[path]===x.sha256);\n  ck(\"original compressed stream retained \"+path,x.encoding===\"zlib+base64\"&&typeof x.data===\"string\");\n  if(path.endsWith(\".olean\"))ck(\"Root-only raw object exact identity\",leaf.sha===c.raw_boundary.new_object.blob&&x.sha256===c.raw_boundary.new_object.sha256&&x.bytes===c.raw_boundary.new_object.bytes);\n  else{const y=c.texts[path],h=pinOf(y.raw);ck(\"original text full identity \"+path,h.blob===leaf.sha&&h.blob===y.pin.blob&&h.sha256===x.sha256&&h.bytes===x.bytes,y.pin);}\n }\n ck(\"all19 raw metadata3518022 bytes\",bytes===3518022);\n ck(\"exact successful pair2919058 bytes\",15042+c.raw_boundary.new_object.bytes===2919058);\n ck(\"no object read or decode in independent review\",c.raw_boundary.our_new_object_decodes===0&&c.raw_boundary.our_old_object_decodes===0&&c.raw_boundary.our_compact_inflations===0);\n return a;\n}",
    "outcomes": "function(c){\n const a=[],outcomes=[],ck=(name,pass,detail)=>a.push({name,pass:!!pass,detail}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),j=x=>JSON.parse(x.raw),cut=j(c.cut);\n for(const[g,v]of Object.entries(c.groups)){\n  const m=j(v.master),p=j(v.plan),co=j(v.compact),r=j(v.receipt),order=p.target_order,complete=m.completed_targets,failed=Object.values(m.targets).filter(x=>x.status===\"failed\").map(x=>x.module),tree=new Map(v.tree.tree.filter(x=>x.type===\"blob\").map(x=>[x.path,x]));\n  for(const[label,x]of Object.entries({master:v.master,compact:v.compact,receipt:v.receipt,plan:v.plan})){const h=pinOf(x.raw);ck(g+\" \"+label+\" full identity\",h.blob===x.pin.blob&&h.sha256===x.pin.sha256&&h.bytes===x.pin.bytes);}\n  ck(g+\" exact frozen order\",eq(order,cut.groups[g].target_order)&&eq(m.target_order,order));\n  ck(g+\" failure follows complete prefix\",m.status===\"failed\"&&failed.length===1&&eq(complete,order.slice(0,complete.length))&&failed[0]===order[complete.length]&&eq(Object.keys(m.targets),order.slice(0,complete.length+1)));\n  ck(g+\" exact blocked suffix\",eq(m.blocked_targets,order.slice(complete.length+1)));\n  ck(g+\" no accepted rebuild or replay\",m.existing_modules_recompiled===false&&m.existing_modules_replayed===false);\n  ck(g+\" exact frozen plan/controller/registry\",m.source_plan_sha256===v.plan.pin.sha256&&m.controller_sha256===c.controller.pin.sha256&&m.registry_sha256===c.registry.pin.sha256);\n  ck(g+\" input restoration preflight passed\",m.all140_inputs_bound_to_root_registry===true&&m.all280_readonly_inputs_verified===true&&m.all_preflight_inputs_verified===true);\n  ck(g+\" original compact IDs and outcomes\",co.group===g&&co.source_commit===c.run.head_sha&&co.run_id===\"51953122505\"&&co.run_attempt===\"1\"&&eq(co.original_completed_targets,complete)&&eq(co.original_blocked_targets,m.blocked_targets));\n  ck(g+\" original receipt identity\",r.group===g&&r.source_commit===c.run.head_sha&&r.run_id===\"51953122505\"&&r.run_attempt===\"1\"&&r.expected_plan_sha256===v.plan.pin.sha256&&r.acceptance_claimed===false);\n  ck(g+\" compact packet receipt binding\",r.complete_prefix_packet.sha256===v.compact.pin.sha256&&r.complete_prefix_packet.bytes===v.compact.pin.bytes);\n  const i=complete.length,t=m.targets[failed[0]],build=v.failed_records[\"gate/strict-build-\"+i+\".json\"],log=v.failed_records[\"gate/strict-build-\"+i+\".log\"],target=v.failed_records[\"gate/target-\"+i+\".json\"];\n  ck(g+\" failed target receipt exact\",eq(j(target),t)&&t.stage===\"strict_compile\"&&t.source_sha256===cut.targets[t.module].source.sha256);\n  ck(g+\" failed strict build/log exact\",eq(j(build),t.build)&&t.build.exit_code===1&&t.build.status===\"failed\"&&t.build.log_sha256===log.pin.sha256&&log.raw.includes(\"error:\"));\n  for(const[path,x]of Object.entries(v.failed_records)){const h=pinOf(x.raw),e=tree.get(path);ck(g+\" original failure \"+path,h.blob===x.pin.blob&&h.sha256===x.pin.sha256&&h.bytes===x.pin.bytes&&e?.sha===h.blob&&e.size===h.bytes,x.pin);}\n  const path=\"gate/payload/sources/\"+failed[0].replaceAll(\".\",\"/\")+\".lean\",sp=cut.targets[failed[0]].source;\n  ck(g+\" exact failed source Git leaf\",tree.get(path)?.sha===sp.blob&&tree.get(path).size===sp.bytes);\n  for(const[path,x]of [[\"gate/strict-object-verification.json\",v.master],[\"complete-prefix.json\",v.compact],[\"receipt_manifest.json\",v.receipt]])ck(g+\" final report \"+path,tree.get(path)?.sha===x.pin.blob&&tree.get(path).size===x.pin.bytes);\n  outcomes.push({group:g,completed:complete,failed,blocked:m.blocked_targets,prints:co.captured_endpoint_count,tree:v.tree.sha,master:v.master.pin,compact:v.compact.pin,receipt:v.receipt.pin,failed_log:log.pin,raw_records:Object.keys(co.files).length,raw_metadata_bytes:Object.values(co.files).reduce((n,x)=>n+x.bytes,0)});\n }\n ck(\"whole original1complete1print4failed8blocked\",outcomes.reduce((n,x)=>n+x.completed.length,0)===1&&outcomes.reduce((n,x)=>n+x.prints,0)===1&&outcomes.reduce((n,x)=>n+x.failed.length,0)===4&&outcomes.reduce((n,x)=>n+x.blocked.length,0)===8);\n return{checks:a,outcomes};\n}",
    "ancestry": "function(c){\n const a=[],ck=(name,pass,detail)=>a.push({name,pass:!!pass,detail}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);\n const expected=[\"18213047dfecce3a233f93c52a8df711b8e3f965\",\"f7c53ab2d15569779f5444c1e2b11149b2e770d4\",\"617d42f49d94f96d1df6be0940740629279437ba\",\"87fc5ac0c985d8ef4738005a584f091aeac50702\",\"6c42b6163d302568337690a9561e3039c2762c28\"];\n ck(\"complete immutable original report chain\",eq(c.chain.map(x=>x.sha),expected));\n for(let i=0;i<4;i++)ck(\"sole parent for report \"+i,c.chain[i].parents.length===1&&c.chain[i].parents[0]===c.chain[i+1].sha);\n const byRoot=new Map();for(const x of c.pathmaps){if(!byRoot.has(x.root))byRoot.set(x.root,new Map());byRoot.get(x.root).set(x.path,x);}\n const norm=(entries,omit)=>entries.filter(x=>x.path!==omit).map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha})).sort((x,y)=>x.path.localeCompare(y.path));\n const paths=[\"\",\"reports\",\"reports/research\",\"reports/research/TwoFdaActual196A0History04\",\"reports/research/TwoFdaActual196A0History04/51953122505_1\"],children=[\"reports\",\"research\",\"TwoFdaActual196A0History04\",\"51953122505_1\"],groupOrder=[\"selectors\",\"finite_rows\",\"earlier_clock\",\"history\"];\n const diffs=[];\n for(let i=0;i<4;i++){\n  const newer=byRoot.get(c.chain[i].tree),older=byRoot.get(c.chain[i+1].tree);\n  for(let d=0;d<paths.length;d++){\n   const path=paths[d],n=newer.get(path),o=older.get(path);if(!n)throw Error(\"Missing original current map \"+path);\n   if(!o){ck(\"new report scope \"+i+\"/\"+path,i===3&&d>=3,\"not present in immutable source parent\");continue;}\n   const child=d<4?children[d]:groupOrder[i],ne=c.maps[n.sha].tree,oe=c.maps[o.sha].tree;\n   ck(\"exact report-only siblings \"+i+\"/\"+path,eq(norm(ne,child),norm(oe,child)),{before:o.sha,after:n.sha,only_child:child});\n   diffs.push({before_root:c.chain[i+1].tree,after_root:c.chain[i].tree,path,before:o.sha,after:n.sha,only_child:child,other_siblings:oe.filter(x=>x.path!==child).length});\n  }\n  const last=newer.get(paths[4]),entries=c.maps[last.sha].tree,oldLast=older.get(paths[4]),oldEntries=oldLast?c.maps[oldLast.sha].tree:[];\n  ck(\"exact group addition \"+groupOrder[i],entries.length===oldEntries.length+1&&entries.some(x=>x.path===groupOrder[i]&&x.sha===c.groups[groupOrder[i]].tree.sha));\n }\n for(const x of c.pathmaps)ck(\"Git identity directory \"+x.sha,treeHash(c.maps[x.sha].tree)===x.sha,{path:x.path});\n for(const d of c.directories){\n  const tree=c.groups[d.group].tree,prefix=d.path?d.path+\"/\":\"\";\n  const es=tree.tree.filter(e=>e.path.startsWith(prefix)&&!e.path.slice(prefix.length).includes(\"/\")).map(e=>({...e,path:e.path.slice(prefix.length)}));\n  ck(\"Git identity group \"+d.group+\"/\"+d.path,treeHash(es)===d.sha,d.sha);\n }\n return{checks:a,diffs,canonical_chain:c.chain,path_maps:c.pathmaps,group_directory_bindings:c.directories};\n}"
  },
  "git_tree_hash_function": "function(entries){\n const utf=eval(\"(\"+load(\"DataUtf8Function\")+\")\"),sha=eval(\"(\"+load(\"DataSha1BytesFunction\")+\")\");\n const cmp=(a,b)=>{const x=utf(a.path+(a.type===\"tree\"?\"/\":\"\")),y=utf(b.path+(b.type===\"tree\"?\"/\":\"\"));for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];return x.length-y.length;};\n const out=[];let size=0;\n for(const e of entries.slice().sort(cmp)){\n  const mode=e.mode.replace(/^0+/,\"\")||\"0\",name=utf(mode+\" \"+e.path+\"\\0\"),id=Uint8Array.from(e.sha.match(/../g).map(x=>parseInt(x,16)));\n  const b=new Uint8Array(name.length+20);b.set(name);b.set(id,name.length);out.push(b);size+=b.length;\n }\n const head=utf(\"tree \"+size+\"\\0\"),all=new Uint8Array(head.length+size);all.set(head);let n=head.length;for(const b of out){all.set(b,n);n+=b.length;}return sha(all);\n}",
  "text_pin_function": "function(raw){const F=k=>Function(\"return (\"+load(k)+\")\")(),utf8=F(\"DataUtf8Function\"),b=utf8(raw),h=utf8(\"blob \"+b.length+\"\\0\"),all=new Uint8Array(h.length+b.length);all.set(h);all.set(b,h.length);return{blob:F(\"DataSha1BytesFunction\")(all),sha256:F(\"DataSha256BytesFastFunction\")(b),bytes:b.length,mode:292};}",
  "hash_dependencies": [
    "DataUtf8Function",
    "DataSha1BytesFunction",
    "DataSha256BytesFastFunction"
  ],
  "input_contract": {
    "original_run": 51953122505,
    "original_source": "6c42b6163d302568337690a9561e3039c2762c28",
    "context_texts": [
      {
        "path": "context/driver-result.json",
        "pin": {
          "blob": "c4bba02d99142fcd444f77fde2aeef27af85fcc0",
          "sha256": "341c34d0ec742273f471f54fe62fc1d3ccbe80af3f8632cd2015c99b28d18f9a",
          "bytes": 813
        }
      },
      {
        "path": "context/original-artifact-files.json",
        "pin": {
          "blob": "8c7d7f7dc03615fb3b0fbebed63e2169a3da7823",
          "sha256": "1845abed0b0ab7a2b167d1096f4b626fce2dbab332164b6577acfc088fc80338",
          "bytes": 39823
        }
      },
      {
        "path": "context/original-master.json",
        "pin": {
          "blob": "235a7738bcbe737b2efe95148182a3838e7fabad",
          "sha256": "19ae1646a239009bb9ba0b1396ede1196d92e3cc8e36e0f3e07878526c86d257",
          "bytes": 17336
        }
      },
      {
        "path": "context/runtime-controls/ACCEPTED_PAIR_REGISTRY.json",
        "pin": {
          "blob": "70a8a7228bcce7531a02c83767dac3f5ec1b4139",
          "sha256": "91615b0ab876edb4eed70a728594f5eec083eaa599ee8ce4558e4dadcefb974d",
          "bytes": 51444
        }
      },
      {
        "path": "context/runtime-controls/provenance/history04/repairs/root_interior39_review.json",
        "pin": {
          "blob": "91be56428b7adee3afe3635bb10ee9280b8d8c1d",
          "sha256": "c18a49adf56715fdf0b0eb70d7f9f74357aad271049f5c5fbbd70db0bd361eb6",
          "bytes": 2288
        }
      },
      {
        "path": "context/runtime-controls/provenance/source_reviews/root_predecessor_interior68.json",
        "pin": {
          "blob": "6d7cb00f5a1781a5f1245c04ce6cec6910386329",
          "sha256": "391e1c6d911dedb9429f046f04972023cc144292cfd9894b94b5bd3e985692d2",
          "bytes": 5962
        }
      },
      {
        "path": "context/runtime-controls/strict_registry_gate.py",
        "pin": {
          "blob": "ebb0434776767d6e6b88dcb4b37d109a80c798d3",
          "sha256": "6689d1c0d4a18ab97cd983c96fc02bc1e3e0a129ce0573c9e188ca17798aeca0",
          "bytes": 11733
        }
      },
      {
        "path": "context/runtime-controls/utility.py",
        "pin": {
          "blob": "deed45c8ca9bcf6ae7815250c20e8e7b1945c673",
          "sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9",
          "bytes": 20996
        }
      },
      {
        "path": "context/runtime-plan.json",
        "pin": {
          "blob": "4e7c0a9595d578d9f8a2ac61b5ec0cd407b48c71",
          "sha256": "19441d8c9c42cac3647043838a1b431d29a2c3c0fda224075fa42fe454bd0888",
          "bytes": 438964
        }
      },
      {
        "path": "gate/AuditTarget0.lean",
        "pin": {
          "blob": "74664b581d8079ab3551b3ac37ba0d8c2885151c",
          "sha256": "4676d69623b4067146fb2efb06ed1b9666decd0de32c977cf8d69bc1a85f1504",
          "bytes": 104
        }
      },
      {
        "path": "gate/audit-imported-endpoints-0.json",
        "pin": {
          "blob": "d961310ebf4e1be974f1bd5c0c0636f5845dd545",
          "sha256": "1cf3d023970b9b0be4fe9e9293942138c3b96ee7ef89dc6bc0ed060c71a354c2",
          "bytes": 1259
        }
      },
      {
        "path": "gate/audit-imported-endpoints-0.log",
        "pin": {
          "blob": "121d73f0130017e9501062c19111aa4216625ad2",
          "sha256": "28eb51c670e40e3b5af51919cf5e3d3c8cbf1e645166559b920ff3cf9d954477",
          "bytes": 116
        }
      },
      {
        "path": "gate/official-same-object-replay-0.json",
        "pin": {
          "blob": "75c3423a3f739aff2adc0a2f41f402e3c080bc42",
          "sha256": "0659a00432f7f30ee4fdfd1ca8c3c76bfba1e43567827ef3469a9d73d2791004",
          "bytes": 1132
        }
      },
      {
        "path": "gate/official-same-object-replay-0.log",
        "pin": {
          "blob": "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391",
          "sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
          "bytes": 0
        }
      },
      {
        "path": "gate/payload/sources/P196/Actual196AZeroInterior.lean",
        "pin": {
          "blob": "a7cbb2508f14d263439f7b94b1a26fa987b77e04",
          "sha256": "a6b0e32a3c5f6612f1f0994c8c6926c9e9624870051249168b2c69c4432b95ba",
          "bytes": 15042
        }
      },
      {
        "path": "gate/strict-build-0.json",
        "pin": {
          "blob": "6586415c6dd19abd08fd28580597aa9cadbc7d7a",
          "sha256": "af3f65bfb62c4ab96622143cb431bd3a3b2650060c96376fb6b049c3fb29a4da",
          "bytes": 1430
        }
      },
      {
        "path": "gate/strict-build-0.log",
        "pin": {
          "blob": "121d73f0130017e9501062c19111aa4216625ad2",
          "sha256": "28eb51c670e40e3b5af51919cf5e3d3c8cbf1e645166559b920ff3cf9d954477",
          "bytes": 116
        }
      },
      {
        "path": "gate/target-0.json",
        "pin": {
          "blob": "64bcef3994048ceede62872190af6eb931867cc6",
          "sha256": "94c8dbfc9a7256216dcc7a06c9fc510d549b73d850ce3629f153556edc24e13f",
          "bytes": 5448
        }
      }
    ],
    "bootstrap": {
      "blob": "3d60313152d82fd44ee6f5190490908cbd434e08",
      "sha256": "5615f61bbbd0c5c3429df342a734fb83a667a8555403c550bd9a6e2174176d1e",
      "bytes": 4597
    },
    "source_cut": {
      "blob": "d253c5fa693dea285f48c27453e0c268a31a891e",
      "sha256": "892b7591d94ae01f270621eb363622db595065ce08fe3f36403cb36784a3e25c",
      "bytes": 166490
    },
    "plan": {
      "blob": "4e7c0a9595d578d9f8a2ac61b5ec0cd407b48c71",
      "sha256": "19441d8c9c42cac3647043838a1b431d29a2c3c0fda224075fa42fe454bd0888",
      "bytes": 438964
    },
    "registry": {
      "blob": "70a8a7228bcce7531a02c83767dac3f5ec1b4139",
      "sha256": "91615b0ab876edb4eed70a728594f5eec083eaa599ee8ce4558e4dadcefb974d",
      "bytes": 51444
    },
    "metadata": {
      "blob": "b48179b2ef3441b8f618491ca98796ad920f4af6",
      "sha256": "ca2e624cd706e6d8fd2326079edfcfccedc0dacbf5fbf1f555a6a46c6f691cf1",
      "bytes": 304378
    },
    "inner": {
      "blob": "51e3ac0891cd8c90432ec99b302d77484ad90a7d",
      "sha256": "299981542a88b798b9fa8bc6be30bfe9f10ae87beb7df9ab6952190311f472c2",
      "bytes": 359108
    },
    "group_records": [
      {
        "group": "history",
        "completed": [
          "P196.Actual196AZeroInterior"
        ],
        "failed": [
          "P196.Actual196OverflowSkewNine"
        ],
        "blocked": [
          "P196.Actual196AZeroFirstOddNine",
          "P196.Actual196AZeroAlternatingRise",
          "P196.Actual196AZeroOnsetTenExclusion",
          "P196.Actual196AZeroOnsetTwelveExclusion"
        ],
        "prints": 1,
        "tree": "269461f381f72ae0a848a91d3e93666d88d7a63e",
        "master": {
          "blob": "235a7738bcbe737b2efe95148182a3838e7fabad",
          "sha256": "19ae1646a239009bb9ba0b1396ede1196d92e3cc8e36e0f3e07878526c86d257",
          "bytes": 17336
        },
        "compact": {
          "blob": "6aa73852d282a2124dc54b1691d30bd571413dd2",
          "sha256": "7453e1b4bec43954d20773aa328e4693bc4ab68980c89d1ab11e64841d1ed063",
          "bytes": 1453626
        },
        "receipt": {
          "blob": "8d191e05213d22350dc2f2b4d9741c631bf70010",
          "sha256": "69ffd570fe8f649ae571420729dd2be29a4f540736a145010335fa007d6fbebc",
          "bytes": 685141
        },
        "failed_log": {
          "blob": "d5b53945fa067f64cb9ceb91ce92e7410e8a8358",
          "sha256": "31b0bf18ad8e999706ba8452331964a5b216b85129cdb8b87978b3ba1b1c7881",
          "bytes": 312
        },
        "raw_records": 19,
        "raw_metadata_bytes": 3518022
      },
      {
        "group": "earlier_clock",
        "completed": [],
        "failed": [
          "P196.Actual196AZeroEarlierClock"
        ],
        "blocked": [
          "P196.Actual196AZeroSixClockGapBound"
        ],
        "prints": 0,
        "tree": "b30cb2640b64b2b598ed0e573c8e1e98a0cf2257",
        "master": {
          "blob": "f94a7f4c0dbd49ee07d09660f75fdaf1de225b8f",
          "sha256": "5d705ca101992108239a4344997f2a66115c6476d4210ba9b817b5ab862ccb89",
          "bytes": 6913
        },
        "compact": {
          "blob": "61adf883aa17ba8c2f865729f47efdc4da55caa4",
          "sha256": "656021bf719bcd74e082bac8fb48805ad8d9d95dc836d78860b350450e980328",
          "bytes": 145425
        },
        "receipt": {
          "blob": "dd90996442014ba8f077f4bd0bdc61a8cdf4bb63",
          "sha256": "c2254a0f16471280565e4a158e98341ce0ba34ed2b1411c35534a60d9a84ef54",
          "bytes": 677576
        },
        "failed_log": {
          "blob": "47819e097f1bbbdc30e3a347b29361c7abd2cc11",
          "sha256": "7ed3641ce714b8e60f5a93ea51f0c63f43e6f951bb2b4edbae65f67df68e11c0",
          "bytes": 1565
        },
        "raw_records": 7,
        "raw_metadata_bytes": 557671
      },
      {
        "group": "finite_rows",
        "completed": [],
        "failed": [
          "P196.Actual196AZeroTagTwoFourteenInterface"
        ],
        "blocked": [
          "P196.Actual196AZeroTagTwoFourteenPhysical",
          "P196.Actual196AZeroTagTwoFourteenClock"
        ],
        "prints": 0,
        "tree": "d56cfbd78aecf5fa680b09b9efdbede51f4911c6",
        "master": {
          "blob": "600562ab6b10b74118de74e7876d5a9c24a83fa7",
          "sha256": "b14d36989ba3f0f21f30f422ccc8d22d1555fbfd785f22aa792ba51435301070",
          "bytes": 7094
        },
        "compact": {
          "blob": "9b7710bf875b3880d77606a28a9860f2f2a1fc16",
          "sha256": "68b729ecf4cbc2dd6f7b9d9c59bbf322b2e94eec3c58cec767e6e4ad667739fe",
          "bytes": 138307
        },
        "receipt": {
          "blob": "e9636f98205f40c81d184aa90d8435ddf8003af7",
          "sha256": "e6a3d2b6b5010ac3641fc079cded82db8895894e05de30beca42c862ddbe18f8",
          "bytes": 677846
        },
        "failed_log": {
          "blob": "2e01860e10804fc8cf5ae7c56bfe2251a64d96e1",
          "sha256": "0b3329572d179bfe5514b25b190ad688752e8b864c3111f7c3a4acc4b71b2d5e",
          "bytes": 1293
        },
        "raw_records": 7,
        "raw_metadata_bytes": 488862
      },
      {
        "group": "selectors",
        "completed": [],
        "failed": [
          "P196.Actual196FourteenBackwardSelector"
        ],
        "blocked": [
          "P196.Actual196ThreeElevenPredecessor"
        ],
        "prints": 0,
        "tree": "a2d1d5a23df1cda6be5d42626e15328b463130ab",
        "master": {
          "blob": "f3ccdff8c1ce014f6c5642ee8092177e8066a944",
          "sha256": "07877dffacf0f8a33e067c38ccbc6ff4b7f7661f30fa870b71ab6faff85bad13",
          "bytes": 7005
        },
        "compact": {
          "blob": "a34687bd83fef7a58a00e3bff8b3b60df4fb2a24",
          "sha256": "5fbbbf878ddeea5fca38872bdd75d6dfcf39a78c95b38f29b975c08b82cde299",
          "bytes": 141374
        },
        "receipt": {
          "blob": "3908f62fdf495173b81f065fe9b90f139935b082",
          "sha256": "62c6489650cada248837f55be64a3d39f259ca9db6708d32a3e55251b23457ac",
          "bytes": 676420
        },
        "failed_log": {
          "blob": "4701cc1bfca08e244a64c92ea9883f11b1c32618",
          "sha256": "ce72384156435c893bf04653cd3892e3450a71217c1990fbae2e0561bdde79b1",
          "bytes": 1326
        },
        "raw_records": 7,
        "raw_metadata_bytes": 530043
      }
    ]
  },
  "no_original_rerun": true
}
