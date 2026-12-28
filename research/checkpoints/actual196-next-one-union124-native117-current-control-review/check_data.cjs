"use strict";
/* Independent ordinary-text/data review. No Python, Lean, native, archive, ref,
   artifact, saved-original-log or opaque-body operation is performed. */
function checkData(input,H,helpers){
 const checks=[],files=input.files,base=input.baseline;
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const ok=(id,pass,detail=null)=>checks.push({id,pass:!!pass,...(detail===null?{}:{detail})});
 const memo=new Map(),pin=s=>{if(!memo.has(s))memo.set(s,H(s));return memo.get(s);};
 const json=n=>JSON.parse(files[n]);
 const scope=json("scope.json"),project=json("PROJECT_CLOSURE.json"),union=json("PROVIDER_UNION124.json"),prior=json("PROVIDER_UNION123.json");
 const target=scope.targets[0],module="P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction";
 const accepted="P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming";
 ok("fixed.scope",[scope.new_module_count,scope.new_endpoint_count,scope.new_native_stages,scope.old_module_count,scope.provider_union_count].join("/")==="1/4/3/124/124");
 ok("fixed.only-unaccepted-target",scope.targets.length===1&&target.module===module);
 ok("fixed.no-accepted-target",!scope.targets.some(t=>t.module===accepted));
 ok("fixed.scope.schema",scope.schema==="p196-next-one-union124-fixed-scope-v1");
 ok("fixed.project.schema",project.schema==="p196-next-one-union124-project-closure-v1");
 ok("fixed.project.counts",[project.old_module_count,project.new_module_count,project.new_endpoint_count,project.new_native_stages].join("/")==="124/1/4/3");
 ok("fixed.five-unfrozen-fields",["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null)&&scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING");
 ok("fixed.received-and-cache-ready",scope.received_task32_restoration_binding_pending===false&&scope.origin_cache_snapshot_binding_pending===false&&eq(scope.pending124_dependencies,[]));
 ok("union.prior-complete-literal",files["PROVIDER_UNION123.json"]===base["PROVIDER_UNION123.json"]);
 ok("union.complete-counts",union.provider_count===124&&union.ready_provider_count===124&&union.source_object_files===248&&union.ready_source_object_files===248&&union.providers.length===124);
 ok("union.complete-order",eq(union.order,union.providers.map(r=>r.module))&&new Set(union.order).size===124);
 ok("union.only-task32-append",eq(union.order.slice(0,123),prior.order)&&union.order[123]===accepted);
 for(let i=0;i<123;i++)ok("union.literal-prior-row."+i,eq(union.providers[i],prior.providers[i]));
 const seven=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 ok("project.124-rows",project.old_modules.length===124);
 for(let i=0;i<124;i++)ok("project.exact-seven-field-row."+i,eq(project.old_modules[i],Object.fromEntries(seven.map(k=>[k,union.providers[i][k]]))));
 ok("project.only-new-task33",eq(project.new_modules,[{module,imports:target.imports,endpoints:target.endpoints}]));
 const all=union.providers.concat([{module,imports:target.imports}]),by=Object.fromEntries(all.map(r=>[r.module,r]));
 const order=project.project_order,edges=project.project_edges,pos=Object.fromEntries(order.map((n,i)=>[n,i]));
 ok("project.125-distinct-nodes",order.length===125&&new Set(order).size===125&&eq([...order].sort(),Object.keys(by).sort()));
 ok("project.125-adjacency-keys",eq(Object.keys(edges).sort(),Object.keys(by).sort()));
 let edgeCount=0;
 for(const row of all){
  const expected=row.imports;
  ok("project.exact-direct-imports."+row.module,eq(edges[row.module],expected));
  for(const dep of edges[row.module]){if(Object.hasOwn(by,dep)){edgeCount++;ok("project.topological-edge."+row.module+"<-"+dep,pos[dep]<pos[row.module]);}else ok("project.standard-import."+row.module+"<-"+dep,project.standard_modules.includes(dep));}
 }
 ok("project.240-total-edges",edgeCount===240);
 ok("project.no-unselected-dependencies",eq(project.unselected_dependencies,[])&&project.native_reexecution_of_old===0);
 ok("project.no-selected-import-later",target.imports.every(n=>Object.hasOwn(pos,n)&&pos[n]<pos[module]));
 const local=p=>p.startsWith(input.prefix+"/")?p.slice(input.prefix.length+1):p;
 const source=files[local(target.source_path)],audit=files[local(target.audit_path)],review=JSON.parse(input.task33_genuine);
 ok("target.whole-current-source-origin",source===input.task33_source);
 ok("target.whole-original-audit-origin",audit===input.task33_audit);
 ok("target.whole-current-genuine",files[target.original_source_review.local_file]===input.task33_genuine);
 for(const role of ["source","audit"]){
  const p=pin(role==="source"?source:audit),entry=review[role],aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];
  ok("target."+role+".scope-complete-pin",["bytes","sha256","git_blob"].every(k=>p[k]===target[role+"_"+k]));
  ok("target."+role+".strict-origin-aliases",aliases.filter(k=>Object.hasOwn(review,k)).length>0&&aliases.filter(k=>Object.hasOwn(review,k)).every(k=>review[k]===target[role+"_origin_commit"])&&(!Object.hasOwn(entry,"commit")||entry.commit===target[role+"_origin_commit"]));
  ok("target."+role+".strict-entry-path-pin",entry.path===target[role+"_origin_path"]&&entry.bytes===p.bytes&&entry.sha256===p.sha256&&["git_blob","git_blob_sha1"].filter(k=>Object.hasOwn(entry,k)).length>0&&["git_blob","git_blob_sha1"].filter(k=>Object.hasOwn(entry,k)).every(k=>entry[k]===p.git_blob));
 }
 ok("target.current-source945-original-audite655",target.source_origin_commit==="945e5025f6cafffe41df2937b1894415dec7ef9a"&&target.audit_origin_commit==="e655c30867c3139a776cac8c593e91aa14cd0bb2");
 ok("target.current-review6ba9",target.original_source_review.commit==="6ba9ea65160b73493a65ce4f5419c78a00c67684"&&["bytes","sha256","git_blob"].every(k=>pin(input.task33_genuine)[k]===target.original_source_review[k]));
 ok("target.review-source-status",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.native_acceptance===false&&review.checks_failed===0&&eq(review.blockers,[]));
 ok("target.review-snapshot",review.reviewed_commit===target.source_origin_commit&&target.review_snapshot_commit===review.reviewed_commit&&eq(target.review_snapshot_files,{}));
 ok("target.review-module-endpoints",review.module===module&&eq(review.endpoints,target.endpoints)&&target.endpoints.length===4);
 const api=helpers.extractNative119(source,audit,module),inventory=json("FULL_TYPE_INVENTORY.json");
 ok("target.four-current-endpoints",eq(api.public_names,target.endpoints)&&api.example_count===4);
 for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){
  ok("target.review."+field,eq(review[field],api[field]));
  ok("target.inventory."+field,eq(inventory.modules[0][field],api[field]));
 }
 ok("target.complete-types-equal",eq(api.full_public_types,api.full_expanded_types));
 ok("target.raw-byte-lengths",eq(target.endpoints.map(n=>pin(api.raw_public_types[n]).bytes),[181,192,220,218]));
 ok("target.explicit-call-counts",eq(target.endpoints.map(n=>api.explicit_argument_counts[n]),[7,8,9,9]));
 for(const n of target.endpoints){
  ok("target.exact-imported-caller."+n,api.calls[n].endpoint===n&&eq(api.calls[n].args,api.argument_order[n]));
  ok("target.exact-caller-order."+n,eq(target.argument_order[n],api.argument_order[n])&&target.explicit_argument_counts[n]===api.explicit_argument_counts[n]);
 }
 ok("target.review.numeric-four",typeof review.explicit_imported_types==="number"&&review.explicit_imported_types===4&&target.explicit_imported_types===4);
 ok("target.imports-complete",eq([...source.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),target.imports));
 const prints=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
 ok("target.source-print-vector",eq(prints(source),target.source_axiom_commands));
 ok("target.audit-print-vector",eq(prints(audit),target.audit_axiom_commands));
 ok("target.numeric-full-inventory",inventory.new_module_count===1&&inventory.new_endpoint_count===4&&inventory.modules.length===1&&inventory.modules[0].module===module);
 const schemas=json("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
 ok("target.allowlist-exact-adapter-schema",schemas.schema==="p196-next-two-source-review-schema-allowlist-v1"&&files["source_review_contract.py"].includes('schemas["schema"] == "'+schemas.schema+'"'));
 ok("target.allowlist-standard-only",eq(schemas.allowed,["p196-independent-source-api-review-v1"])&&eq(Object.keys(schemas.per_module),[module])&&schemas.per_module[module]===review.schema);
 ok("target.allowlist-representation",schemas.representation_per_module[module]===target.source_review_representation&&target.source_review_representation==="standard-endpoint-maps-trimmed");
 ok("target.allowlist-origin-and-count",schemas.reviewed_snapshot_commit_per_module[module]===review.reviewed_commit&&schemas.explicit_imported_types_representation_per_module[module]==="exact-count");
 const plan=json("EXTRA_RECEIVED_TASK32_PLAN.json"),group=plan.groups[0],cas=json(group.case_file),desc=JSON.parse(input.descriptor),row=union.providers[123],provider=cas.providers[0];
 ok("task32.plan-ready",plan.schema==="p196-next1-received-task32-restoration-plan-v1"&&plan.status==="VERIFIED_RECEIVED_MEMBERS");
 ok("task32.exact-counts",[plan.provider_count_before,plan.provider_count_after,plan.source_object_files_before,plan.source_object_files_added,plan.source_object_files_after].join("/")==="123/124/246/2/248");
 ok("task32.single-case-provider",plan.groups.length===1&&eq(plan.module_order,[accepted])&&group.case_id==="run-52250630316"&&cas.providers.length===1&&provider.module===accepted);
 for(const [label,name,p] of [["base","PROVIDER_UNION123.json",plan.base_union_pin],["complete","PROVIDER_UNION124.json",plan.complete_union_pin],["validator","validate_received_originals.py",plan.validator_pin],["case",group.case_file,group.case_pin]])ok("task32."+label+".complete-pin",eq(pin(files[name]),p));
 ok("task32.validator-literal",files["validate_received_originals.py"]===base["validate_received_originals.py"]&&pin(files["validate_received_originals.py"]).bytes===14690);
 ok("task32.caps-exact",eq(plan.limits,{max_object_bytes:8388608,max_metadata_bytes:1048576,max_total_bytes:16777216}));
 ok("task32.preparation-no-process-or-intake",["original_endpoint_requests","accepted_proof_replays","native_processes","canonical_keys_created","trace_files_created","ref_mutations"].every(k=>plan[k]===0)&&plan.production_intake_performed_by_this_preparation===false);
 ok("task32.descriptor-pin",["bytes","sha256","git_blob"].every(k=>pin(input.descriptor)[k]===group.descriptor_origin[k])&&eq(scope.received_task32_descriptor,group.descriptor_origin)&&eq(row.descriptor_origin,group.descriptor_origin));
 ok("task32.descriptor-ready",desc.schema==="p196-verified-original-modules-receiving-v2"&&desc.status==="VERIFIED");
 for(const k of ["case_id","purpose","original","original_partition"])ok("task32.descriptor-case."+k,eq(desc[k],cas[k])&&eq(group[k],cas[k]));
 ok("task32.descriptor-source-packet",desc.original_source_packet_commit===cas.original_source_packet_commit&&cas.original_source_packet_commit==="100db472c581e41edc1a23532cfb64fbcde7970c");
 ok("task32.descriptor-original-one-request",desc.received_original_requests===1&&desc.accepted_proof_processes===0&&desc.native_processes===0&&desc.ref_mutations===0);
 ok("task32.descriptor-members-receipts",desc.selected_member_count===10&&group.selected_member_count===10&&cas.selected_member_count===10&&desc.original_stage_receipts===3);
 ok("task32.descriptor-historical-context",desc.historical_context_provider_count===123&&group.historical_context_provider_count===123&&cas.original_old_module_count===123&&eq(desc.expected_old_objects,cas.expected_old_objects));
 ok("task32.descriptor-accepted-records",eq(desc.accepted_records,[provider.accepted_record])&&eq(desc.full_public_types,{[accepted]:provider.full_type})&&eq(desc.canonical_keys,{[accepted]:null}));
 ok("task32.descriptor-carrier",eq(desc.carrier,group.carrier)&&group.carrier.commit==="7e9cd5ccf3dc3ff3a29f9239d4062c57a66a70bb"&&group.carrier.tree==="0efa904245268e7b65a3569e95436ed8d95b6586");
 ok("task32.descriptor-receiver",eq(desc.receiver,group.receiver_identity)&&desc.receiver.reviewed_source_commit==="eac327f582057008697fae421763e798745e72f1");
 ok("task32.descriptor-case-origin",eq(desc.case_origin,group.case_origin)&&group.case_origin.commit===group.carrier.commit&&["bytes","sha256","git_blob"].every(k=>group.case_origin[k]===group.case_pin[k]));
 ok("task32.import-only-row",row.restoration==="received_task32"&&row.accepted_key===null&&row.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&row.accepted_proof_replay_allowed===false);
 const pair=o=>({bytes:o.bytes,sha256:o.sha256});
 for(const role of ["source","object"]){
  ok("task32.descriptor-union."+role,eq(desc.providers[accepted][role],pair(row[role]))&&eq(pair(provider[role]),pair(row[role])));
  ok("task32.carrier-role."+role,group.carrier.members[accepted+"/"+role].git_blob===row[role].git_blob&&eq(pair(group.carrier.members[accepted+"/"+role]),pair(row[role])));
 }
 ok("task32.object-actual-identity",row.object.bytes===1272328&&row.object.sha256==="22682eb6196f3795741e08105ecae81860281810eeb8bc5dd23dd83e5dc034bb"&&row.object.git_blob==="2a0833e0aa3b2502356efbc4e7fd216f15bbe18a");
 ok("task32.original-source-authority",row.source.original_source_authority.commit==="eb30f5992743926c18bac411658fece69b598a22"&&row.source.received_commit===group.carrier.commit&&row.object.commit===group.carrier.commit);
 ok("task32.original-partition",eq(cas.original_partition,{accepted:[accepted],failed:[module],incomplete_unaccepted:[],unattempted:[]}));
 ok("task32.original-identity",cas.original.run_id===52250630316&&cas.original.job_id===161580831138&&cas.original.run_attempt===1&&cas.original.head==="3f4971c46d21b8cf03f12e12a305b7d13290c2de");
 const context=JSON.parse(input.members.dependency_context),record=JSON.parse(input.members[accepted+"/accepted_record"]),identity=JSON.parse(input.members.run_identity);
 ok("task32.whole-original-context-pin",pin(input.members.dependency_context).sha256===cas.dependency_context_sha256&&desc.dependency_context_sha256===cas.dependency_context_sha256);
 ok("task32.original-context-counts",context.old_module_count===123&&context.provider_union_count===123&&context.source_object_files===246&&Object.keys(context.dependencies).length===123);
 ok("task32.original-context-union-pin",context.provider_union_sha256===pin(files["PROVIDER_UNION123.json"]).sha256);
 for(const p of prior.providers){
  const entry=context.dependencies[p.module];
  ok("task32.original-context-pair."+p.module,!!entry&&eq(pair(entry.source),pair(p.source))&&eq(pair(entry.object),pair(p.object)));
  ok("task32.original-old-object."+p.module,eq(cas.expected_old_objects[p.module],pair(p.object)));
 }
 ok("task32.accepted-record-whole",eq(record,provider.accepted_record)&&record.status==="STANDALONE_ACCEPTED_MODULE"&&eq(record.endpoints,provider.endpoints)&&record.explicit_imported_types===1);
 ok("task32.accepted-record-object-source",eq(record.object,pair(row.object))&&record.source_bytes===row.source.bytes&&record.source_sha256===row.source.sha256&&record.original_source_packet_commit===cas.original_source_packet_commit);
 ok("task32.accepted-axioms-no-sorry",Object.values(record.observed_axioms).every(a=>a.every(n=>["propext","Classical.choice","Quot.sound"].includes(n))));
 ok("task32.original-run-identity",identity.github_run_id===String(cas.original.run_id)&&identity.github_run_attempt==="1"&&identity.source_commit===cas.original.head&&identity.full_cohort_acceptance_present===false);
 for(const role of ["compile","replay","audit"]){
  const origin=group.carrier.members[accepted+"/"+role+"_receipt"],raw=input.members[accepted+"/"+role+"_receipt"],receipt=JSON.parse(raw),saved=provider.saved_stage_records.find(r=>r.kind===role);
  ok("task32."+role+".whole-receipt-pin",["bytes","sha256","git_blob"].every(k=>pin(raw)[k]===origin[k]));
  ok("task32."+role+".accepted-receipt-authority",record.stage_receipts.some(r=>r.name==="01-"+role&&r.status==="PASS"&&r.sha256===origin.sha256));
  ok("task32."+role+".pass",receipt.status==="PASS"&&receipt.module===accepted);
  ok("task32."+role+".saved-record-exact",saved!==undefined&&eq(receipt,saved));
  ok("task32."+role+".same-object-after",eq(receipt.object_hashes_after[accepted],pair(row.object)));
  ok("task32."+role+".same-object-before",role==="compile"?receipt.object_hashes_before[accepted]===null:eq(receipt.object_hashes_before[accepted],pair(row.object)));
  ok("task32."+role+".unchanged-source",receipt.source_hashes_before[accepted]===row.source.sha256&&receipt.source_hashes_after[accepted]===row.source.sha256);
  ok("task32."+role+".strict-receipt",receipt.returncode===0&&receipt.failure===null&&receipt.warning_seen===false&&receipt.timed_out===false&&receipt.interrupted===false&&receipt.address_space_limit_bytes===8589934592&&receipt.cpu_affinity.length===1);
  ok("task32."+role+".context-pin",receipt.dependency_context_sha256===cas.dependency_context_sha256);
  if(role!=="replay")ok("task32."+role+".strict-flags",["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"].every(flag=>receipt.command.includes(flag)));
  else ok("task32.replay.official-checker",receipt.command[0].endsWith("/lean4checker")&&receipt.command.includes(accepted));

 }
 for(const dep of provider.imports){
  const p=prior.providers.find(r=>r.module===dep);
  ok("task32.direct-dependency."+dep,!!p&&eq(provider.direct_dependency_pins[dep],{source:pair(p.source),object:pair(p.object)}));
 }
 const names=Object.keys(group.carrier.members),total=names.reduce((a,k)=>a+group.carrier.members[k].bytes,0)+group.descriptor_origin.bytes;
 ok("task32.exact-ten-roles",names.length===10&&eq(names.filter(k=>k.includes("/")).map(k=>k.slice(k.lastIndexOf("/")+1)).sort(),["accepted_record","audit","audit_receipt","compile_receipt","object","replay_receipt","source"].sort()));
 ok("task32.measured-total",total===plan.measured_selected_and_descriptor_bytes&&total===1613311&&total<=plan.limits.max_total_bytes&&row.object.bytes===plan.measured_largest_object_bytes);
 const carrierLeaves=Object.fromEntries(input.carrierLeaves.map(x=>[x.path,x]));
 for(const [role,o] of Object.entries(group.carrier.members)){
  const relative=o.path.replace("research/checkpoints/serotine95-received-task32-original/",""),leaf=carrierLeaves[relative];
  ok("task32.actual-carrier-leaf."+role,leaf&&leaf.sha===o.git_blob&&leaf.size===o.bytes&&leaf.mode==="100644"&&leaf.type==="blob");
  if(!role.endsWith("/object"))ok("task32.ordinary-member-body."+role,typeof input.members[role]==="string"&&["bytes","sha256","git_blob"].every(k=>pin(input.members[role])[k]===o[k]));
 }
 ok("task32.no-opaque-body-input",!Object.hasOwn(input.members,accepted+"/object"));
 return {schema:"p196-native117-one-target-data-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,failures:checks.filter(x=>!x.pass)};
}
module.exports={checkData};
