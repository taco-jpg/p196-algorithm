function checkHalfCycleConcrete(x){
 const out=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(n,v)=>out.push({name:n,pass:!!v}),c=x.caller,p=x.plan,cp=x.copy_plan,cfg=x.config,ps=x.pins;
 add("one ordered current target",eq(c.target_order,[x.record.module])&&eq(Object.keys(c.targets),[x.record.module]));
 add("one current imported audit",c.targets[x.record.module].endpoints.length===1&&eq(c.targets[x.record.module].endpoints,x.record.endpoints));
 add("438 exact accepted module records remain literal",eq(c.modules,x.baseline_caller.modules));
 add("1056 accepted file rows remain literal",Object.keys(x.metadata.accepted_files).every(k=>eq(c.files[k],x.metadata.accepted_files[k])));
 add("1057 exact flat staged records",eq(c.files,x.metadata.files)&&Object.keys(c.files).length===1057&&Object.values(c.files).every(v=>eq(Object.keys(v).sort(),["bytes","sha256"])));
 add("143 exact accepted dependencies",eq(c.target_reachable_project_dependencies,x.metadata.accepted_project_dependencies)&&c.target_reachable_project_dependency_count===143);
 add("both pending Minimal2 sources excluded",!c.target_order.includes("P196.N228LapRotation.Core")&&!c.target_order.includes("P196.UniformSixRelaxationProbe.Query22LapSeamTransport")&&!c.target_reachable_project_dependencies.includes("P196.N228LapRotation.Core")&&!c.target_reachable_project_dependencies.includes("P196.UniformSixRelaxationProbe.Query22LapSeamTransport"));
 add("all11919 old public values literal",Object.keys(x.baseline_caller.public_files).length===11919&&Object.keys(x.baseline_caller.public_files).every(k=>eq(c.public_files[k],x.baseline_caller.public_files[k])));
 add("all53 current public aliases exact two-field",x.public_additions.length===53&&x.public_additions.every(r=>eq(c.public_files[r.path],{sha256:r.sha256,bytes:r.bytes})));
 add("all41 original hosted groups literal",c.accepted_after322_groups.length===41&&eq(c.accepted_after322_groups,x.baseline_caller.accepted_after322_groups)&&eq(cp.accepted_after322_groups,x.baseline_copy.accepted_after322_groups));
 add("all prior Minimal2 caller preparation literal",eq(c.query22_generic76_source02_pilot_preparation,x.baseline_caller.query22_generic76_source02_pilot_preparation));
 add("same exact admitted438 content",c.accepted_context.blob===x.baseline_caller.accepted_context.blob&&c.accepted_context.sha256===x.baseline_caller.accepted_context.sha256&&c.accepted_context.bytes===x.baseline_caller.accepted_context.bytes);
 add("same exact native receipt parent",c.parent_commit===cfg.parent&&p.parent===cfg.parent&&cfg.parent==="20642b0dde3b3d90b5704ec5759492fd39f39977");
 for(const [role,pin]of Object.entries(x.controls)){add("current control strict alias "+role,eq(c.public_files[pin.path],{sha256:pin.sha256,bytes:pin.bytes})&&eq(p.controls[role],pin));}
 for(const k of ["PLAN","PLAN_DELTA","COPY_PLAN","COPY_PLAN_DELTA","DUAL_PLAN","DUAL_PLAN_DELTA","ADJACENT_PLAN","ADJACENT_PLAN_DELTA","SOURCE_RECORDS","INVENTORY","TARGET_SPEC","STAGED_FILES","IMPORT_CLOSURE","CHECKOUT","CHECKOUT_DELTA"]){const pin=ps[k];add("current metadata strict alias "+k,eq(c.public_files[pin.path],{sha256:pin.sha256,bytes:pin.bytes}));}
 for(const pin of [x.record.source,x.record.audit,cfg.selected_context,cfg.canonical_context,cfg.root_admission,cfg.source_peer])add("current source/context strict alias "+pin.path,eq(c.public_files[pin.path],{sha256:pin.sha256,bytes:pin.bytes}));
 add("controller/restoration/publication operands",c.controller_sha256===ps.PROGRAM_gate.sha256&&eq(c.restoration_helper,ps.PROGRAM_wrapper)&&eq(c.publication_helper,ps.PROGRAM_publication_helper));
 add("copy-plan exact current target",eq(cp.native_targets,c.target_order)&&cp.counts.targets===1&&cp.counts.audits===1&&cp.counts.staged_files===1057&&cp.new_accepted_groups===0);
 for(const [name,plan,link,old]of [["dual",x.dual_plan,c.selected_hosted_dual_copy,x.baseline_caller.selected_hosted_dual_copy],["adjacent",x.adjacent_plan,c.selected_hosted_adjacent_copy,x.baseline_caller.selected_hosted_adjacent_copy]]){
 add(name+" exact current plan/helper",eq(link.plan,ps[name==="dual"?"DUAL_PLAN":"ADJACENT_PLAN"])&&eq(plan.helper,link.helper));
 add(name+" current guard",plan.native_guard===cfg.guard&&plan.copy_operation_id===cfg[name==="dual"?"copy_operation_id":"adjacent_copy_operation_id"]);
 add(name+" historical projection literal",eq(plan.projection,old.projection)&&eq(link.projection,old.projection));
 add(name+" outer438 authority",eq(plan.outer_context,c.accepted_context)&&eq(link.outer_context,c.accepted_context));
 }
 add("current PLAN exact1/1 and unchanged hard limits",p.counts.targets===1&&p.counts.audits===1&&p.publication.emitted_selected_count===1&&p.publication.exact_frozen_target_cap===1&&p.publication.exact_endpoint_audits===1&&["cpu_seconds","wall_seconds","address_space_bytes","threads","object_limit_bytes","default_metadata_limit","exact_caller_limit"].every(k=>p.limits[k]===x.baseline_plan.limits[k]));
 add("no dependency compile/replay or main mutation",c.dependency_compilation_permitted===false&&c.dependency_replay_repeated===false&&c.main_mutation_permitted===false);
 add("envelope current caller full identity",["blob","sha256","bytes"].every(k=>x.envelope.source_pins[k]===ps.CALLER[k])&&x.envelope.source_pins.file==="source_pins.json");
 add("envelope exact current helper and order",eq(x.envelope.target_order,c.target_order)&&x.envelope.endpoint_audit_count===1&&x.envelope.inventory_blob===ps.INVENTORY.blob&&["blob","sha256","bytes"].every(k=>x.envelope.publication_helper[k]===ps.PROGRAM_publication_helper[k]));
 add("acyclic caller/envelope binding",!Object.hasOwn(c.public_files,ps.CALLER.path)&&!Object.hasOwn(c.public_files,ps.ENVELOPE.path));
 const expected=[...new Set([...Object.keys(c.public_files),...x.manifest_recipe.extra_exact_paths].map(p=>"/"+p).concat([x.manifest_recipe.report_glob]))].sort().join("\n")+"\n";
 add("exact11977-pattern manifest completeness",expected===x.manifest_text&&expected.split("\n").length-1===11977&&x.manifest_recipe.pattern_count===11977);
 add("bounded manifest and caller",ps.MANIFEST.bytes<=2097152&&ps.CALLER.bytes<=33554432&&ps.CALLER.bytes===11530946);
 add("single fresh report glob",x.manifest_recipe.report_glob==="/"+cfg.report_prefix+"/**"&&x.manifest_text.split("\n").filter(l=>l.includes("*")).length===1);
 const indent=t=>t.trimEnd().split("\n").map(l=>"          "+l).join("\n")+"\n";
 add("whole current checkout embedded literally",x.workflow.includes(indent(x.checkout)));
 add("whole current preflight embedded literally",x.workflow.includes(indent(x.preflight)));
 add("workflow exact caller/envelope/manifest hashes",[ps.CALLER.sha256,ps.ENVELOPE.sha256,ps.MANIFEST.sha256,ps.CHECKOUT.sha256,ps.PROGRAM_report.sha256,ps.PROGRAM_publisher.sha256,ps.DELTA_gate.sha256].every(h=>x.workflow.includes(h)));
 add("workflow exact gate delta case-sensitive path",x.workflow.includes('root/"deltas/gate.json"'));
 add("fixed depth44 and43 unchanged actual ancestors",p.checkout.fetch_depth===44&&p.checkout.expected_existing_ancestors.length===43&&eq(p.checkout.expected_existing_ancestors,x.baseline_plan.checkout.expected_existing_ancestors));
 add("fresh branch/guard and preserved cleanup",x.workflow.includes(cfg.branch)&&x.preflight.includes(cfg.guard)&&x.workflow.includes("cancel-in-progress: false")&&x.workflow.includes("Remove checkout credentials")&&x.workflow.includes("if: always()"));
 add("three original slots remain unauthorized",x.native_calls===0&&x.original_calls===0&&x.ref_calls===0&&x.consumer_calls===0);
 return{schema:"p196.halfcycle-concrete-author-checks.v1",status:out.every(r=>r.pass)?"PASS":"FAIL",count:out.length,passed:out.filter(r=>r.pass).length,failed:out.filter(r=>!r.pass),checks:out,prior_results_reused:{program_author94:true,root_program74:true,source_peer130:true,whole_caller_delta107:true,old_proof_or_consumer_replay:false}};
}
