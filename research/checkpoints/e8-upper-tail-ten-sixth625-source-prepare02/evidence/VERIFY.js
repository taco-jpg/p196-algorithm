(function verifyUpperTailSource02Preparation(I,H,G){
const rows=[];function ok(id,p,detail=null){rows.push({id,pass:!!p,detail});}
const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
const b=I.blobs;function text(pin){const x=b[pin.git_blob];if(!x)throw Error("Missing ordinary "+pin.git_blob);return x.text;}
function json(pin){return JSON.parse(text(pin));}
function pinCheck(id,p){const x=b[p.git_blob];ok(id+".present",!!x);if(x)ok(id+".full_identity",same(G.textPin(x.text),p));}
function undo(s,g){for(const p of g.positions.map((p,i)=>p+i*(g.after.length-g.before.length)).reverse()){if(s.slice(p,p+g.after.length)!==g.after)throw Error("Inverse "+g.label);s=s.slice(0,p)+g.before+s.slice(p+g.after.length);}return s;}
const D=I.derivation,R=I.current,A=I.api,S=I.source_api,P=I.source_packet,Q=I.peer,C=I.peer_checks;
for(const [k,p]of Object.entries(I.selected_pins))pinCheck("selected."+k,p);
for(const [k,v]of Object.entries(R.artifacts))ok("artifact."+k,same(G.textPin(v.text),v.pin));
const util=eval(I.utilities)(H,G),again=eval(I.generator)(D,H,G,eval(I.utilities));
for(const k of Object.keys(R.artifacts))ok("full_derivation."+k,again.artifacts[k].text===R.artifacts[k].text);
ok("full_inverse_metadata",same(again.inverse,R.inverse));
let drv=R.artifacts.driver.text;
const changes=R.inverse.driver.global_regions.map((x,i,a)=>({...x,p:x.start+a.filter(y=>y.start<x.start).reduce((n,y)=>n+y.after.length-y.before.length,0)}));
for(const x of changes.sort((a,b)=>b.p-a.p)){ok("global_after."+x.name,drv.slice(x.p,x.p+x.after.length)===x.after);drv=drv.slice(0,x.p)+x.before+drv.slice(x.p+x.after.length);}
drv=undo(drv,R.inverse.driver.source_guard_group);for(const g of R.inverse.driver.namespace_groups.slice().reverse())drv=undo(drv,g);
ok("whole_driver_inverse",drv===D.baseline.driver);
let wf=undo(R.artifacts.workflow.text,R.inverse.workflow.plan_digest_group);for(const g of R.inverse.workflow.namespace_groups.slice().reverse())wf=undo(wf,g);
ok("whole_workflow_inverse",wf===D.baseline.workflow);
for(const [name,x]of Object.entries(R.inverse.json)){let cur=JSON.parse(R.artifacts[name].text);for(const z of x.groups){ok("json_current."+name+"."+z.key,z.after_exists?(z.key in cur&&same(cur[z.key],z.after)):!(z.key in cur));if(z.before_exists)cur[z.key]=z.before;else delete cur[z.key];}const old={proof_plan:D.baseline.plan,outer:D.baseline.outer,static:D.baseline.static,descriptor:D.baseline.descriptor}[name];ok("whole_json_inverse."+name,same(cur,old));}
ok("42_definitions",R.functionDeltas.length===42);
for(const f of R.functionDeltas){ok("header."+f.name,f.before.header===f.after.header&&f.before.name===f.after.name);ok("before_span."+f.name,D.baseline.driver.slice(f.before.start,f.before.end)===f.before.text);ok("after_span."+f.name,R.artifacts.driver.text.slice(f.after.start,f.after.end)===f.after.text);ok("before_pin."+f.name,same(G.textPin(f.before.text),f.before.pin));ok("after_pin."+f.name,same(G.textPin(f.after.text),f.after.pin));if(f.whole_body_unchanged)ok("unchanged_body."+f.name,f.before.text===f.after.text);}
ok("40_complete_functions_unchanged",R.functionDeltas.filter(x=>x.whole_body_unchanged).length===40);
ok("two_disclosed_function_deltas",same(R.inverse.changed_complete_functions,["common","validate_primitive_plan"]));
ok("admission_ancestry_guard_identical",R.artifacts.guard.text.includes(A.source_schema_adapter.unchanged_admission_ancestry_text));
for(const h of A.unchanged_helpers)ok("helper_full_body."+h.pin.git_blob,same(G.textPin(h.text),h.pin));
const oldg=util.globals(D.baseline.driver),newg=util.globals(R.artifacts.driver.text);
for(const k of ["BASE","BASE_TREE","SOURCE","SOURCE_TREE","SOURCE_PLAN_PATH","SOURCE_PLAN_SHA","SOURCE_PLAN_BYTES","BUNDLE_SHA","BUNDLE_BYTES","B00","UTILITY","LEGACY","PARTITION_TRANSPORT","BASE_HELPER","INTAKE_PLAN_SHA","INTAKE_STATUS","LIMITS","PARENT","BASE_ZIP","DELTA_ZIP","RESULT_ZIP","BASE_MANIFEST","DELTA_MANIFEST","MASTER","GATE_MANIFEST","NATIVE_CONTEXT","SOURCE_BINDING","ORIGINAL_INTAKE","ACCEPTED","NEW_GATE","RESULT_INTAKE","NEW_GATE_PATH","RESULT_INTAKE_PATH","TOOLS_TREE","CATALOG_SHA","VERIFY_SHA","INPUT_VALIDATOR_PATH","INPUT_VALIDATOR_SHA","INPUT_PROFILE","INPUT_PLAN_VALUE","EXPECTED_BASE620","EXPECTED_SCALAR618","ORIGINAL_RUNTIME","ORIGINAL_NATIVE_LIMITS","NATIVE_RESULT_INTAKE"]){ok("unchanged_runtime_constant."+k,same(oldg[k].value,newg[k].value));}
const source=text(D.pins.source),target=R.descriptor.targets[0],mod=D.names.module;
ok("exact_source",same(G.textPin(source),D.pins.source));
ok("source_single_direct_import",same([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"]));
ok("source_options",same([...source.matchAll(/^set_option .+$/gm)].map(x=>x[0]),target.options));
ok("source_raw_token_gate",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(source));
ok("one_target_two_endpoints",same(R.plan.target_order,[mod])&&target.endpoints.length===2&&same(R.plan.target_counts,{modules:1,restoration_modules:0,new_proof_modules:1,literal_data_modules:0,printed_endpoints:2,restored_endpoints:0,new_endpoints:2}));
ok("source_packet_schema",P.schema==="p196.e8-upper-tail-source02-preparation-source-binding.v1"&&P.status==="EXACT_ROOT_ADOPTED_SOURCE_REPAIR_UNCOMPILED");
ok("source_record",same(P.selected_source,S.source)&&same(S.source,Q.current)&&same(Q.current,D.pins.source));
ok("source_api_schema",S.schema==="p196.e8-upper-tail-ten-source02-complete-preparation-api.v1"&&S.status==="COMPLETE_EXACT_TEXT_INTERFACES_SOURCE_ONLY_UNCOMPILED");
ok("source_api_dimensions",S.own_declarations.length===9&&S.supplier_declarations.length===93&&S.private_aliases.length===25&&S.complete_supplier_files.length===16);
ok("peer_schema_and_status",Q.schema==="p196.e8.upper-tail-source02-genuine-source-peer.v1"&&Q.status==="GENUINE_PASS_SOURCE_API_PHYSICAL_CUSTODY_UNCOMPILED");
ok("peer_closed_no_correction",Q.summary.independent_passed===319&&Q.summary.failed===0&&Q.summary.source_corrections_requested===0);
ok("capsule_schema_and_status",C.schema==="p196.e8-upper-tail-source02-exact-review-evidence-capsule.v1"&&C.status==="EXACT_319_REPAIR_CHECKS_AND_ROOT_ADOPTION_SOURCE_ONLY_UNCOMPILED"&&C.independent_checks===319&&C.prior_checks_reused_not_recounted===3319);
const docs={},pins={};for(const [k,x]of Object.entries(C.documents)){ok("capsule.full_identity."+k,same(G.textPin(x.text),x.pin));docs[k]=JSON.parse(x.text);pins[k]=x.pin;}
ok("capsule_exact_roles",same(Object.keys(docs).sort(),["root_packet","repair_api","inverse","adoption","core_checks","API_checks","physical_checks","old_api","old_peer","peer_manifest","peer_handoff","failure"].sort()));
ok("capsule_pins",same(C.source,D.pins.source)&&same(C.peer,D.pins.peer)&&same(P.review_evidence,D.pins.peer_checks)&&same(P.current_source_peer,D.pins.peer));
for(const [k,n]of Object.entries({core_checks:128,API_checks:104,physical_checks:87})){
const x=docs[k];ok("repair_count."+k,x.summary.passed===n&&x.summary.failed===0&&x.checks.length===n&&same(Q.evidence[k],pins[k]));
for(let i=0;i<x.checks.length;i++)ok("retained_repair_check."+k+"."+i,x.checks[i].pass===true);
}
for(const k of ["source_edits","compiler","kernel_replay","original_requests","ownlog_requests","opaque_GET","LOCAL_GET","refs","runtime"])ok("peer_zero."+k,Number.isInteger(Q.actions[k])&&Q.actions[k]===0);
const pubs=S.own_declarations.filter(x=>x.kind==="theorem"&&!x.private);
ok("public_headers_exact",same(Q.exact_public_headers,pubs.map(x=>({name:x.name,header:x.header.slice(0,-2)}))));
ok("public_endpoint_names",same(S.public_endpoint_names,target.endpoints)&&same(P.public_endpoints,target.endpoints));
for(const d of S.own_declarations){ok("own_body."+d.name,source.split(d.text).length-1===1);ok("own_header."+d.name,source.split(d.header).length-1===1);ok("own_span."+d.name,source.slice(d.start_utf16,d.end_utf16)===d.text);ok("own_header_span."+d.name,source.slice(d.header_start_utf16,d.header_end_utf16)===d.header&&d.header_end_utf16<=d.end_utf16);ok("own_body_pin."+d.name,same(G.textPin(d.text),d.complete_body_computed_pin));}
for(const t of target.intended_types){ok("target_type."+t.name,source.split(t.source_header).length-1===1&&t.statement===t.source_header.replace(/\s*:=\s*$/,""));ok("target_type_pin."+t.name,same(G.textPin(t.statement),t.statement_pin));ok("target_type_end."+t.name,source.slice(t.start_utf16,t.type_end_utf16)===t.statement);}
const ra=docs.repair_api,adopt=docs.adoption,rp=docs.root_packet;
ok("current_root_API",same(Q.API,pins.repair_api)&&same(ra.source,D.pins.source)&&ra.status==="SOURCE_ONLY_UNCOMPILED"&&ra.declarations.length===7&&ra.public_endpoints_unchanged===2&&ra.new_private_helper===1&&ra.old_private_proofs_unchanged===4&&ra.accepted105_unchanged===true);
ok("repair_inverse_bound",same(Q.inverse,pins.inverse)&&same(ra.inverse,pins.inverse)&&same(docs.inverse.current,D.pins.source)&&docs.inverse.forward_and_reverse_exact===true);
ok("root_packet_bound",rp.schema==="p196.e8.upper-tail-memory-repair-source02.packet.v1"&&same(rp.source,D.pins.source)&&same(rp.API,pins.repair_api)&&same(rp.inverse,pins.inverse)&&same(P.root_source_packet,pins.root_packet));
ok("root_adoption",adopt.schema==="p196.e8.upper-tail-memory-repair-root-adoption.v1"&&adopt.status==="SOURCE_PEER_AND_PHYSICAL_CUSTODY_ADOPTED_UNCOMPILED"&&same(adopt.source,D.pins.source)&&same(adopt.report,D.pins.peer)&&same(adopt.peer,pins.peer_handoff)&&same(adopt.subject,Q.candidate)&&adopt.independent_peer_passed===319&&adopt.root_binding_passed===13&&adopt.checks.length===13&&adopt.checks.every(x=>x.pass===true)&&adopt.new_kernel_credit===0);
ok("adoption_packet_capsule_crosslinks",same(P.root_adoption,pins.adoption)&&same(P.root_repair_API,pins.repair_api)&&same(P.inverse,pins.inverse)&&same(P.source_candidate,Q.candidate)&&same(P.source_peer_handoff,pins.peer_handoff)&&same(P.source_peer_manifest,pins.peer_manifest)&&same(P.source_peer_custody,D.pins.peer_custody));
ok("root_source_status",Q.native_result===null&&Q.accepted_theorem_credit===0&&Q.performance_measured===false&&ra.actual_compilation===null&&ra.actual_replay===null&&ra.actual_axiom_audit===null&&adopt.qualifications.source_compiled===false&&adopt.qualifications.performance_measured===false);
ok("same_failure_no_localization",same(P.original_failure,Q.original_failure)&&same(Q.original_failure,pins.failure)&&P.OOM_location===null&&P.performance_measured===false);
for(const k of ["complete_supplier_files","supplier_declarations","private_aliases"])ok("inherited_API_exact."+k,same(S[k],docs.old_api[k]));
ok("two_macros_unchanged",same(S.own_declarations.filter(x=>x.kind==="macro"),docs.old_api.own_declarations.filter(x=>x.kind==="macro")));
for(const d of ra.declarations){const x=S.own_declarations.find(x=>x.name===d.name);ok("current_root_declaration."+d.name,!!x&&x.text===d.full&&x.header===d.header+":="&&x.start_utf16===d.start&&x.end_utf16===d.end);}
ok("prior_math_qualified",docs.old_peer.check_count===3319&&docs.old_peer.failed_check_count===0&&same(docs.old_peer.source,docs.old_api.source)&&same(Q.prior_source_genuine,pins.old_peer)&&same(Q.baseline,docs.old_api.source)&&same(ra.baseline,docs.old_api.source));
ok("source_repair_API_authority",same(S.source02_repair.root_API,pins.repair_api)&&same(S.source02_repair.current_peer,D.pins.peer)&&same(S.source02_repair.root_adoption,pins.adoption));
ok("peer_custody",I.author_custody.schema==="p196.e8.upper-tail-source02-peer-custody.v1"&&I.author_custody.status==="GENUINE_FULL_ORDINARY_CUSTODY_PASS_UNCOMPILED"&&same(I.author_custody.report,D.pins.peer)&&same(I.author_custody.subject,Q.candidate)&&I.author_custody.independent_checks===319&&I.author_custody.failed===0&&I.author_custody.compiled===false&&same(I.author_custody.manifest,pins.peer_manifest));
ok("peer_final_custody_bound",same(R.descriptor.source_author_custody,D.pins.peer_custody)&&same(R.descriptor.source_peer_final_custody_locator,D.pins.peer_custody)&&same(R.descriptor.source_peer_manifest,D.pins.peer_manifest));
for(const k of ["source_packet","source_api","source_dependencies"])ok("descriptor_current."+k,same(R.descriptor[k],D.pins[k]));
ok("descriptor_current_peer",same(R.descriptor.current_source_review,D.pins.peer)&&same(R.descriptor.current_source_checks,D.pins.peer_checks));
const ev=eval(I.evidence_generator)(I.evidence_inputs,H,G);for(const [k,x]of Object.entries(ev.artifacts))ok("source_evidence_full_reproduction."+k,same(x.pin,D.pins[k==="source_checks"?"peer_checks":k])&&x.text===text(x.pin));
const dep=I.dependencies,req=I.required105,accepted=I.actual_map,ad=I.admission,sixth="P196.NeutralNineCap.EightBulkPhaseNineSixthProfile";
ok("actual625_count",Object.keys(accepted).length===625&&I.actual_receipt.pairs===625);
ok("required105_count",Object.keys(req.records).length===105&&req.count===105&&req.target===mod);
ok("input_identity_unchanged",same(R.outer.accepted_input,D.baseline.outer.accepted_input)&&same(R.plan.native_input,R.outer.accepted_input));
ok("input_admission_identity",ad.status==="ACCEPTED_EXACT_ACTUAL625_INPUT_EXTENDING_ACTUAL_CARRY624_WITH_PREVIOUSLY_ACCEPTED_SIXTH03"&&ad.actual_input.pairs===625);
ok("all624_parent_records_preserved",ad.parent.all624_complete_records_unchanged===true);
ok("accepted_sixth_exact_record",same(accepted[sixth],ad.added.exact_record));
const positions=new Map(req.ordered_required_modules.map((x,i)=>[x,i]));ok("dependency_order_unique",positions.size===105&&req.ordered_required_modules.length===105);
for(const [m,v]of Object.entries(req.records)){ok("actual_record."+m,same(v,accepted[m]));ok("record_order."+m,v.imports.every(x=>!x.startsWith("P196.")||(positions.has(x)&&positions.get(x)<positions.get(m))));}
ok("source_logical_order",same(dep.full_logical_order,req.ordered_required_modules.concat(mod)));
for(const [m,v]of Object.entries(dep.complete_accepted_base_records))ok("source_base_record."+m,same(v,accepted[m]));
ok("no_pending_or_union",dep.pending_provider_count===0&&req.pending_external_source_dependencies.length===0&&req.input_union===false&&req.canonical_map_created===false);
const texts=new Map([[mod,source]]);
for(const x of S.complete_supplier_files){const t=text(x.pin);texts.set(x.module,t);ok("provider_identity."+x.module,same(G.textPin(t),x.pin)&&accepted[x.module].source_sha256===x.pin.sha256);}
for(const x of S.supplier_declarations){const t=texts.get(x.module);ok("supplier_body."+x.module+"."+x.name,t.split(x.text).length-1===1);ok("supplier_header."+x.module+"."+x.name,t.split(x.header).length-1===1);ok("supplier_coordinates."+x.module+"."+x.name,t.slice(x.start_utf16,x.end_utf16)===x.text);}
for(const x of S.private_aliases){const ds=S.supplier_declarations.filter(y=>y.module===x.supplier_module&&y.name===x.supplier_declaration&&same(y.complete_body_computed_pin,x.supplier_body_computed_pin));const ms=S.own_declarations.concat(S.supplier_declarations).filter(y=>y.kind==="macro"&&y.name===x.alias&&same(y.complete_body_computed_pin,x.complete_alias_computed_pin));ok("private_supplier."+x.alias,ds.length===1&&ds[0].private&&same(ds[0].source,x.supplier_source));ok("private_macro."+x.alias,ms.length===1&&texts.get(x.defining_module).split(ms[0].text).length-1===1&&same([...ms[0].text.matchAll(/\x60([A-Za-z0-9_.]+)/g)].map(z=>z[1]),[x.supplier_module,x.private_name]));}
ok("original465_evidence_unchanged",same(R.plan.evidence.slice(0,465),D.baseline.plan.evidence.slice(0,465)));
ok("original21_support_unchanged",same(R.plan.support_files.slice(0,21),D.baseline.plan.support_files.slice(0,21)));
ok("new_evidence_exact",same(R.plan.evidence.slice(465),R.outer.staging.evidence_copies.concat(R.outer.staging.actual_metadata).map(({path,sha256,bytes})=>({path,sha256,bytes}))));
ok("all9_source_control_installations",R.outer.staging.source_control_bindings.length===9&&same(R.plan.support_files.slice(21),R.outer.staging.source_control_bindings.map(({path,sha256,bytes})=>({path,sha256,bytes}))));
ok("static16_bundle4_maintenance",R.static.bundle_files.length===16&&R.static.maintenance_files.length===4&&same(R.static.maintenance_files,D.baseline.static.maintenance_files));
ok("static_sum",R.static.bundle_bytes===R.static.bundle_files.reduce((s,x)=>s+x.bytes,0));
for(const x of R.static.bundle_files){const p=R.bundlePins[x.path];ok("bundle."+x.path,p&&p.sha256===x.sha256&&p.bytes===x.bytes);}
ok("plan_and_static_guards",R.outer.staging.proof_plan.sha256===R.artifacts.proof_plan.pin.sha256&&R.outer.staging.static_inputs.sha256===R.artifacts.static.pin.sha256);
ok("outer_runner_guard",R.outer.runner.sha256===R.artifacts.driver.pin.sha256&&R.outer.runner.bytes===R.artifacts.driver.pin.bytes);
ok("workflow_outer_guard",R.artifacts.workflow.text.includes("FOUNDATION_PLAN_SHA256: '"+R.artifacts.outer.pin.sha256+"'"));
ok("unchanged_limits",same(R.outer.limits,D.baseline.outer.limits)&&same(R.plan.limits,D.baseline.plan.limits));
ok("preserve_first_attempt_guard",R.functionDeltas.find(x=>x.name==="first_attempt").whole_body_unchanged);
ok("preserve_restoration_body",R.functionDeltas.find(x=>x.name==="restore").whole_body_unchanged);
ok("preserve_original_recovered_body",R.functionDeltas.find(x=>x.name==="original_recovered").whole_body_unchanged);
ok("preserve_source_and_storage_bodies",["check_source","install_input_controls","exact_archive","resource_limits","source_maintenance","reuse_maintenance_tests"].every(n=>R.functionDeltas.find(x=>x.name===n).whole_body_unchanged));
const ct=I.checkout;ok("135_runtime_leaves",ct.total===135&&ct.paths.length===135&&ct.new_paths===27&&ct.inherited_paths===108);
const lines=R.artifacts.workflow.text.split("\n"),start=lines.findIndex(x=>x.trim()==="sparse-checkout: |")+1,paths=[];for(let i=start;i<lines.length&&lines[i].startsWith("            /");i++)paths.push(lines[i].trim().slice(1));
ok("exact_workflow_paths",same(paths.slice().sort(),ct.paths.map(x=>x.path).sort())&&new Set(paths).size===135);
const nodes=new Map(I.root_binding.nodes.map(x=>[x.sha,Array.isArray(x.tree)?x.tree:x.tree.tree]));for(const x of I.root_binding.nodes)ok("complete_base_node."+x.path,G.treeHash(nodes.get(x.sha))===x.sha);
function resolve(path){let id=I.root_binding.root;for(const [i,p]of path.split("/").entries()){const a=nodes.get(id);if(!a)return null;const x=a.find(x=>x.path===p);if(!x)return null;if(i===path.split("/").length-1)return x;id=x.sha;}return null;}
for(const x of ct.paths){if(x.source==="inherited_ROOT169"){const leaf=resolve(x.path);ok("inherited_runtime."+x.path,leaf&&leaf.sha===x.git_blob&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.size===x.bytes);}else{const leaf=I.current_files.find(z=>z.path===x.path);ok("current_runtime."+x.path,leaf&&leaf.pin.git_blob===x.git_blob&&leaf.pin.bytes===x.bytes);}if(!x.opaque)pinCheck("ordinary_runtime."+x.path,{git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});}
ok("all90_parts_preserved",ct.paths.filter(x=>/part-\d+\.bin$/.test(x.path)).length===90);
ok("no_new_opaque_body",I.current_files.every(x=>x.type==="blob"&&b[x.pin.git_blob]));
for(const key of ["actual_source_freeze","actual_source_commit","actual_source_tree","actual_source_bundle","actual_source_plan","native_result"])ok("unexecuted."+key,A[key]===null);
ok("root_exclusive_actions",Object.values(A.actions).every(x=>x===false));
const fail=rows.filter(x=>!x.pass);return{schema:"p196.e8-upper-tail-ten-source02-preparation-static-checks.v1",status:fail.length?"FAIL":"PASS_PURE_STATIC_NO_RUNTIME_OR_PROOF",check_count:rows.length,pass:rows.length-fail.length,fail:fail.length,checks:rows,failed:fail};
})
