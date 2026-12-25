#!/usr/bin/env node
"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const root=fs.realpathSync(process.argv[2]);
const out=path.resolve(process.argv[3]);
const checks=[],raws=new Map(),jcache=new Map();
const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
const git=b=>crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex");
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
const equal=(a,b)=>same(stable(a),stable(b));
function check(name,ok,details){checks.push({name,pass:!!ok,...(details===undefined?{}:{details})});if(!ok)throw Error(name);}
function read(rel){
 check("safe_metadata_path:"+rel,!path.isAbsolute(rel)&&!rel.split("/").includes("..")&&!/\.(?:zip|gz|olean)$/.test(rel));
 if(!raws.has(rel)){const p=path.join(root,rel);check("regular_metadata_file:"+rel,fs.lstatSync(p).isFile());raws.set(rel,fs.readFileSync(p));}
 return raws.get(rel);
}
function json(rel){if(!jcache.has(rel))jcache.set(rel,JSON.parse(read(rel).toString("utf8")));return jcache.get(rel);}
function pin(rel,digest,bytes){const r=read(rel);check("sha256:"+rel,sha(r)===digest);if(bytes!==undefined)check("bytes:"+rel,r.length===bytes);return r;}
function fndef(text,name){const start=text.search(new RegExp("^def "+name+"\\(","m));if(start<0)return null;const lines=text.slice(start).split("\n");let n=1;while(n<lines.length&&(!lines[n].trim()||/^[ \t]/.test(lines[n])))n++;return lines.slice(0,n).join("\n").trimEnd();}
function walk(dir,prefix=""){return fs.readdirSync(dir,{withFileTypes:true}).flatMap(e=>{const rel=prefix+e.name;if(e.isDirectory())return walk(path.join(dir,e.name),rel+"/");check("no_nested_symlink:"+rel,e.isFile());return[rel];}).sort();}
function main(){
 pin("intake_reuse506.py","104405eb877513a72756d9263a1b43b52d1c8152bd04d394cbde4f02c62e7c06",39514);
 pin("cohort_binding.json","937306cd00c6d3d6a9054157c50d848dd85e7ff63bbdeba1ae2ca14f25d72088",73611);
 pin("handoff.json","3871bd7468c13656e885d2e6aace820a0e8a8ed499b9972a420209b48d8018db",6087);
 pin("control_manifest.json","646d4d6e60d932c73d0987997b4135855f43a7fafbaa8066120552a1d71733dc",48386);
 const cfg=json("cohort_binding.json"),handoff=json("handoff.json"),inv=json("control_manifest.json");
 const actual=walk(root),invNames=inv.files.map(r=>r.path);
 check("frozen178_inventory",actual.length===178&&inv.file_count===178&&inv.inventory_count===177&&inv.manifest_self_excluded===true);
 check("inventory_unique_exact_paths",new Set(invNames).size===177&&same([...invNames,"control_manifest.json"].sort(),actual));
 for(const r of inv.files){const raw=pin(r.path,r.sha256,r.bytes);check("git_blob:"+r.path,git(raw)===r.git_blob_sha);}
 check("frozen_total_utf8_bytes",actual.reduce((n,p)=>n+read(p).length,0)===17169651);
 check("manifest_body_bytes",inv.total_bytes_excluding_manifest===actual.filter(p=>p!=="control_manifest.json").reduce((n,p)=>n+read(p).length,0));
 check("current178_no_object_or_archive_inputs",actual.every(p=>!/\.(?:zip|gz|olean)$/.test(p)));
 check("evidence173",Object.keys(cfg.evidence_files).length===173);
 for(const [rel,p] of Object.entries(cfg.evidence_files))pin(rel,p.sha256,p.bytes);
 const core=json("accepted506_core.json"),priorCore=json("accepted501_core.json"),bindings=json("original_completion36_bindings.json");
 pin("accepted506_core.json","cca8c6d63a224f00abb825f96c45bfce19d46fec775cb708a0a0171d39e2dc57",213346);
 pin("accepted501_core.json","794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77",211117);
 pin("original_completion36_bindings.json","abe50a906262191be2970b237ff2c5d5a52eec67bef5141b796fe73e28c03698",4903);
 check("exact_original36_identity",equal(cfg.artifact,{id:17860712870,bytes:153528871,sha256:"c4db6749790229c5ad5781f816f1c6cd2e630cf7046b4861e15560def4a7cca1"})&&cfg.run===51818078399&&cfg.job===160198367334&&cfg.source_commit==="e93ebf8f64f29fc8703b26f482e685a881cb9adc");
 check("506_context_and_binding",cfg.core506_sha256===sha(read("accepted506_core.json"))&&cfg.core501_sha256===sha(read("accepted501_core.json"))&&cfg.preserved_original_bindings_sha256===sha(read("original_completion36_bindings.json"))&&bindings.accepted506_core_sha256===cfg.core506_sha256);
 const co=cfg.cohort;
 check("current98_aliases",Object.keys(co.files).length===98&&co.label==="completion36"&&co.new_modules===24&&co.new_endpoints===61&&co.passed.length===5&&co.passed_endpoints===13&&co.failed.length===2&&co.blocked.length===17);
 for(const [alias,p] of Object.entries(co.files))pin("original36/"+alias,p.sha256,p.bytes);
 const fields=["module","source_sha256","object_sha256","imports"],projection=r=>Object.fromEntries(fields.map(k=>[k,r[k]]));
 const checkpoint=json("original36/accepted501.json"),intake=json("original36/intake.json"),status=json("original36/reuse_prepare_status.json");
 check("complete_ordered_checkpoint501",checkpoint.length===501&&equal(checkpoint.map(projection),priorCore.pairs));
 check("checkpoint501_native_manifest_pin",sha(read("original36/accepted501.json"))===cfg.checkpoint_manifest_sha256&&cfg.checkpoint_contract.original_successful_intake_manifest.sha256===cfg.checkpoint_manifest_sha256);
 check("checkpoint501_successful_original_intake",intake.schema==="p196-exact501-single-artifact-reuse-intake/v1"&&intake.status==="EXACT501_REUSED_ZERO_PROOF_EXECUTION"&&intake.accepted_manifest_sha256===cfg.checkpoint_manifest_sha256&&intake.controller_sha256===cfg.prior501_adapter_sha256&&intake.cohort_binding_sha256===cfg.prior501_config_sha256&&intake.observed_core_sha256===cfg.core501_sha256&&intake.reused_pair_count===501);
 check("checkpoint501_zero_proof_credit",["accepted_source_compilations","accepted_object_replays","new_source_compilations","new_object_replays","endpoint_audits_executed"].every(k=>intake[k]===0)&&intake.target_cohort===null&&intake.new_mathematical_credit===false);
 check("checkpoint501_prepare_status",equal(status,{status:"PREPARED_NO_PROOF_EXECUTION",intake_receipt_sha256:co.files["intake.json"].sha256,accepted_manifest_sha256:cfg.checkpoint_manifest_sha256,exact_reused_pairs:501,source_compilations:0,object_replays:0,endpoint_audits_executed:0,new_target_cohort:null}));
 check("six_original_checkpoint_controls",Object.keys(cfg.prior_history_members).length===6);
 for(const [member,p] of Object.entries(cfg.prior_history_members)){const name=member.slice("published_intake/".length);check("checkpoint_member_prefix:"+member,member.startsWith("published_intake/"));const local=name==="accepted501_core.json"?name:"baseline501/"+name;pin(local,p.sha256,p.bytes);}

 const plan=json("original36/plan.json"),gate=json("original36/gate_receipt.json"),manifest=json("original36/target_manifest.json"),registry=json("original36/registry.json"),sourceReview=json("original36/source_interface_review.json"),tree=json("original36/source_tree_binding.json");
 check("original36_plan_full501_and24",equal(plan.accepted,checkpoint)&&equal(plan.new_targets,manifest.targets)&&plan.new_modules===24&&plan.new_endpoints===61);
 check("original36_source_complete_scope",manifest.targets.length===24&&manifest.accepted_count===501&&manifest.endpoint_audit_count===61&&manifest.total_module_count===525&&manifest.source_revision===2);
 const reg=registry[co.registry_key],targets=manifest.targets,endpoints=targets.flatMap(r=>r.endpoints);
 check("original36_registry_full_order",equal(reg.modules,targets.map(r=>r.module))&&equal(reg.endpoints,endpoints)&&endpoints.length===61&&new Set(endpoints).size===61&&equal(reg.endpoint_modules,Object.fromEntries(targets.flatMap(r=>r.endpoints.map(e=>[e,r.module])))));
 const roots=targets.map(r=>r.module).filter(n=>!targets.some(r=>r.imports.includes(n)));
 check("original36_exact_five_roots",roots.length===5&&equal([...roots].sort(),[...tree.new_registry_roots].sort())&&equal(tree.new_registry_roots,cfg.new_registry_roots));
 const sourceFields=["module","source_path","target_source_path","source_sha256","source_utf8_bytes","imports","endpoints"];
 check("original36_full_source_review_projection",equal(sourceReview.source_bindings,targets.map(r=>Object.fromEntries(sourceFields.map(k=>[k,r[k]]))))&&equal(sourceReview.scope,manifest.scope)&&equal(sourceReview.scope,cfg.source_scope)&&equal(sourceReview.accepted_context,manifest.accepted_context)&&equal(sourceReview.accepted_context,cfg.accepted_context));
 const priorMap=new Map(priorCore.pairs.map(r=>[r.module,r]));
 check("original36_exact13_direct_tuples",sourceReview.accepted_direct_dependencies.length===13&&equal(sourceReview.accepted_direct_dependencies,manifest.accepted_direct_dependencies)&&equal(sourceReview.accepted_direct_dependencies,tree.accepted_direct_dependencies));
 for(const r of sourceReview.accepted_direct_dependencies)check("accepted_direct:"+r.module,equal(r,priorMap.get(r.module)));
 const declared=json("original36/source_publication/inventory.json"),declaredMap=new Map(declared.files.map(r=>[r.path,r]));
 check("original36_952_tree_rows",tree.actual_tree_file_readbacks.length===952&&tree.source_packet_file_count===952&&tree.source_packet_utf8_bytes===13769288&&declaredMap.size===951&&declared.file_count_excluding_inventory===951);
 declaredMap.set("inventory.json",{sha256:co.files["source_publication/inventory.json"].sha256,utf8_bytes:co.files["source_publication/inventory.json"].bytes});
 const bound=new Map();
 for(const r of tree.actual_tree_file_readbacks){
  const d=declaredMap.get(r.relative_path);
  check("source952_inventory_binding:"+r.relative_path,!bound.has(r.relative_path)&&r.path===r.full_path&&r.path===tree.source_prefix+"/"+r.relative_path&&r.sha256===r.source_sha256&&r.git_blob===r.git_blob_sha&&r.exact===true&&!!d&&d.sha256===r.sha256&&d.utf8_bytes===r.utf8_bytes);
  bound.set(r.relative_path,r);
 }
 check("original36_source_byte_sum",[...bound.values()].reduce((n,r)=>n+r.utf8_bytes,0)===13769288);
 for(const row of targets){
  const r=pin("selected_sources/"+row.target_source_path,row.source_sha256,row.source_utf8_bytes),b=bound.get(row.source_path);
  check("selected_source_git_binding:"+row.module,b.sha256===row.source_sha256&&git(r)===b.git_blob_sha);
 }
 check("original36_plan_gate_hashes",gate.plan_sha256===co.files["plan.json"].sha256&&gate.intake_receipt_sha256===co.files["intake.json"].sha256&&gate.status==="FAILED_INDIVIDUAL_RESULTS_PRESERVED"&&sha(read("original36/gate_receipt.json"))===bindings.gate_sha256);
 check("original36_zero_accepted_reexecution",gate.accepted_dependency_compilations_in_this_gate===0&&gate.accepted_dependency_replays===0&&gate.accepted_object_pairs_unchanged===501&&gate.requested_endpoint_audits===61&&gate.targets.length===24);
 const available=new Set(priorCore.pairs.map(r=>r.module)),passed=[],failed=[],blocked=[];
 const receiptPaths=Object.keys(cfg.evidence_files).filter(p=>/^original_stdout_receipts\/lean\/verification\/.*\/receipt.json$/.test(p));
 const receipts=new Map(receiptPaths.map(p=>{const j=json(p);return[j.module,{path:p,data:j,sha:sha(read(p))}];}));
 check("original_seven_builder_receipts",receipts.size===7&&receiptPaths.length===7);
 for(let i=0;i<targets.length;i++){
  const row=targets[i],record=gate.targets[i],missing=row.imports.filter(d=>d.startsWith("P196.")&&!available.has(d));
  check("original_target_tuple:"+row.module,record.module===row.module&&record.source_sha256===row.source_sha256&&equal(record.endpoints,row.endpoints));
  if(record.status==="PASSED"){
   check("original_pass_imports:"+row.module,missing.length===0);passed.push({row,record});available.add(row.module);
  }else if(record.status==="FAILED_NOT_ACCEPTED"){
   check("original_failure_imports:"+row.module,missing.length===0);failed.push(row.module);
  }else{
   check("original_blocked_imports:"+row.module,record.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS"&&missing.length>0&&equal(record.missing_imports,missing)&&!("builder_receipt" in record));blocked.push(row.module);
  }
  if(record.status!=="BLOCKED_MISSING_ACCEPTED_IMPORTS"){
   const got=receipts.get(row.module);check("original_builder_receipt_pin:"+row.module,!!got&&got.sha===record.builder_receipt_sha256&&got.data.source_sha256===row.source_sha256&&got.data.source_unchanged===true);
   if(record.status==="PASSED")check("original_acceptance_receipt:"+row.module,got.data.passed===true&&got.data.axiom_audit_passed===true&&got.data.olean_sha256===record.object_sha256&&equal(got.data.steps.map(s=>s.name),["compile","official_kernel_replay"])&&got.data.steps.every(s=>s.exit_code===0)&&equal(Object.keys(got.data.axioms).sort(),[...row.endpoints].sort()));
   else check("original_failure_not_accepted:"+row.module,got.data.passed===false);
  }
 }
 check("exact_original36_partition",equal(passed.map(x=>x.row.module),co.passed)&&equal(failed,co.failed)&&equal(blocked,co.blocked)&&passed.length===5&&failed.length===2&&blocked.length===17&&passed.reduce((n,x)=>n+x.row.endpoints.length,0)===13);
 const newPairs=passed.map(({row,record})=>({module:row.module,source_sha256:row.source_sha256,object_sha256:record.object_sha256,imports:row.imports}));
 check("exact506_ordered_core",equal(core.pairs,[...priorCore.pairs,...newPairs])&&core.pairs.length===506&&core.previous_accepted_count===501&&core.previous_core_sha256===cfg.core501_sha256&&core.individual_passes===5&&core.individual_endpoint_audits===13&&core.whole_original_gate_passed===false);
 check("five_original_tuple_receipts",cfg.new_original_tuple_receipts.length===5);
 passed.forEach(({row,record},i)=>{const a=cfg.new_original_tuple_receipts[i];check("new_tuple:"+row.module,sourceFields.filter(k=>["module","source_sha256","source_utf8_bytes","imports","endpoints"].includes(k)).every(k=>equal(a[k],row[k]))&&a.object_sha256===record.object_sha256&&a.receipt_sha256===record.builder_receipt_sha256&&a.imported_audit_log_sha256===record.imported_endpoint_audit.log_sha256);});
 const allNames=new Set();
 for(const r of core.pairs){check("506_ordered_imports:"+r.module,!allNames.has(r.module)&&/^P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+$/.test(r.module)&&r.imports.every(d=>!d.startsWith("P196.")||allNames.has(d)));allNames.add(r.module);}
 check("all19_original_nonpasses_excluded",failed.concat(blocked).every(n=>!allNames.has(n)));

 const final=json("original_peer/root/review.json"),adopted=json("original_peer/root/current_publication_adoption.json"),peer=json("original_peer/environment/review.json");
 check("original_controller_independent_approval",final.schema==="p196-completion36-root-final-activation-review/v1"&&final.status==="PASS_READY_FOR_ONE_NATIVE_GATE_AFTER_REVIEW_PUBLICATION"&&final.candidate.commit===cfg.controller_binding_contract.commit&&final.candidate.tree===cfg.controller_binding_contract.tree&&final.candidate.controller_subtree===cfg.controller_binding_contract.subtree&&final.review_does_not_authorize_accepted_proof_reexecution===true&&final.p196_decided===false);
 check("original_environment_review_adopted",peer.status==="PASS_STATIC_CURRENT_COMMIT_SOURCE_WORKFLOW_AND_INTEGRATION"&&equal(peer.blockers,[])&&final.environment_independent_review.sha256===sha(read("original_peer/environment/review.json"))&&final.environment_independent_review.checks===6052);
 check("original_all76_actual_git_controller_bindings",adopted.files.length===76&&adopted.controller_files===76&&adopted.commit===cfg.controller_binding_contract.commit&&adopted.all_modes_paths_sizes_and_blobs_exact===true&&adopted.active_workflow_content_exact===true);
 for(const r of adopted.files){const raw=read("original36/control_publication/"+r.path);check("original76_actual_blob:"+r.path,r.mode==="100644"&&raw.length===r.size&&git(raw)===r.sha);}
 check("original_active_workflow_blob",git(read("original36/original_workflow.yml"))===adopted.workflow_git_blob);
 const control=json("original36/original_control_manifest.json"),controlRows=control.files;
 check("original1966_execution_pins",controlRows.length===1966&&new Set(controlRows.map(r=>r.path)).size===1966&&control.accepted_pairs===501&&control.new_modules===24&&control.new_endpoint_audits===61&&control.accepted_source_compilations===0&&control.accepted_object_replays===0);
 const srcPrefix=tree.source_prefix+"/",intakePrefix="research/checkpoints/ffba-left-tail-verified52/accepted501-intake-controls-20261224/",controlPrefix="research/checkpoints/ffba-left-tail-verified52/completion36-hosted-20261224/";
 const srcRows=controlRows.filter(r=>r.path.startsWith(srcPrefix)),intakeRows=controlRows.filter(r=>r.path.startsWith(intakePrefix)),currentRows=controlRows.filter(r=>r.path.startsWith(controlPrefix));
 check("original1966_partition",srcRows.length===952&&intakeRows.length===1004&&currentRows.length===9&&controlRows.length-srcRows.length-intakeRows.length-currentRows.length===1);
 for(const r of srcRows){const b=bound.get(r.path.slice(srcPrefix.length));check("original_source_execution_pin:"+r.path,!!b&&r.sha256===b.sha256&&r.bytes===b.utf8_bytes);}
 const priorInventory=json("baseline501/control_manifest.json"),oldIntakeMap=new Map(priorInventory.files.map(r=>[r.relative_path,r]));
 oldIntakeMap.set("control_manifest.json",{sha256:sha(read("baseline501/control_manifest.json")),bytes:read("baseline501/control_manifest.json").length});
 check("prior501_complete1004_inventory",priorInventory.file_count_including_manifest===1004&&oldIntakeMap.size===1004);
 for(const r of intakeRows){const a=oldIntakeMap.get(r.path.slice(intakePrefix.length));check("old1004_execution_pin:"+r.path,!!a&&r.sha256===a.sha256&&r.bytes===a.bytes);}
 for(const r of currentRows)pin("original36/control_publication/"+r.path.slice(controlPrefix.length),r.sha256,r.bytes);
 const originalStatic=json("original36/actual_hosted_static_validation.json");
 check("actual_original36_hosted_static",originalStatic.status==="PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"&&originalStatic.execution_kind==="HOSTED_PYTHON_STATIC_VALIDATION"&&originalStatic.input_files===1966&&originalStatic.source_files===952&&originalStatic.intake_files===1004&&originalStatic.controller_sha256===co.files["original_controller.py"].sha256&&originalStatic.validator_sha256===co.files["original_hosted_validator.py"].sha256&&originalStatic.workflow_sha256===co.files["original_workflow.yml"].sha256&&originalStatic.control_manifest_sha256===co.files["original_control_manifest.json"].sha256&&originalStatic.proof_execution===false);
 const receiptPeer=json("original_acceptance/independent/review.json"),rootAcceptance=json("original_acceptance/root/root_acceptance.json");
 check("same_original_archive_independent466_adopted",receiptPeer.status==="PASS_EXACT_ORIGINAL_RECEIPTS_SOURCES_NEW_OBJECTS_AND_506_EXTENSION"&&receiptPeer.check_count===466&&receiptPeer.original_run===cfg.run&&receiptPeer.original_job===cfg.job&&receiptPeer.artifact_sha256===cfg.artifact.sha256&&receiptPeer.accepted506_core_sha256===cfg.core506_sha256&&receiptPeer.passed===5&&receiptPeer.failed===2&&receiptPeer.blocked===17&&receiptPeer.imported_endpoint_audits===13&&receiptPeer.proof_compilations===0&&receiptPeer.official_checker_calls===0);
 check("root155_individual_acceptance_adopted",rootAcceptance.status==="PASS_INDIVIDUAL5_AND13_IMPORTED_AUDITS_WHOLE_GATE_FAILED"&&rootAcceptance.new_core_sha256===cfg.core506_sha256&&rootAcceptance.checks===155&&equal(rootAcceptance.failed_modules,co.failed)&&equal(rootAcceptance.blocked_modules,co.blocked));

 const adapter=read("intake_reuse506.py").toString(),base=read("baseline501/intake_reuse501.py").toString();
 const normalize=s=>s.replaceAll("accepted501","accepted506").replaceAll("Accepted501","Accepted506").replaceAll("Exact501","Exact506").replaceAll("EXACT501","EXACT506").replaceAll("exact501","exact506").replaceAll("CORE501","CORE506").replaceAll("core501","core506").replaceAll("completion35","completion36").replaceAll("prior488","prior501").replace(/\b501\b/g,"506");
 const operational=["bootstrap_pin","json_pin","history","file_pin","copy_prior_history","verify_prior_history","check_context","prepare","read_intake","main"];
 for(const n of operational)check("exact_normalized_operational_body:"+n,fndef(adapter,n)===normalize(fndef(base,n)));
 const helper=read("helpers/cohort_history.py").toString(),prior270=read("baseline_helpers/intake_reuse270.py").toString(),old16=read("baseline_helpers/repaired16_runner.py").toString();
 for(const n of ["history","json_pin","validate_zip","copy_cohort_history","validate_record"])check("unchanged_historical_helper:"+n,fndef(helper,n)===fndef(prior270,n));
 check("unchanged_historical_helper:load_helpers",fndef(helper,"load_helpers")===fndef(old16,"load_helpers"));
 check("public_prepare_namespace_contract",fndef(adapter,"prepare").startsWith("def prepare(args):")&&fndef(adapter,"prepare").includes("Path(args.work).resolve()")&&fndef(adapter,"prepare").includes("Path(args.artifact).resolve()"));
 check("public_read_intake_contract",fndef(adapter,"read_intake").startsWith("def read_intake(work, intake_sha256):")&&fndef(adapter,"read_intake").endsWith("return rows"));
 check("compact_parser_materialization",adapter.includes("PARSER_RELATIVE = 'helpers/lean_source.py'")&&adapter.includes("BUILDER_RELATIVE = 'helpers/build.py'")&&fndef(adapter,"prepare").includes('put(work/"evidence"/relative, pinned(HERE/relative, wanted))')&&fndef(adapter,"evidence_pins").includes('CONFIG["evidence_files"].items()'));
 check("no_recursive501_adapter_import",!adapter.includes('HERE/"prior501')&&!adapter.includes('HERE/"prior488')&&!adapter.includes('load_python(HERE/"baseline501')&&adapter.includes('HERE/"helpers/cohort_history.py"'));
 check("no_proof_invocation_in_adapter",!/\b(?:run_process|subprocess|Popen|os\.system)\s*\(/.test(adapter)&&!/^import subprocess/m.test(adapter)&&!adapter.includes("lake build")&&!adapter.includes("lean --"));
 const previous=read("helpers/previous_reuse224.py").toString(),limitMatch=previous.match(/^LIMITS = (\{[\s\S]*?\})/m);
 check("exact_per_target_limits",!!limitMatch&&equal(JSON.parse(limitMatch[1]),{address_space_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,lean_threads:1}));
 const original=read("helpers/original_runner.py").toString();
 const constant=n=>{const m=original.match(new RegExp("^"+n+" = [\"']([0-9a-f]{64})[\"']","m"));check("trusted_constant:"+n,!!m);return m[1];};
 const toolPins={lean_sha256:constant("LEAN_SHA"),checker_sha256:constant("CHECKER_SHA"),builder_sha256:constant("BUILD_SHA"),parser_sha256:constant("PARSER_SHA")};
 check("same_intake_tool_pins",intake.lean_sha256===toolPins.lean_sha256&&intake.checker_sha256===toolPins.checker_sha256&&intake.trusted_build_sha256===toolPins.builder_sha256&&intake.parser_sha256===toolPins.parser_sha256);
 check("handoff_review_boundary",handoff.validation.adapter_imported===false&&handoff.validation.current_adapter_runtime_metadata_validated===false&&handoff.validation.prepare_calls===0&&handoff.validation.read_intake_calls===0&&handoff.frozen_files_including_manifest===178);
 return{frozen_files:178,frozen_bytes:17169651,evidence_files:173,current_aliases:98,checkpoint_files:6,ordered_accepted_pairs:506,accepted_prefix_unchanged:501,new_original_pairs:5,original_endpoint_audits:13,excluded_failures:2,excluded_blocked:17,original_source_tree_rows:952,original_controller_tree_rows:76,original_execution_pins:1966,operational_bodies_identical:10,historical_helper_bodies_identical:6,tool_pins:toolPins};
}
let report;
try{const details=main();report={schema:"p196-accepted506-independent-static-validation/v1",status:"PASS_STATIC_TEXT_HASH_DATA_ONLY",execution_context:"LOCAL_NODE_TEXT_HASH_JSON_DATA_ONLY",details,check_count:checks.length,checks,metadata_files_read:raws.size,adapter_imported:false,adapter_function_calls:0,python_calls:0,archive_reads:0,accepted_object_reads:0,prepare_calls:0,read_intake_calls:0,compiler_calls:0,official_checker_calls:0,numeric_queries:0,network_calls:0};}
catch(e){report={schema:"p196-accepted506-independent-static-validation/v1",status:"FAILED_STATIC_REVIEW_NOT_ACCEPTED",execution_context:"LOCAL_NODE_TEXT_HASH_JSON_DATA_ONLY",error:String(e),check_count:checks.length,checks,adapter_imported:false,archive_reads:0,prepare_calls:0,read_intake_calls:0,compiler_calls:0};}
fs.mkdirSync(out,{recursive:true});
const reportPath=path.join(out,"validation.json");
if(fs.existsSync(reportPath))throw Error("Preserve existing validation before another run");
fs.writeFileSync(reportPath,JSON.stringify(report,null,2)+"\n");
process.stdout.write(JSON.stringify({status:report.status,check_count:report.check_count,error:report.error,validation_sha256:sha(fs.readFileSync(reportPath)),details:report.details})+"\n");
if(report.status!=="PASS_STATIC_TEXT_HASH_DATA_ONLY")process.exitCode=1;

