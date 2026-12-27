"use strict";
/* Bounded DATA comparison only. Does not evaluate the original verifier or decoder. */
function verifyCase59TwoLiteralPort(input,H) {
 const F=input.files,R=input.reference,git=input.git;
 const same=(a,b)=>H.canon(a)===H.canon(b),fp=s=>H.fingerprint(s),J=p=>JSON.parse(F[p]);
 const checks=[],ids=new Set();
 function check(name,pass,detail){if(ids.has(name))throw Error("duplicate "+name);ids.add(name);const r={check:name,passed:!!pass};if(detail!==undefined)r.detail=detail;checks.push(r);}
 const count=(s,p)=>s.split(p).length-1;
 const old=input.original,one=F["history/ONE_LITERAL_BASELINE.js"],now=F["VERIFY_CASE59_ORIGINAL.js"];
 const schemaBefore='"p196-r64-eighteenth-case-exclusion-native-v1-receipt"';
 const schemaAfter='"p196-r64-eighteenth-case-context-pruning-native-v1-receipt"';
 const pathBefore='input.reference["case_review/INDEPENDENT_SOURCE_REVIEW.json"]';
 const pathAfter='input.reference["current_source_review/INDEPENDENT_SOURCE_REVIEW.json"]';
 const pins=[
  ["original",old,21587,"8e7d4766ae0ee7f52ede65ea8dac7b5e31159d5652df4248bda4e66a2df3e43b","aafcc087fbf24a1ad5c1d58ec47aa26c8ff06fbb"],
  ["one_literal",one,21593,"d59d55eeb7e49a1ad067604ca7b2f92b81e5862bd4af55cd5182890d237f3edd","b1944c294c41633834976036e0ac215c52e1c6a6"],
  ["current",now,21603,"a984646a0f337143ec72f59990aebffa4fc72f4281b4e0e3c533178134a22b78","222bf1138df00eab0695dcc95cfcec61f576ce1d"]
 ];
 for(const [n,s,b,h,g]of pins){const q=fp(s);check("verifier.bytes:"+n,q.bytes===b);check("verifier.sha256:"+n,q.sha256===h);check("verifier.git:"+n,q.git_blob_sha1===g);}
 check("schema.unique_before",count(old,schemaBefore)===1&&count(old,schemaAfter)===0);
 check("schema.unique_after",count(one,schemaAfter)===1&&count(one,schemaBefore)===0);
 check("schema.full_forward",old.replace(schemaBefore,schemaAfter)===one);
 check("schema.full_inverse",one.replace(schemaAfter,schemaBefore)===old);
 check("path.unique_before",count(one,pathBefore)===1&&count(one,pathAfter)===0);
 check("path.unique_after",count(now,pathAfter)===1&&count(now,pathBefore)===0);
 check("path.full_forward",one.replace(pathBefore,pathAfter)===now);
 check("path.full_inverse",now.replace(pathAfter,pathBefore)===one);
 check("two_literals.full_forward",old.replace(schemaBefore,schemaAfter).replace(pathBefore,pathAfter)===now);
 check("two_literals.full_inverse",now.replace(pathAfter,pathBefore).replace(schemaAfter,schemaBefore)===old);
 const delta=J("CURRENT_REVIEW_LITERAL_ADAPTATION.json"),priorDelta=J("baseline/VERIFIER_ADAPTATION.json");
 check("declared.current_delta",same(delta.operations,[{after:pathAfter,before:pathBefore,occurrences:1}])&&delta.total_literal_changes_from_original_baseline===2&&delta.exact_forward&&delta.exact_inverse);
 check("declared.prior_delta",same(priorDelta.groups,[{before:schemaBefore,after:schemaAfter,occurrences:1}])&&priorDelta.exact_forward&&priorDelta.exact_inverse);
 check("declared.baseline_pin",same(delta.baseline,fp(one))&&same(priorDelta.current,fp(one)));
 check("declared.current_pin",same(delta.current,fp(now))&&same(priorDelta.baseline,fp(old)));
 const c=J("CONTEXT.json"),b=J("baseline/CONTEXT.json"),refs=J("CURRENT_REFERENCE_BINDINGS.json"),status=J("PREPARATION_STATUS.json"),template=J("ROOT_INPUT_TEMPLATE.json");
 const changed=[...new Set([...Object.keys(c),...Object.keys(b)])].filter(k=>!same(c[k],b[k])).sort();
 check("context.exact_changed_key_domain",same(changed,["authority","candidate","current_pending_bindings","endpoint","preparation_history","reference_bindings","status","target"]));
 for(const k of Object.keys(c).filter(k=>!changed.includes(k)).sort())check("context.unchanged:"+k,same(c[k],b[k]));
 check("context.scope",same(c.scope,{accepted_inputs:59,native_stages:3,new_endpoints:1,new_modules:1}));
 check("context.frozen_candidate",c.candidate==="8766dcbf63d17898acc6bef13479d059ccddef5b");
 check("context.target_label_port",b.target.label==="EighteenthCaseExclusion"&&c.target.label==="EighteenthCaseContextPruning"&&same({...b.target,label:c.target.label},c.target));
 check("context.reference_copies",same(refs,c.reference_bindings)&&same(refs,template.reference_bindings));
 check("references.exact_count",Object.keys(refs).length===12&&Object.keys(R).length===12&&git.reference_rows.length===12);
 for(const p of Object.keys(refs).sort()){
  const row=git.reference_rows.find(x=>x.path===p),q=typeof R[p]==="string"?fp(R[p]):null;
  check("reference.whole_identity:"+p,q!==null&&same(q,refs[p]));
  check("reference.actual_tree:"+p,!!row&&row.mode===refs[p].mode&&row.bytes===refs[p].bytes&&row.git_blob_sha1===refs[p].git_blob_sha1&&row.sha256===refs[p].sha256);
 }
 const gate=JSON.parse(R["gate_pins.json"]),review=JSON.parse(R["current_source_review/INDEPENDENT_SOURCE_REVIEW.json"]),auth=JSON.parse(R["current_root_source_authentication/ROOT_SOURCE_AUTHENTICATION.json"]),eps=JSON.parse(R["ENDPOINTS.json"]),manifest=JSON.parse(R["accepted_imports.json"]),closure=JSON.parse(R["EXACT_SOURCE_CLOSURE.json"]),projection=JSON.parse(R["CURRENT_PROJECTION_CONTRACT.json"]);
 check("context.endpoint_current",same(c.endpoint,eps.endpoints[0])&&eps.endpoints.length===1);
 check("context.source_pin",fp(R[c.target.source_file]).bytes===c.target.source_bytes&&fp(R[c.target.source_file]).sha256===c.target.source_sha256);
 check("context.audit_pin",fp(R[c.target.audit_file]).bytes===c.target.audit_bytes&&fp(R[c.target.audit_file]).sha256===c.target.audit_sha256);
 check("context.target_current",same(c.target,gate.targets[0])&&gate.targets.length===1);
 check("source.current_review_identity",same(delta.current_review_body,{...refs["current_source_review/INDEPENDENT_SOURCE_REVIEW.json"],commit:"416e7f4be5e81ee4423839af5317faf8a5c1c96a",path:"current_source_review/INDEPENDENT_SOURCE_REVIEW.json"}));
 check("source.genuine_schema",review.schema===1&&review.status==="PASS_UNCOMPILED"&&review.candidate.commit==="282f9f6f4d76dcd70af709928f0813f8f0c4558e");
 check("source.full_17_14_five",review.original_binders===17&&review.original_premises===14&&review.conclusion_implications===5);
 check("source.complete_type",review.complete_source_type===c.endpoint.literal_type&&review.full_type===c.endpoint.literal_type);
 check("source.complete_literal_audit_type",review.complete_literal_audit_type===c.endpoint.audit_literal_type&&review.full_literal_type===c.endpoint.audit_literal_type);
 check("source.telescope",review.public_telescope===c.endpoint.public_telescope);
 check("source.public_boundary",review.public_statement_unchanged===true&&review.public_proof_changed===true&&review.entire_public_suffix_unchanged===false);
 check("source.no_native_promotion",review.compiled===false&&review.native_acceptance===null&&review.new_object===null);
 check("root_auth.exact_full_type",auth.full_source_type===review.complete_source_type&&auth.full_literal_type===review.complete_literal_audit_type&&auth.public_telescope===review.public_telescope);
 check("root_auth.source_only",auth.compiled===false&&auth.native_acceptance===null);
 check("source.review_authority_pin",same(c.authority.current_source_review,status.current_source_review)&&c.authority.current_source_review.sha256===refs["current_source_review/INDEPENDENT_SOURCE_REVIEW.json"].sha256);
 check("source.root_authority_pin",same(c.authority.root_source_authentication,status.root_source_authentication)&&c.authority.root_source_authentication.sha256===refs["current_root_source_authentication/ROOT_SOURCE_AUTHENTICATION.json"].sha256);
 check("accepted.fifty_nine",manifest.imports.length===59&&Array.isArray(manifest.records)&&manifest.records.length===0&&c.accepted_import_count===59);
 check("accepted.manifest_pin",c.accepted_imports_sha256===refs["accepted_imports.json"].sha256);
 check("closure.actual_counts",closure.accepted_inputs===59&&closure.new_modules===1&&closure.endpoints===1&&closure.native_stages===3&&closure.total_nodes===60&&closure.project_edges===97&&closure.standard_edges===5);
 check("closure.exact_graph",same(c.expected_graph,closure.graph));
 check("resources.same_current_gate",same(c.limits,gate.limits));
 check("projection.nine_paths",projection.expected_paths.length===9&&same(c.compact_decoder.expected_projection.paths,projection.expected_paths));
 check("projection.paths_unchanged",same(c.paths,b.paths)&&same(c.compact_decoder,b.compact_decoder));
 check("projection.source_binding",projection.source.bytes===c.target.source_bytes&&projection.source.sha256===c.target.source_sha256&&projection.source.path===c.paths.source);
 check("projection.audit_binding",projection.audit.bytes===c.target.audit_bytes&&projection.audit.sha256===c.target.audit_sha256&&projection.audit.path===c.paths.audit);
 check("projection.bounds",projection.raw_total_bound===16777216&&projection.compressed_total_bound===4194304&&projection.chunk_bytes===24576);
 check("decoder.unchanged_identity",c.compact_decoder.codec_sha256==="f74f2707edb900509cddf9267bc4f1741b75ba15a5098ee703b839a38d994bcf");
 check("native.receipt_schema_matches_current_controller",input.current_controller.includes("SCHEMA = 'p196-r64-eighteenth-case-context-pruning-native-v1'")&&input.current_controller.includes('"schema": SCHEMA + "-receipt"'));
 check("native.controller_identity_unchanged",fp(input.current_controller).sha256==="45ef426a267afad69439465460c031cb357079f5df64def8f1ae32823747d146");
 check("pending.context_actual_null",Object.values(c.actual).every(x=>x===null));
 check("pending.template_actual_null",Object.values(template.actual).every(x=>x===null)&&Object.values(template.required_saved_originals).every(x=>x===null));
 check("pending.template_controls",template.control_review_commit===null&&template.current_control_file===null&&template.no_original_requests_by_reviewer===true&&template.root_live_authority_not_inferred===true);
 check("pending.context_controls",c.authority.current_control_review===null&&c.authority.activation===null);
 check("pending.status_phase",status.status==="INERT_CURRENT_SOURCE_BOUND_ORIGINAL_DATA_PREPARATION"&&status.actual_run===null&&status.actual_native_object===null&&status.current_control_review===null);
 check("pending.no_actual_execution",status.actual_verifier_execution===0&&status.additional_pending_guard_execution===0&&status.original_acquisitions===0);
 check("pending.declared_two_ports",status.literal_ports_from_original_baseline===2&&status.algorithm_unchanged===true&&status.native_controller_unchanged===true);
 check("pending.required_bindings",same(template.pending_bindings,c.current_pending_bindings)&&same(c.current_pending_bindings,["current_genuine_control_review","final_activation","actual_head_run_job_attempt_workflow","actual_original_LOG_or_ART"]));
 check("pending.guard_precedes_decoder",now.indexOf('return{schema:1,status:"BLOCKED_AWAITING_ROOT_ORIGINAL_EVIDENCE"')>=0&&now.indexOf('return{schema:1,status:"BLOCKED_AWAITING_ROOT_ORIGINAL_EVIDENCE"')<now.indexOf("C.decodeCompactProjection("));
 check("history.qualification_one_literal_retained",c.qualifications.some(x=>x.includes("exactly one receipt-schema literal")));
 check("history.correction_explicit",c.preparation_history.current_source_review_path_port.total_literal_changes_from_original_baseline===2&&c.preparation_history.current_source_review_path_port.baseline_commit==="7b38a489ab1a2ddbac09d7640a443605382b0c55");
 check("git.current_commit",git.current_raw.sha==="135f946d651ef30c18a7da8970208baac4c21fa4"&&git.current_raw.tree.sha==="0fd6a9d4d4b0855248d72ba9fb1eebc632d191be");
 check("git.ordered_parents",same(git.current_raw.parents.map(x=>x.sha),["7b38a489ab1a2ddbac09d7640a443605382b0c55","8766dcbf63d17898acc6bef13479d059ccddef5b"]));
 const currentPaths=Object.keys(F).filter(p=>!p.startsWith("baseline/")).sort(),changes=git.current_normal.files;
 check("git.exact_seven_additions",currentPaths.length===7&&changes.length===7&&changes.every(r=>r.status==="added"&&r.filename.startsWith(git.root+"/"))&&same(changes.map(r=>r.filename.slice(git.root.length+1)).sort(),currentPaths));
 for(const p of currentPaths){const r=changes.find(x=>x.filename===git.root+"/"+p);check("git.whole_current:"+p,!!r&&r.sha===fp(F[p]).git_blob_sha1);}
 check("later.controls_separate",input.later_controls.commit==="6172fbfe6378ad1bbf6290424d89d0a149924975"&&input.later_controls.candidate==="8766dcbf63d17898acc6bef13479d059ccddef5b"&&input.later_controls.review_scope==="inactive_controls_only");
 return {schema:1,status:checks.every(x=>x.passed)?"PASS_BOUNDED_TWO_LITERAL_ORIGINAL_DATA_PORT":"FAIL_BOUNDED_TWO_LITERAL_ORIGINAL_DATA_PORT",check_count:checks.length,checks,failed:checks.filter(x=>!x.passed),original_verifier_executions:0,decoder_executions:0,pending_guard_executions:0,native_executions:0,original_endpoint_requests:0,native_acceptance:false};
}
