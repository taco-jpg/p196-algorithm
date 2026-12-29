"use strict";
// Source inspection only. This module never evaluates a transcript parser.
function checkParserSource(I,H) {
 const checks=[]; const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const stable=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(stable):Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])]))):v;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const pin=t=>H(t); const pinok=(t,p)=>{const h=pin(t);return ["bytes","sha256","git_blob"].every(k=>h[k]===p[k]);};
 const get=id=>{if(typeof I.bodies[id]!=="string")throw Error("Missing complete ordinary text: "+id);return I.bodies[id];};
 const j=id=>JSON.parse(get(id)); const ref=id=>I.references.find(r=>r.id===id);
 const cfg=I.config;
 for(const r of I.references) {
  add("whole_pin:"+r.id,pinok(get(r.id),r));
  add("immutable_origin:"+r.id,/^[a-f0-9]{40}$/.test(r.commit)&&typeof r.path==="string"&&r.path.startsWith("research/checkpoints/")&&r.whole_read===true);
 }
 add("reference_count",I.references.length===46);
 const source=get("source:native_transcript_parser.cjs"),base=get("ref:baseline/native_transcript_parser.cjs");
 const st=j("source:STATIC_INPUTS.json"),bs=j("ref:baseline/STATIC_INPUTS.json"),delta=j("source:PROGRAM_DELTA.json");
 const bound=j("binding:ACTUAL_PARSER_BINDING.json"),contract=j("binding:binding/PARSER_CONTRACT.json"),api=j("binding:binding/API_BINDINGS.json");
 const old=j("prior_review"),types=j("source:FULL_TYPE_INVENTORY.json"),auth=j("source:SOURCE_AUTHORITY.json");
 const runtimeScope=j("ref:runtime/scope.json"),union=j("ref:runtime/PROVIDER_UNION138.json");
 const admission=j("ref:custody/ADMISSION.json"),admitted=j("ref:custody/ADMITTED_PROVIDERS.json"),descriptor=j("ref:custody/VERIFIED_ORIGINALS.json"),batch=j("ref:custody/VERIFIED_BATCH.json");
 const sc=I.metadata.source_commit,bc=I.metadata.binding_commit,fc=I.metadata.author_final_commit;
 add("actual_source_commit",sc.sha===cfg.core&&sc.tree.sha===cfg.core_tree&&eq(sc.parents.map(x=>x.sha),[cfg.runtime_binding]));
 add("actual_binding_commit",bc.sha===cfg.binding&&eq(bc.parents.map(x=>x.sha),[cfg.core]));
 add("actual_author_final",fc.sha===cfg.author_final&&eq(fc.parents.map(x=>x.sha),["b5e892b1c7520cb9754e94537d17c17bcd7b10fc"]));
 add("actual_source_binding",bound.source_commit===cfg.core&&bound.source_tree===cfg.core_tree&&bound.sole_parent===cfg.runtime_binding);
 add("current_runtime_binding",bound.runtime_core===cfg.runtime_core&&bound.runtime_binding===cfg.runtime_binding&&contract.runtime_core===cfg.runtime_core&&contract.runtime_binding===cfg.runtime_binding);
 add("current_parser_contract",contract.parser_core===cfg.core&&contract.source_identity_binding_pending===false&&contract.required_distinct_current_parser_review===true);
 add("source_file_count",bound.files.length===13&&bound.source_file_count===13);
 for(const f of bound.files) {
  const actual=I.metadata.source_directory.find(x=>x.path===f.path);
  add("actual_source_leaf:"+f.name,!!actual&&actual.type==="file"&&actual.sha===f.git_blob&&actual.size===f.bytes&&f.actual_git_blob===f.git_blob&&f.actual_bytes===f.bytes);
  add("source_binding_pin:"+f.name,pinok(get("source:"+f.name),f));
 }
 add("parser_pin",pinok(source,bound.current_parser_pin)&&eq(bound.current_parser_pin,contract.current_parser_pin)&&eq(bound.current_parser_pin,api.parser_pin));
 add("static_pin",pinok(get("source:STATIC_INPUTS.json"),bound.current_static_pin)&&eq(bound.current_static_pin,contract.current_static_pin)&&eq(bound.current_static_pin,api.complete_static_pin));
 add("generic_prefix_literal",source.slice(0,25151)===base.slice(0,25151)&&pinok(source.slice(0,25151),bound.literal_generic_pin)&&bound.literal_generic_pin.git_blob==="30c6a501955854458c77529902222c84b7fa877c");
 add("prior_genuine_identity",old.reviewed_commit===cfg.baseline&&old.schema==="p196-independent-original-parser-source-review-v1"&&old.status==="SOURCE_REVIEW_PASS_ACTUAL_INPUT_PENDING"&&old.checks_failed===0&&pinok(base,old.source));
 add("prior_genuine_no_reexecution",I.execution.historical_suite_runs===0&&I.execution.author_checker_runs===0);
 add("source_frame_count",delta.frames.length===10&&delta.frame_count===10&&delta.total_occurrences===20);
 let forward=base,occurrences=0;
 for(let n=0;n<delta.frames.length;n++){
  const f=delta.frames[n],positions=[];let p=0;
  while((p=forward.indexOf(f.before,p))>=0){positions.push(p);p+=f.before.length;}
  add("frame_before_pin:"+n,pinok(forward,f.before_pin));
  add("frame_occurrences_positions:"+n,positions.length===f.count&&eq(positions,f.positions));
  occurrences+=positions.length;forward=forward.split(f.before).join(f.after);
  add("frame_after_pin:"+n,pinok(forward,f.after_pin));
 }
 add("entire_source_forward",forward===source&&occurrences===20);
 let inverse=source;
 for(const f of [...delta.frames].reverse())inverse=inverse.split(f.after).join(f.before);
 add("entire_source_inverse",inverse===base);
 add("static_property_count",delta.static_delta.property_frames.length===11&&delta.static_delta.property_frame_count===11);
 const reconstructed=JSON.parse(JSON.stringify(bs));
 for(const f of delta.static_delta.property_frames){add("static_before:"+f.property,eq(reconstructed[f.property],f.before));reconstructed[f.property]=f.after;add("static_after:"+f.property,eq(st[f.property],f.after));}
 add("entire_static_forward",eq(reconstructed,st)&&JSON.stringify(reconstructed,null,2)+"\n"===get("source:STATIC_INPUTS.json"));
 const inverseStatic=JSON.parse(JSON.stringify(st));for(const f of [...delta.static_delta.property_frames].reverse())inverseStatic[f.property]=f.before;
 add("entire_static_inverse",eq(inverseStatic,bs)&&JSON.stringify(inverseStatic,null,2)+"\n"===get("ref:baseline/STATIC_INPUTS.json"));
 const changed=new Set(delta.static_delta.property_frames.map(x=>x.property));
 for(const k of Object.keys(bs).filter(k=>!changed.has(k)))add("literal_static_property:"+k,eq(bs[k],st[k]));
 const counts={modules:2,endpoints:3,native_stages:6,retained_providers:138,prospective_modules:140};
 add("scope_counts",eq(st.fixed_counts,counts)&&eq(bound.scope,counts)&&eq(contract.scope,counts)&&eq(api.scope,counts));
 add("runtime_static_source",st.source_core===cfg.runtime_core&&st.source_prefix===ref("ref:runtime/scope.json").path.replace(/\/scope.json$/,""));
 add("controller_pin",pinok(get("ref:runtime/prepare_next_history_gate.py"),st.controller_pin));
 add("scope_complete_literal",eq(st.scope_template,runtimeScope));
 add("full_inventory_complete_literal",eq(types,st.fullTypes)&&eq(types,j("ref:runtime/FULL_TYPE_INVENTORY.json"))&&eq(types,api.full_type_inventory));
 add("union_complete_pin",pinok(get("ref:runtime/PROVIDER_UNION138.json"),st.provider_union_pin));
 add("new_target_counts",types.new_module_count===2&&types.new_endpoint_count===3&&types.modules.length===2&&types.modules.reduce((s,m)=>s+m.endpoints.length,0)===3);
 let rawBytes=[];
 for(const m of types.modules){
  const short=m.module.split(".").pop(),as=auth.targets.find(t=>t.module===m.module),a=j("math:"+short+":api"),g=j("math:"+short+":genuine");
  const lean=get("math:"+short+":source"),audit=get("math:"+short+":audit");
  add("source_authority:"+short,as.source_origin_commit===ref("math:"+short+":source").commit&&as.audit_origin_commit===ref("math:"+short+":audit").commit&&pinok(lean,{bytes:as.source_bytes,sha256:as.source_sha256,git_blob:as.source_git_blob})&&pinok(audit,{bytes:as.audit_bytes,sha256:as.audit_sha256,git_blob:as.audit_git_blob}));
  add("strict_source_audit_aliases:"+short,a.source_origin===a.source_origin_commit&&a.audit_origin===a.audit_origin_commit&&g.source_origin===a.source_origin&&g.audit_origin===a.audit_origin&&a.source_origin===as.source_origin_commit&&a.audit_origin===as.audit_origin_commit);
  add("current_genuine:"+short,g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.checks_failed===0&&pinok(get("math:"+short+":genuine"),as.original_source_review)&&as.original_source_review.commit===ref("math:"+short+":genuine").commit);
  add("endpoint_lists:"+short,eq(m.endpoints,a.endpoints)&&eq(m.endpoints,g.endpoints)&&eq(m.endpoints,as.endpoints));
  for(const map of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types","argument_order","explicit_argument_counts"])add("complete_map:"+short+":"+map,eq(m[map],a[map])&&eq(m[map],g[map]));
  for(const ep of m.endpoints){
   const leaf=ep.split(".").pop(),start=lean.indexOf("theorem "+leaf),rawStart=start+("theorem "+leaf).length,end=lean.indexOf(":= by",rawStart);
   const raw=lean.slice(rawStart,end);rawBytes.push(pin(raw).bytes);
   add("raw_source_type:"+leaf,start>=0&&end>rawStart&&raw===m.raw_public_types[ep]);
   add("raw_audit_type:"+leaf,audit.includes("example"+raw+":=")&&raw===m.raw_expanded_types[ep]);
   add("full_trim_type:"+leaf,raw.trim()===m.full_public_types[ep]&&m.full_public_types[ep]===m.full_expanded_types[ep]);
   add("nine_explicit_callers:"+leaf,m.explicit_argument_counts[ep]===9&&m.argument_order[ep].length===9&&audit.includes(ep+" "+m.argument_order[ep].join(" ")));
  }
 }
 add("raw_type_byte_lengths",eq(rawBytes,[1168,3326,3338]));
 add("source_authority_current",auth.current_runtime_core===cfg.runtime_core&&auth.current_runtime_binding===cfg.runtime_binding&&auth.source_or_audit_changes===0);
 add("no_accepted_prefix_rebuilds",auth.removed_new_targets.length===5&&auth.removed_new_targets.every(x=>x.accepted_proof_replay_allowed===false)&&union.accepted_module_rebuilds===0&&union.accepted_module_replays===0);
 add("union_count_and_order",union.provider_count===138&&union.ready_provider_count===138&&union.providers.length===138&&union.order.length===138&&eq(union.order,union.providers.map(p=>p.module)));
 add("static_old_object_count",Object.keys(st.expectedOldObjects).length===138);
 for(const p of union.providers)add("retained_object:"+p.module,eq(st.expectedOldObjects[p.module],{bytes:p.object.bytes,sha256:p.object.sha256}));
 add("old133_object_map_literal",Object.keys(bs.expectedOldObjects).length===133&&Object.entries(bs.expectedOldObjects).every(([k,v])=>eq(st.expectedOldObjects[k],v)));
 add("current_admission_counts",admission.status==="ROOT_ADMITTED_RECEIVED_PROVIDER138"&&admission.previous_provider_count===133&&admission.retained_provider_count===138&&admission.new_provider_count===5&&admitted.providers.length===5);
 add("five_exact_admitted_names",eq(union.order.slice(-5),admission.admitted_modules)&&eq(union.order.slice(-5),batch.module_order)&&eq(union.order.slice(-5),descriptor.module_order));
 for(const p of admitted.providers){add("received_admitted_pair:"+p.module,eq(p.object,st.expectedOldObjects[p.module])&&eq(p.object,descriptor.providers[p.module].object));add("admitted_import_only:"+p.module,p.accepted_proof_replay_allowed===false&&p.status==="ROOT_ADMITTED_RECEIVED_ORIGINAL");}
 for(const [field,id] of [["custody_admission","ref:custody/ADMISSION.json"],["received_descriptor","ref:custody/VERIFIED_ORIGINALS.json"],["received_batch","ref:custody/VERIFIED_BATCH.json"],["current_union","ref:runtime/PROVIDER_UNION138.json"]]){
  add("custody_origin:"+field,pinok(get(id),auth[field])&&auth[field].commit===ref(id).commit&&auth[field].path===ref(id).path);
 }
 add("current_admission_final",auth.custody_admission_final==="4da81a15b92b9c8732f89d03170b090edb5cf9e9"&&contract.current_custody_admission_final===auth.custody_admission_final);
 const workflow=get("ref:runtime/research-serotine95-next-history.yml.txt");
 add("workflow_identity",workflow.includes("name: "+st.expected_workflow_name)&&workflow.includes("  "+st.expected_job_name+":")&&st.expected_workflow_path===".github/workflows/research-serotine95-next-history.yml");
 for(const [k,name] of Object.entries(st.expected_step_names))add("workflow_step:"+k,workflow.includes("name: "+name));
 add("five_freeze_fields",eq(st.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"])&&eq(st.freeze_fields,contract.freeze_fields));
 add("bounded_limits",st.parser_limits.max_log_bytes===32*1024*1024&&st.parser_limits.max_marker_bytes===1024*1024&&eq(st.parser_limits,contract.limits));
 add("literal_checker_stage",st.expectedCheckerSha256===bs.expectedCheckerSha256&&st.native_stage_pin.bytes===5290&&eq(st.native_stage_pin,bs.native_stage_pin));
 const wrapper=source.slice(25151);
 const required=[
 ["current_export","function verifyNextTwoReturnFrontierNativeTranscript(input, staticText, U)"],
 ["fixed_source",cfg.runtime_core],
 ["full_static_pin",bound.current_static_pin.sha256], 
 ["terminal_pin_exact_two_keys","{bytes:terminal.bytes,sha256:terminal.sha256}"],
 ["five_scope_only","only_five_activation_fields_changed"],
 ["preflight_restoration_before_native","native_events_require_completed_preflight_and_restoration"],
 ["bundle_uniqueness","at_most_one_original_bundle_marker"],
 ["bounded_markers","bounded_native_marker_lines"],
 ["global_validity","const valid = failures.length === 0 && base?.transcript_valid === true;"],
 ["invalid_clears_names","const verifiedNames = valid ? base.verified_accepted_modules : [];"],
 ["invalid_clears_accepted","const accepted = valid ? base.accepted.filter(row => verifiedNames.includes(row.module)) : [];"],
 ["accepted_no_custody","terminal_origin:suppliedOrigin, received_carrier:null"],
 ["success_two_six","base.verified_accepted_modules.length === 2 && base.native_stage_count === 6"],
 ["retained138","retained_provider_count:138"],
 ["full_apis_argument","fullTypes:fixed.fullTypes"],
 ["old_objects_argument","expectedOldObjects:fixed.expectedOldObjects"],
 ["no_native_processes","native_processes:0, accepted_proof_replays:0, ref_mutations:0"]
 ];
 for(const [name,needle] of required)add("wrapper_guard:"+name,wrapper.includes(needle));
 add("one_generic_call_site",(wrapper.match(/\bverifyNativeTranscript\s*\(/g)||[]).length===1);
 add("static_failure_before_generic",wrapper.indexOf('throw Error("Current static/original binding checks failed")')>=0&&wrapper.indexOf('throw Error("Current static/original binding checks failed")')<wrapper.indexOf("base = verifyNativeTranscript("));
 add("no_wrapper_io",!/\brequire\s*\(|\bfetch\s*\(|\bchild_process\b|\bexecSync\b|\breadFileSync\b/.test(wrapper));
 add("input_template_unarmed",eq(j("source:ORIGINAL_INPUT_TEMPLATE.json"),{schema:contract.input_schema,log:null,terminalPin:null,terminalOrigin:null,terminalCommit:null,identity:{head:null,run_id:null,job_id:null,run_attempt:null},originalMetadata:null,scope:null}));
 add("current_contract_schemas",contract.input_schema===st.schema.replace("-parser-static-v1","-original-input-v1")&&wrapper.includes(contract.input_schema)&&wrapper.includes(contract.result_schema)&&wrapper.includes(contract.wrapper_schema));
 add("parser_author_distinct",contract.parser_author==="Native117 /root/native117_retry"&&contract.runtime_author==="Serotine134 /root/verification_access"&&I.reviewer.agent==="/root/verification_access"&&I.reviewer.parser_author===false);
 add("participation_disclosed",I.reviewer.current_runtime_author===true&&I.reviewer.prior_generic_review_author===true);
 add("all_invocations_zero",Object.values(I.execution).every(v=>v===0)&&bound.parser_invocations===0&&bound.synthetic_parser_invocations===0&&bound.native_acceptance===false&&bound.actual_future_identity===null);
 add("root_future_authority",contract.one_shot_authority.includes("Root owns")&&contract.boundary.actual_parser_invocations===0&&contract.boundary.synthetic_parser_invocations===0);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-serotine134-next2-parser-current-source-checks-v1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failed,actual_parser_invocations:0,synthetic_parser_invocations:0};
}
module.exports={checkParserSource};
