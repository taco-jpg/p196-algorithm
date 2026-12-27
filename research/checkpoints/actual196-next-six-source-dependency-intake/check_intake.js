function checkNextIntake(I,O,H) {
const checks=[],C=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
const imports=s=>(s.match(/^import .+$/gm)||[]).map(x=>x.slice(7).trim());
const R=I.records,base=JSON.parse(R.base104.body);
function args(type){let i=0,out=[];while(i<type.length){while(/\s/.test(type[i]||""))i++;if(type[i]!=="("&&type[i]!=="{")break;const open=type[i],close=open==="("?")":"}",start=++i;let depth=1;for(;i<type.length&&depth;i++){if(type[i]===open)depth++;if(type[i]===close)depth--;}if(depth)throw Error("Caller balance");const s=type.slice(start,i-1),colon=s.indexOf(":");if(colon<0)throw Error("Caller type");out.push(...s.slice(0,colon).trim().split(/\s+/));}return out;}
C("six_current_sources",O.targets.length===6);
C("eight_complete_endpoints",O.typeRows.reduce((n,r)=>n+r.endpoints.length,0)===8);
C("literal_base104",O.files["inherited/PROVIDER_UNION104.json"]===R.base104.body&&base.providers.length===104);
C("base104_rows_order_unchanged",equal(O.providers.slice(0,104),base.providers));
for(const [key,r]of Object.entries(R)){
 C("whole_input_pin:"+key,pinEq(H(r.body),r.pin));
 const p=I.original_path_bindings[key],meta=I.original_api_commits[r.origin.commit],parts=r.origin.path.split("/");
 let current=meta.tree.sha,valid=p.commit===r.origin.commit&&p.path===r.origin.path&&p.root_tree===current&&p.path_chain.length===parts.length;
 p.path_chain.forEach((e,i)=>{valid=valid&&e.parent_tree_sha===current&&e.path===parts[i]&&(i+1===parts.length?e.mode==="100644"&&e.type==="blob":e.mode==="040000"&&e.type==="tree");current=e.sha;});
 C("actual_original_path:"+key,valid&&current===r.pin.git_blob&&p.leaf.sha===r.pin.git_blob&&p.leaf.size===r.pin.bytes);
}
for(const [index,t]of O.targets.entries()){
 const c=I.candidates[index],r=JSON.parse(R[c.role+":review"].body),s=R[c.role+":source"].body,a=R[c.role+":audit"].body;
 C("genuine_schema_and_pass:"+c.role,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.native_acceptance===false);
 const fm=I.original_api_commits[c.final];C("actual_genuine_final:"+c.role,fm.sha===c.final&&fm.parents.length===1&&fm.parents[0].sha===c.report);
 for(const role of ["source","audit"]){const p=r[role],v=R[c.role+":"+role],aliases=["git_blob","git_blob_sha1"].filter(k=>k in p).map(k=>p[k]);C("exact_authority:"+c.role+":"+role,p.commit===v.origin.commit&&p.path===v.origin.path&&p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256&&aliases.length>0&&aliases.every(x=>x===v.pin.git_blob));C("literal_copy:"+c.role+":"+role,O.files[t[role+"_file"]]===v.body);}
 C("literal_genuine_report:"+c.role,O.files[t.review_file]===R[c.role+":review"].body);
 C("literal_imports:"+c.role,equal(imports(s),r.direct_imports)&&equal(t.imports,r.direct_imports));
 C("audit_imports_current_module:"+c.role,equal(imports(a),[r.module]));
 C("public_theorem_count:"+c.role,(s.match(/^theorem\s+/gm)||[]).length===r.endpoints.length);
 C("full_audit_example_count:"+c.role,(a.match(/^example\b/gm)||[]).length===r.endpoints.length);
 for(const e of r.endpoints){const n=e.split(".").pop(),raw=r.raw_public_types[e],araw=r.raw_expanded_types[e];C("literal_full_source_type:"+e,s.includes("theorem "+n+raw+":="));C("literal_full_audit_type:"+e,a.includes("example"+araw+":="));C("source_audit_type_equal:"+e,raw===araw&&raw.trim()===r.full_public_types[e]&&araw.trim()===r.full_expanded_types[e]);C("complete_callers:"+e,equal(args(raw),r.argument_order[e])&&args(raw).length===r.explicit_argument_counts[e]);}
 const prints=[...s.matchAll(/^#print axioms (\S+)$/gm)],ns=s.indexOf("namespace "+r.module),end=s.lastIndexOf("end "+r.module);
 C("selected_source_axiom_commands:"+c.role,prints.length===r.endpoints.length&&prints.every(m=>r.endpoints.includes(m[1])||(m.index>ns&&m.index<end&&r.endpoints.includes(r.module+"."+m[1]))));
 C("strict_source_options:"+c.role,/^set_option autoImplicit false$/m.test(s)&&/^set_option Elab.async false$/m.test(s));
 C("no_unproved_source_placeholder:"+c.role,!/\b(sorry|admit)\b/.test(s)&&!/^\s*axiom\s/m.test(s));
 C("unselected_pending_source:"+c.role,t.source_native_status==="PENDING"&&t.selected_for_native===false&&!t.source_edited&&!t.audit_edited);
}

const names=new Set(O.providers.map(x=>x.module)),targets=new Set(O.targets.map(x=>x.module));
C("ten_distinct_accepted_additions",O.acceptedRows.length===10&&names.size===114&&O.providers.length===114);
C("accepted_providers_excluded_from_targets",O.targets.every(t=>!names.has(t.module)));
C("only_six_new_transport_slots_pending",O.acceptedRows.filter(x=>x.carrier===null).length===6);
const a4=JSON.parse(R.accepted4.body),a2=JSON.parse(R.accepted2.body),d174=JSON.parse(R.received174.body),map3=JSON.parse(R.existing3.body);
C("actual_four_acceptances",a4.accepted.length===4&&a4.whole_cohort_acceptance===false);
C("actual_two_acceptances",a2.accepted.length===2&&a2.accepted_module_count===2&&a2.accepted_endpoint_count===2&&a2.checks_failed===0);
C("native_partitions_preserved",a4.partition.failed.length===1&&a2.partition.failed.length===1&&a2.partition.unattempted.length===2);
for(const p of O.acceptedRows){
 const rec=R["accepted_source:"+p.module],pin=H(rec.body),aliases=[p.source.git_blob,p.source.git_blob_sha1].filter(x=>x!==undefined);
 C("accepted_source_pin:"+p.module,pin.bytes===p.source.bytes&&pin.sha256===p.source.sha256&&aliases.length>0&&aliases.every(x=>x===pin.git_blob));
 C("accepted_source_imports:"+p.module,equal(imports(rec.body),p.imports));
 C("accepted_source_copy:"+p.module,O.files[p.source_file]===rec.body);
 C("exact_object_pin:"+p.module,Number.isInteger(p.object.bytes)&&p.object.bytes>0&&/^[0-9a-f]{64}$/.test(p.object.sha256));
 C("no_object_or_proof_access:"+p.module,p.object_body_read===false&&p.restoration_verified_in_this_intake===false);
 if(p.carrier===null){const a=[...a4.accepted,...a2.accepted].find(x=>x.module===p.module);
  C("actual_standalone_record:"+p.module,!!a&&equal(a,p.accepted_record)&&a.status==="STANDALONE_ACCEPTED_MODULE"&&a.source_bytes===pin.bytes&&a.source_sha256===pin.sha256&&equal(a.object,p.object));
  C("three_original_PASS_receipts:"+p.module,a.stage_receipts.length===3&&a.stage_receipts.every(x=>x.status==="PASS"&&/^[0-9a-f]{64}$/.test(x.sha256)));
  C("unchanged_null_canonical_key:"+p.module,a.canonical_replay_key===null&&a.trace===null&&p.accepted_key===null);
 }
}
C("received174_actual_v2_descriptor",d174.schema==="p196-verified-original-modules-receiving-v2"&&d174.status==="VERIFIED"&&d174.module_order.length===1&&Object.keys(d174.carrier.members).length===10&&d174.received_original_requests===1&&d174.accepted_proof_processes===0);
C("existing_three_metadata_routes_preserved",map3.modules.length===3&&O.acceptedRows.slice(7).every(p=>equal(p.route,map3.modules.find(x=>x.module===p.module)))&&O.files["evidence/EXISTING_THREE_TRANSPORT_MAP.json"]===R.existing3.body);
C("original904_audit_literal",R["one_nine_twelve:original_audit"].body===R["one_nine_twelve:audit"].body);
C("distinct_oldest_audit_authority",O.targets.find(t=>t.role==="oldest").audit.commit==="e75e27fbadb44adb19c05d6ad33da3aaecac18fe");
const all=new Map([...O.providers,...O.targets].map(x=>[x.module,x])),order=O.closure.project_order;
C("unique_120_node_project",all.size===120&&order.length===120&&new Set(order).size===120);
for(const [m,row]of all)for(const d of row.imports)C("topological_dependency:"+m+"<-"+d,d==="Std"||(all.has(d)&&order.indexOf(d)<order.indexOf(m)));
C("candidate_order_is_topological",O.targets.every((t,i)=>t.imports.every(d=>!targets.has(d)||O.targets.findIndex(x=>x.module===d)<i)));
C("exact_primary_chain",O.targets[1].imports.includes(O.targets[0].module)&&O.targets[2].imports.includes(O.targets[1].module)&&O.targets[3].imports.includes(O.targets[2].module));
C("closure_counts",O.closure.computed_provider_count===114&&O.closure.computed_provider_source_object_files===228&&O.closure.proposed_module_count===6&&O.closure.proposed_full_endpoint_count===8&&O.closure.proposed_native_stage_count===18&&O.closure.computed_project_node_count===120);
C("no_unresolved_imports",O.direct.every(r=>r.imports.every(x=>x.classification!=="UNRESOLVED"))&&O.closure.unresolved_imports.length===0);
const readiness=JSON.parse(O.files["READINESS.json"]),req=JSON.parse(O.files["RECEIVING_REQUIREMENTS.json"]);
C("runtime_and_activation_unbound",readiness.current_native_candidate===null&&readiness.frozen_module_count===null&&readiness.frozen_provider_count===null&&readiness.controls===null&&readiness.workflow===null&&readiness.activation_base===null&&!readiness.receiver_ready&&!readiness.restoration_ready);
C("receiver_exact_six_protocol",req.receiver.bundle_count===2&&req.receiver.module_count===6&&req.receiver.full_endpoint_count===8&&req.receiver.member_count===48&&req.receiver.descriptor_schema==="p196-verified-original-modules-receiving-v2"&&req.receiver.actual_batch===null&&req.receiver.actual_descriptors===null);
C("large_exact_object_bound_obligation",req.largest_new_object_bytes===4572216&&req.largest_new_object_bytes>4*1024*1024);
C("no_new_original_acquisition",req.new_requests_by_this_intake===0&&!req.gate_original_acquisition&&req.accepted_proof_replays===0);
C("optional_source_excluded",!readiness.optional_source_included&&!all.has(I.optional_source.module)&&I.optional_source.selected===false);
C("only_data_source_files",!Object.keys(O.files).some(x=>x.endsWith(".py")||x.endsWith(".yml")||x.startsWith(".github/")));
C("all_action_counters_zero",Object.values(I.operations).every(x=>x===0));
const failed=checks.filter(x=>!x.pass);
return {schema:"p196-next-six-source-intake-checks-v1",status:failed.length?"FAIL":"PASS",passed:checks.length-failed.length,failed:failed.length,checks,source_modules:6,full_endpoints:8,computed_metadata_provider_count:114,frozen_provider_count:null,native_selection:null,qualification:"Fresh source/metadata checks only. Prior mathematical checkers, accepted proofs and original native parsers are not executed."};
}
