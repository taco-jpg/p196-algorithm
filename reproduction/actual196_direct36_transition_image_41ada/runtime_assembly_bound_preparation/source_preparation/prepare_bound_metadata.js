function prepareImageActualBinding(x,H){
 const checks=[];function need(v,s){checks.push({check:s,pass:!!v});if(!v)throw Error(s);}
 const sort=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(sort):Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])]))):v;
 const canonical=v=>JSON.stringify(sort(v)), serialize=v=>JSON.stringify(sort(v),null,2)+"\n",same=(a,b)=>canonical(a)===canonical(b);
 const J=k=>JSON.parse(x.refs[k]);const descriptor=(path,raw)=>({path,bytes:H(raw).bytes,sha256:H(raw).sha256});
 const plan=JSON.parse(JSON.stringify(x.partialPlan)),spec={...x.partialSpec,acceptance_state:"FULL_PASS_EXISTING_EVIDENCE"};
 const layout=J("actual_evidence_layout.unbound.json"),available=J("available_evidence_manifest.unbound.json"),known=J("known_input_inventory.json"),contract=J("integration_review_contract.unbound.json"),enable=J("references/constructor_enablement.json");
 const rows=JSON.parse(JSON.stringify(x.partialRoles)),sourceRefs=JSON.parse(JSON.stringify(x.sourceRefs));
 for(const role of ["independent_acceptance","same_witness_integration_review"]){
  const pin=x.rootPins[role],raw=x.rootRaw[role],h=H(raw);need(h.sha256===pin.sha256&&h.bytes===pin.bytes,"Exact original Root "+role);
  rows[role]={path:layout.roles[role].path,bytes:pin.bytes,sha256:pin.sha256,transport:{kind:"raw",carrier:{path:"carriers/"+pin.git_blob,bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}}};
  sourceRefs[role]={commit:"fec215f8811691e0ca7ba8946378791f2fbf019f",prefix:"reproduction/actual196_profile_transition_image_41ada/independent_actual_acceptance",path:role==="independent_acceptance"?"independent_review.json":"same_Joint_native_integration_review.json",...pin};
 }
 const acceptance=JSON.parse(x.rootRaw.independent_acceptance),integration=JSON.parse(x.rootRaw.same_witness_integration_review);
 const selectors={};for(const k of ["status","primary_sha256","source_sha256","object_sha256","official_receipt_sha256","invocation_receipt_sha256"]){selectors[k]=[k];need(acceptance[k]===(k==="status"?"PASS_PROFILE_TRANSITION_IMAGE_ORIGINAL_FULL_ACCEPTANCE":spec[k]),"Original Root acceptance selector "+k);}
 const expectedIntegration=JSON.parse(JSON.stringify(contract.required_when_actual));
 for(const[k,v]of Object.entries({image_primary_sha256:spec.primary_sha256,image_object_sha256:spec.object_sha256,image_actual_acceptance_sha256:rows.independent_acceptance.sha256})){need(expectedIntegration[k]===null,"Only original null integration field "+k);expectedIntegration[k]=v;}
 need(same(expectedIntegration,integration),"Actual Root integration equals complete original contract with three exact identities");
 need(Object.keys(rows).length===16&&Object.values(rows).every(Boolean),"All sixteen original evidence roles");
 for(const[role,row]of Object.entries(rows)){need(row.path===layout.roles[role].path&&row.bytes>0&&row.bytes<=4194304&&row.transport.kind==="raw"&&row.sha256===row.transport.carrier.sha256&&row.bytes===row.transport.carrier.bytes,"Exact bounded original raw role "+role);}
 plan.image_spec=sort(spec);plan.image_files=sort(rows);
 plan.image_acceptance_review={file:rows.independent_acceptance,selectors,status:acceptance.status};
 plan.integration_review=rows.same_witness_integration_review;
 plan.status="BOUND_GENUINE_IMAGE_AND_INTEGRATION_READY_FOR_METADATA_COPY";
 plan.output_root="/tmp/p196_transition_image_runtime_assembly_97a49921_0001";
 const manifest=JSON.parse(JSON.stringify(available));
 manifest.specs=[sort(spec)];
 for(const[role,field]of Object.entries(enable.actual_role_to_proof_field)){need(manifest.proofs.transition_image[field]===null,"Original proof slot "+field);const row=rows[role];manifest.proofs.transition_image[field]={path:row.path,bytes:row.bytes,sha256:row.sha256};}
 manifest.proofs.transition_image.helper=layout.known_helper;
 manifest.actual_acceptance={path:rows.independent_acceptance.path,bytes:rows.independent_acceptance.bytes,sha256:rows.independent_acceptance.sha256};
 manifest.integration_review={path:rows.same_witness_integration_review.path,bytes:rows.same_witness_integration_review.bytes,sha256:rows.same_witness_integration_review.sha256};
 manifest.status="BOUND_ACTUAL_FULL_EVIDENCE";
 manifest.payloads=[...known.evidence,...Object.values(rows)].map(row=>({path:row.path,bytes:row.bytes,sha256:row.sha256})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 need(manifest.payloads.length===34&&new Set(manifest.payloads.map(r=>r.path)).size===34,"Exact unique 34 payloads");
 const PROOF="dfa196_search/profile_transition_image_proof",MANIFEST=PROOF+"/frozen_evidence_manifest.json",GUARD="dfa196_search/profile_transition_image_gate.py",BINDING="dfa196_search/direct36_transition_image_binding.unbound.json",DRIVER="dfa196_search/run_actual196_direct36_transition_image.py";
 const manifestRaw=serialize(manifest);let guard=x.refs["references/runtime_guard.py.template"];
 const guardOriginal=guard,gedits=[],dedits=[];
 function replace(raw,before,after,label,edits){need(before!==after&&raw.split(before).length===2&&!raw.includes(after),"Unique source binding "+label);const out=raw.replace(before,after);need(out.replace(after,before)===raw,"Exact single inverse "+label);edits.push({label,before,after,occurrences:1,before_sha256:H(raw).sha256,after_sha256:H(out).sha256});return out;}
 for(const[k,v]of Object.entries({FROZEN_MANIFEST_SHA256:H(manifestRaw).sha256,FROZEN_MANIFEST_BYTES:H(manifestRaw).bytes,ACTUAL_ACCEPTANCE_SHA256:rows.independent_acceptance.sha256,ACTUAL_ACCEPTANCE_STATUS:acceptance.status,INTEGRATION_REVIEW_SHA256:rows.same_witness_integration_review.sha256})){
  guard=replace(guard,k+" = None\n",k+" = "+(typeof v==="number"?String(v):JSON.stringify(v))+"\n","guard/"+k,gedits);
 }
 const blocks=[...guard.matchAll(/SPECS = json\.loads\(r'''[\s\S]*?'''\)/g)];need(blocks.length===1,"Unique original specification block");
 guard=replace(guard,blocks[0][0],"SPECS = json.loads(r'''"+JSON.stringify([sort(spec)],null,2)+"''')","guard/SPECS",gedits);
 let inverse=guard;for(const e of [...gedits].reverse())inverse=inverse.replace(e.after,e.before);need(inverse===guardOriginal,"Complete six-edit guard inverse");
 const runtime={schema:"p196-transition-image-runtime-pin-v1",status:"FULL_KERNEL_PASS",project:"ProfileTransitionImage",module_count:1,endpoint_count:4,states:36,order:"existing-strengthened-then-image-definitions-input-output-projections",runtime_accepted:true,guard:descriptor(GUARD,guard),evidence_manifest:descriptor(MANIFEST,manifestRaw)};
 const originalBinding=J("references/core_binding.json"),binding=JSON.parse(JSON.stringify(originalBinding)),mutable=enable.future_binding_allowed_fields;
 need(same(mutable,["status","actual_Lean_verification","actual_image_evidence","accepted_image_runtime_guard","final_native_execution_review"]),"Exact five allowed binding slots");
 const remainder=Object.fromEntries(Object.entries(originalBinding).filter(([k])=>!mutable.includes(k)));
 need(H(canonical(remainder)).sha256==="21c03624d81d36fce6598a0f6a4b878ae361af2f52ce09662c0dbcfd2897c859","Exact inherited binding remainder");
 binding.status="BOUND_ACTUAL_IMAGE_ONE_MODULE_FOUR_ENDPOINTS";
 binding.actual_image_evidence=Object.fromEntries(Object.entries(rows).map(([role,row])=>[role,{path:row.path,bytes:row.bytes,sha256:row.sha256}]));
 binding.actual_Lean_verification=binding.actual_image_evidence.primary_report;binding.accepted_image_runtime_guard=runtime;
 need(binding.final_native_execution_review===null,"Final native execution review remains external");
 const recoveredBinding=JSON.parse(JSON.stringify(binding));for(const k of mutable)recoveredBinding[k]=originalBinding[k];need(same(recoveredBinding,originalBinding),"Exact binding metadata inverse");
 const bindingRaw=serialize(binding);let driver=x.refs["references/core_driver.py.txt"];const driverOriginal=driver;
 const replacements={transition_image_gate_guard:H(guard).sha256,transition_image_binding:H(bindingRaw).sha256};
 need(enable.future_driver_edits.length===2,"Only two reviewed driver hash edits");
 for(const row of enable.future_driver_edits){need(row.actual_sha256===null&&Object.hasOwn(replacements,row.key),"Original driver literal remains unbound "+row.key);
  const before="    '"+row.key+"': ('"+row.path+"', '"+row.old_sha256+"'),\n";
  const after="    '"+row.key+"': ('"+row.path+"', '"+replacements[row.key]+"'),\n";
  driver=replace(driver,before,after,"constructor/"+row.key,dedits);
 }
 inverse=driver;for(const e of [...dedits].reverse())inverse=inverse.replace(e.after,e.before);need(inverse===driverOriginal,"Complete two-edit driver inverse");
 const generated={
  runtime_manifest:{entry:descriptor(MANIFEST,manifestRaw),raw:manifestRaw},
  guard:{entry:descriptor(GUARD,guard),raw:guard},
  binding:{entry:descriptor(BINDING,bindingRaw),raw:bindingRaw},
  driver:{entry:descriptor(DRIVER,driver),raw:driver},
  pin:{entry:descriptor("image_binding/runtime_pin.json",serialize(runtime)),raw:serialize(runtime)}
 };
 plan.expected_generated=Object.fromEntries(Object.entries(generated).map(([k,v])=>[k,v.entry]));
 need(plan.actual_copy===null&&plan.native_query===null&&plan.native_enablement_context===null,"No fabricated actual copy or query");
 const planRaw=serialize(plan),runnerOriginal=x.runner;
 const runnerEdits=[];const runner=replace(runnerOriginal,"FINAL_PLAN_SHA256 = None\n","FINAL_PLAN_SHA256 = '"+H(planRaw).sha256+"'\n","assembler/FINAL_PLAN_SHA256",runnerEdits);
 need(H(runnerOriginal).sha256==="b9f4b99aa0ca4f62fa982b07eed43679f76dec167bcb311734665fbe53213ecf","Accepted assembler template exact");
 const allRows=[...known.core_sources,...known.evidence,...Object.values(rows)],carriers={};
 for(const row of allRows){need(row.transport.kind==="raw","Every original input uses existing raw Git carrier");const c=row.transport.carrier;if(carriers[c.path])need(same(carriers[c.path],c),"Identical shared original carrier");else carriers[c.path]=c;}
 const corePaths=new Set(known.core_sources.map(r=>r.path)),additions=manifest.payloads.filter(r=>!corePaths.has(r.path));
 need(known.core_sources.length===388&&388+additions.length+1===414,"Expected 414 source files");
 need(manifest.payloads.length+6===40,"Expected forty-file metadata copy contract");
 return {plan,planRaw,runner,generated,manifest,spec:sort(spec),runtime,binding,rows,sourceRefs,carriers,
  derivation:{guard:gedits,driver:dedits,runner:runnerEdits,binding_allowed_fields:mutable,binding_remainder_sha256:H(canonical(remainder)).sha256,all_inverses_exact:true,final_native_review_external:true},
  checks:{schema:"p196-transition-image-actual-runtime-binding-source-checks-v1",status:"PASS_BOUND_ORIGINAL_IMAGE_EVIDENCE_SOURCE_ONLY",checks,check_count:checks.length,original_roles:16,known_core_sources:388,expected_final_sources:414,expected_copy_files:40,source_groups:55,unique_raw_carriers:Object.keys(carriers).length,original_root_acceptance_sha256:rows.independent_acceptance.sha256,original_integration_sha256:rows.same_witness_integration_review.sha256,metadata_copy_calls:0,guard_calls:0,subject_calls:0,proof_calls:0,control_calls:0,native_queries:0,actual_metadata_copy:null,actual_native_query:null}
 };
}
