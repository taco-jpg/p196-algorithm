(function VerifyFifthAppend02(input,texts,H,G,P,derive){
 const checks=[];const ck=(label,pass,evidence=null)=>checks.push({label,pass:!!pass,evidence});
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),T=k=>texts[input.pins[k].git_blob],J=k=>JSON.parse(T(k));
 const clone=x=>JSON.parse(JSON.stringify(x));
 for(const[k,p]of Object.entries(input.pins)){ck("input.full."+k,typeof T(k)==="string");if(typeof T(k)!=="string")throw Error("Missing ordinary "+k);ck("input.identity."+k,eq(G.textPin(T(k)),p));}
 function diff(a,b,path=[]){if(eq(a,b))return[];if(a&&b&&typeof a==="object"&&typeof b==="object"&&Array.isArray(a)===Array.isArray(b)){return [...new Set([...Object.keys(a),...Object.keys(b)])].sort().flatMap(k=>diff(a[k],b[k],[...path,Array.isArray(a)?Number(k):k]));}return[{path,before:a,after:b}];}
 const oldW=T("wrapper_before"),w=T("wrapper"),oldF=T("workflow_before"),f=T("workflow"),oldO=J("outer_before"),o=J("outer"),inv=J("inverse"),profile=J("profile"),plan=J("append_plan"),api=J("api"),oldAPI=J("baseline_api"),rt=J("runtime"),contract=J("contract");
 const gi=J("generator_inputs"),made=derive(gi,texts,H,G,P);
 for(const role of ["wrapper","outer","workflow"])ck("generator.exact."+role,made[role]===T(role));
 ck("generator.complete_inverse",eq(made.inverse,inv));
 ck("inverse.wrapper_groups",eq(inv.wrapper.spans.map(x=>x.name),["BRANCH","WORKFLOW","OUTPUT_TRANSPORT","HELPERS","APPEND_CONTROL","APPEND_PROFILE","PLAN_STATIC"]));
 ck("inverse.workflow_groups_regions",inv.workflow.groups.length===6&&inv.workflow.spans.length===12);
 for(const [role,before,after]of[["wrapper",oldW,w],["workflow",oldF,f]]){const x=inv[role];ck("inverse.before_pin."+role,eq(x.before,input.pins[role+"_before"]));ck("inverse.after_pin."+role,eq(x.after,input.pins[role]));let fw=before,bw=after;
 for(const s of [...x.spans].sort((a,b)=>b.before_start_utf16-a.before_start_utf16)){ck("inverse.before_span."+role+"."+s.before_start_utf16,before.slice(s.before_start_utf16,s.before_end_utf16)===s.before);fw=fw.slice(0,s.before_start_utf16)+s.after+fw.slice(s.before_end_utf16);}
 for(const s of [...x.spans].sort((a,b)=>b.after_start_utf16-a.after_start_utf16)){ck("inverse.after_span."+role+"."+s.after_start_utf16,after.slice(s.after_start_utf16,s.after_end_utf16)===s.after);bw=bw.slice(0,s.after_start_utf16)+s.before+bw.slice(s.after_end_utf16);}
 ck("inverse.full_forward."+role,fw===after);ck("inverse.full_reverse."+role,bw===before);}
 ck("inverse.outer_complete",inv.outer.before_text===T("outer_before")&&inv.outer.after_text===T("outer")&&eq(inv.outer.json_leaf_changes,diff(oldO,o))&&inv.outer.json_leaf_changes.length===8);
 const c=n=>P.extract(w,n).value,oc=n=>P.extract(oldW,n).value;
 const oldProfile=oc("APPEND_PROFILE");
 const expectedProfileDiff=[{path:["fifth","expected_complete_record","provenance","native_source_binding","base_commit"],before:"8a4befbde3cb808e83ac470d0ae6cdf4e139331d",after:"d788998ed6ac44d7ec5c3549ab48990e47ec417d"},{path:["fifth","expected_complete_record","provenance","original_source_binding","options",0],before:"set_option autoImplicit False",after:"set_option autoImplicit false"},{path:["fifth","expected_complete_record","provenance","original_source_binding","options",1],before:"set_option Elab.async False",after:"set_option Elab.async false"}];
 ck("profile.three_exact_leaf_changes",eq(diff(oldProfile,profile),expectedProfileDiff)&&eq(inv.embedded_profile_delta,expectedProfileDiff));
 ck("profile.embedded_exact_current",eq(c("APPEND_PROFILE"),profile));
 const outerStatic=clone(o);delete outerStatic.runner;ck("outer.exact_PLAN_STATIC",eq(c("PLAN_STATIC"),outerStatic));
 ck("outer.runner_pin",o.runner.sha256===input.pins.wrapper.sha256&&o.runner.bytes===input.pins.wrapper.bytes);
 ck("workflow.outer_digest",f.includes(input.pins.outer.sha256)&&!f.includes(input.pins.outer_before.sha256));
 ck("subject.branch",c("BRANCH")===o.branch&&o.branch===gi.branch&&gi.branch==="research/e8-fifth-after-sixth625-intake02");
 ck("subject.workflow",c("WORKFLOW")===o.workflow_path&&o.workflow_path===gi.workflow_path);
 for(const n of ["SOURCE","SOURCE_TREE","SOURCE_PLAN_SHA","SOURCE_PLAN_BYTES","BUNDLE_SHA","BUNDLE_BYTES","BASE","BASE_TREE","NATIVE_GATE","PARENT_INTAKE","RESULT_INTAKE","CURRENT_RESULT_INTAKE","PARENT","OUTPUT_PARENT","OUTPUT_PARENT_ANCESTRY","INPUT_TRANSPORT","LIMITS","EXPECTED_RESULT","VALIDATION_RESULT","TARGET_ORDER","ACCEPTED_TARGET_ORDER","CONTROL_PREFIX","RESULT_PREFIX","ORIGINAL_RESULT_FILE"])ck("constant.preserved."+n,eq(c(n),oc(n)));
 ck("constant.current_validator279f",c("CURRENT_RESULT_INTAKE")===input.pins.validator.sha256);
 ck("constant.old_parent_result_c6b",c("PARENT_INTAKE")===input.pins.historical_c6.sha256&&c("RESULT_INTAKE")===input.pins.historical_c6.sha256);
 ck("transport.input39b_unchanged",c("INPUT_TRANSPORT")===input.pins.input_transport.sha256);
 ck("transport.output6cc3",c("OUTPUT_TRANSPORT")===input.pins.output_packer.sha256);
 ck("adapter.exact_PLAN_FIXED",eq(P.extract(T("adapter"),"PLAN_FIXED").value,Object.fromEntries(Object.entries(plan).filter(([k])=>k!=="intake_sha256"))));
 ck("adapter.plan_current_digest",plan.intake_sha256===input.pins.adapter.sha256);
 ck("adapter.profile_current_digest",plan.composition_profile.sha256===input.pins.profile.sha256&&plan.composition_profile.bytes===input.pins.profile.bytes);
 ck("adapter.prior279f",eq(P.extract(T("adapter"),"PRIOR_BINDING").value,input.pins.validator));
 const hist=P.extract(T("adapter"),"HISTORY_BINDINGS").value;
 ck("adapter.history_c6",eq(hist["intake_after_scalar_moving622_c6b42d5_history.py"],input.pins.historical_c6));
 ck("adapter.history_c458",eq(hist["intake_after_scalar_moving622_c458_history.py"],input.pins.historical_c458));
 ck("adapter.logical_SELF_PATH",P.extract(T("adapter"),"SELF_PATH").value===plan.intake_path&&plan.intake_path===rt.additional_canonical_adapter_alias.path&&rt.additional_canonical_adapter_alias.pin.git_blob===input.pins.adapter.git_blob);
 ck("packer.current_digest",P.extract(T("output_packer"),"INTAKE_SHA").value===input.pins.adapter.sha256&&P.extract(T("output_packer"),"INTAKE_PATH").value===plan.intake_path);
 ck("packer.only_original_reviewed_delta",T("output_packer")===T("output_packer_before").replace(input.pins.adapter_before.sha256,input.pins.adapter.sha256));
 const rolePins={wrapper:"wrapper",adapter:"adapter",output_transport:"output_packer",result_assembler:"result_assembler",validator:"validator",transport:"input_transport",parent_assembler:"parent_assembler",base_content:"base_content",base_assembler:"base_assembler",storage:"storage"};
 for(const body of api.bodies){const before=oldAPI.bodies.find(x=>x.role===body.role),t=T(rolePins[body.role]);ck("api.source."+body.role,body.complete_source===t&&eq(body.pin,G.textPin(t)));ck("api.declaration_count."+body.role,body.declarations.length===before.declarations.length);
  const names=(t.match(/^[ \t]*def [A-Za-z_]\w*\(/gm)||[]).map(s=>s.trim().slice(4).split("(")[0]);ck("api.all_definitions."+body.role,eq(names,body.declarations.map(x=>x.name)));
  for(let i=0;i<body.declarations.length;i++){const d=body.declarations[i],old=before.declarations[i],label=body.role+"."+d.name+"."+i;
   ck("api.full_body."+label,d.definition===old.definition&&t.slice(d.start_utf16,d.end_utf16)===d.definition&&eq(G.textPin(d.definition),d.definition_pin));
   ck("api.header."+label,d.header===old.header&&t.slice(d.start_utf16,d.header_end_utf16).trimEnd()===d.header&&eq(G.textPin(t.slice(d.start_utf16,d.header_end_utf16)),d.header_pin));
   ck("api.header_containment."+label,d.start_utf16<d.header_end_utf16&&d.header_end_utf16<=d.end_utf16);
   ck("api.line."+label,t.slice(0,d.start_utf16).split("\n").length===d.start_line_1based);
  }}
 const wb=api.bodies.find(x=>x.role==="wrapper");ck("api.wrapper31_plus3",wb.declarations.filter(d=>d.top_level).length===31&&wb.declarations.length===34);
 ck("api.source_side56",api.bodies.find(x=>x.role==="adapter").declarations.length+api.bodies.find(x=>x.role==="output_transport").declarations.length===56);
 for(const b of api.historical_full_bodies)ck("api.historical_full."+b.pin.git_blob,eq(G.textPin(b.complete_source),b.pin));
 const required=J("required104"),carry=J("carry_map"),parent=J("sixth_map"),fifth=J("fifth_map"),module=profile.module,sixth=profile.sixth_module;
 ck("records.map_counts",Object.keys(carry).length===624&&Object.keys(parent).length===625&&Object.keys(fifth).length===625);
 ck("records.different_actual_contexts",!Object.hasOwn(parent,module)&&Object.hasOwn(parent,sixth)&&!Object.hasOwn(carry,sixth));
 for(const[name,r]of Object.entries(carry)){ck("record.original624_parent."+name,eq(parent[name],r));ck("record.original624_fifth."+name,eq(fifth[name],r));}
 ck("record.exact_fifth_expected",eq(fifth[module],profile.fifth.expected_complete_record)&&fifth[module].endpoints.length===2);
 ck("record.original_source_plan_preserved",J("original_source_plan").base_commit==="8a4befbde3cb808e83ac470d0ae6cdf4e139331d"&&J("native_packet").base_commit==="d788998ed6ac44d7ec5c3549ab48990e47ec417d");
 ck("required104.count",required.count===104&&Object.keys(required.records).length===104);
 for(const[name,r]of Object.entries(required.records)){ck("required104.original."+name,eq(carry[name],r));ck("required104.parent."+name,eq(parent[name],r));ck("required104.fifth."+name,eq(fifth[name],r));}
 ck("native.original518",Object.keys(rt.source_checkout.tracked_inputs).length===518&&eq(rt.source_checkout.tracked_inputs,J("native_packet").tracked_inputs));
 ck("native.LOCAL_not_remote",rt.source_checkout.never_remote_get===true&&rt.local_source_commit_or_tree_reads===0);
 const sparse=f.slice(f.indexOf("sparse-checkout: |")).split("\n").slice(1);const paths=[];for(const line of sparse){if(/^            \//.test(line))paths.push(line.trim().slice(1));else break;}
 ck("checkout.exact_sparse_paths",eq([...paths].sort(),rt.rows.map(r=>r.path).sort())&&paths.length===146);
 ck("checkout.no_duplicate_path",new Set(rt.rows.map(r=>r.path)).size===146);
 for(const [sha,node]of Object.entries(rt.parent_resolution.nodes))ck("checkout.parent_node."+sha,node.sha===sha&&node.truncated===false&&G.treeHash(node.tree)===sha);
 for(const r of rt.rows){const inherited=rt.parent_resolution.leaves[r.path];if(inherited){ck("checkout.inherited."+r.path,inherited.sha===r.pin.git_blob&&inherited.mode===r.mode&&inherited.type===r.type&&inherited.size===r.pin.bytes);}
 else ck("checkout.new_ordinary."+r.path,rt.parent_resolution.missing.some(x=>x.path===r.path)&&r.opaque_existing_body===false);
 if(!r.opaque_existing_body){const s=texts[r.pin.git_blob];ck("checkout.ordinary_body."+r.path,typeof s==="string"&&eq(G.textPin(s),r.pin));}}
 const byPath=new Map(rt.rows.map(r=>[r.path,r])),helperObjects=[o.runner,...Object.values(o.helpers),...Object.values(o.append_intake),o.actual_parent_plan,o.result_intake.plan,o.original_intake.plan,...Object.values(o.approvals)];
 for(const x of helperObjects){const r=byPath.get(x.path);ck("checkout.helper_contract."+x.path,!!r&&r.pin.sha256===x.sha256&&r.pin.bytes===x.bytes);}
 for(const k of ["composition_profile","required_evidence","fifth_acceptance","parent_acceptance","validation_plan"]){const x=plan[k],r=byPath.get(x.path);ck("checkout.append_reference."+k,!!r&&r.pin.sha256===x.sha256&&r.pin.bytes===x.bytes);}
 const dir=JSON.parse(/^DIRECTORY_REL=(.+)$/m.exec(T("result_assembler"))[1]);ck("checkout.reassembler_fixed_directory",dir===o.artifacts.original_result.directory.path&&byPath.get(dir).pin.sha256===o.artifacts.original_result.directory.sha256);
 ck("runtime.no_opaque_reads",rt.opaque_body_reads===0&&rt.opaque_accepted_runtime_body_reads===0);
 ck("runtime.source_side55",rt.source_side_installation.files.length===55);
 for(const row of rt.source_side_installation.files)ck("source_side.full_install."+row.path,typeof texts[row.pin.git_blob]==="string"&&eq(G.textPin(texts[row.pin.git_blob]),row.pin));
 ck("contract.all11",contract.obligations.length===11&&eq(contract.obligations.map(x=>({key:x.key,requirement:x.requirement})),J("source_contract").obligations));
 for(const q of contract.obligations)ck("contract.binding."+q.key,Array.isArray(q.current_binding)&&q.current_binding.length>0);
 ck("contract.actual626_null",contract.actual626===null&&rt.actual626===null&&api.logical_scope.expected_output626==="NULL_UNTIL_ROOT_EXECUTION_AND_ADMISSION");
 ck("workflow.receipt_key",f.includes("original_fifth_native_retried=False"));
 ck("workflow.no_native_actions",f.includes("proof_actions=0,runtime_downloads=0")&&f.includes("if: always()"));
 ck("workflow.timeout_list_exact",eq(f.match(/timeout-minutes:\s*\d+/g),oldF.match(/timeout-minutes:\s*\d+/g)));
 ck("workflow.new_artifact_subject",f.includes("name: e8-fifth-after-sixth625-intake02-receipt-")&&f.includes("name: e8-fifth-after-sixth625-intake02-"+String.fromCharCode(36)+"{{"));
 ck("resources.exact_plan_profile",eq(plan.limits,J("append_plan_before").limits)&&eq(profile.limits,J("profile_before").limits)&&eq(profile.storage,J("profile_before").storage));
 ck("root.source_adoption_only",J("source_root_adoption").actual626===null&&J("source_root_adoption").mathematical_credit===0);
 ck("unselected.future_dispatcher",api.unselected_historical_dispatcher.selected===false&&!rt.rows.some(r=>r.pin.git_blob==="16ab05f6fe34a8a8cd47c996720e5c6084b57382"));
 for(const[k,v]of Object.entries(contract.actions))ck("actions.zero."+k,v===0);
 const failed=checks.filter(x=>!x.pass);return{schema:"p196.e8-fifth-after-sixth625-intake02.static-checks.v1",status:failed.length?"FAIL":"PASS",summary:{checks:checks.length,pass:checks.length-failed.length,fail:failed.length},failed,checks,source_scope:"One existing Fifth module/two accepted endpoints appended metadata-only to actual Sixth625 after independent original Carry624 validation; no actual626 or runtime claim."};
})
