function reviewForwardQ9(I,H){
 const checks=[], ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(name,raw,p)=>{const h=H(raw);ck(name,h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob||p.git_blob_sha1),{actual:h,expected:p});return h;};
 const texts=I.texts,delta=I.delta,scope=I.scope,contract=I.contract,manifest=I.manifest,graph=I.graph;
 function inverse(label,a,b,d){pin(label+".baseline",a,d.baseline);pin(label+".result",b,d.result);ck(label+".patch_count",d.patches.length===d.patch_count);let t=a;for(let i=0;i<d.patches.length;i++){const p=d.patches[i],n=p.offset_utf16;const ok=t.slice(n,n+p.before.length)===p.before&&H(t.slice(0,n)).bytes===p.offset_utf8;ck(label+".forward_site_"+i,ok);if(ok)t=t.slice(0,n)+p.after+t.slice(n+p.before.length);}ck(label+".complete_forward",t===b);for(let i=d.patches.length-1;i>=0;i--){const p=d.patches[i],n=p.offset_utf16;const ok=t.slice(n,n+p.after.length)===p.after;ck(label+".inverse_site_"+i,ok);if(ok)t=t.slice(0,n)+p.before+t.slice(n+p.after.length);}ck(label+".complete_inverse",t===a);}
 inverse("controller",I.baselineController,I.controller,delta.controller);inverse("workflow",I.baselineWorkflow,I.workflow,delta.workflow);
 for(const [name,d] of Object.entries(delta.metadata))inverse("metadata."+name,texts["base/"+name],texts[name],d);
 for(const [name,d] of Object.entries(I.finalDelta.files))inverse("documentary."+name,texts["base/"+name],texts[name],d);
 function split(t){const out={},tops=[...t.matchAll(/^(def|class) ([A-Za-z_]\w*)[(:]/gm)];for(let i=0;i<tops.length;i++){const m=tops[i];let end=i+1<tops.length?tops[i+1].index:t.length;const b=t.slice(m.index,end);if(m[1]==="def")out[m[2]]=b;else if(m[2]==="NativeGate"){const ms=[...b.matchAll(/^    def ([A-Za-z_]\w*)\(/gm)];for(let j=0;j<ms.length;j++)out["NativeGate."+ms[j][1]]=b.slice(ms[j].index,j+1<ms.length?ms[j+1].index:b.length);}}return out;}
 const oldF=split(I.baselineController),newF=split(I.controller),changed=Object.keys(oldF).filter(n=>oldF[n]!==newF[n]);
 ck("all_callable_names",eq(Object.keys(oldF),Object.keys(newF))&&Object.keys(newF).length===42);
 ck("only_three_existing_callables_changed",eq(changed,["load_scope","NativeGate.execute","collect"]));
 for(const f of I.functions.bindings){pin("callable.before."+f.name,oldF[f.name],f.before);pin("callable.after."+f.name,newF[f.name],f.after);ck("callable.identity_claim."+f.name,(oldF[f.name]===newF[f.name])===f.byte_identical);}
 ck("protected_callable_count",Object.keys(newF).filter(n=>oldF[n]===newF[n]).length===39);
 for(const n of ["NativeGate.stage","NativeGate.require_integrity","NativeGate.direct_dependencies","native_limits","child_limits","preflight","restore_original_imports","restore_accepted_alignment","restore_additional_module","boundary_chunk_zip","original_standalone_zip","bound_origin","additional_specs","q9_spec","boundary_spec"])ck("protected_body."+n,newF[n]===oldF[n]);
 ck("controller_patch_scope",delta.controller.patch_count===10&&delta.workflow.patch_count===3);
 ck("all_sixty_metadata_patches",Object.values(delta.metadata).reduce((n,v)=>n+v.patch_count,0)===60);
 ck("source_snapshot_literal",I.controller.includes('SOURCE_PACKET_COMMIT="'+contract.source_snapshot_commit+'"'));
 ck("reviewed_control_commit",contract.reviewed_commit===I.controlCommit.sha&&contract.reviewed_commit==="4eb8206ec2136a351e8cdb39d9f0203c31d91b69");
 ck("actual_final_commit",I.finalCommit.sha===I.finalRef&&I.finalCommit.tree.sha==="c089ee3f0fa38a7dc7b41df2f6dfd41550a23df5");
 ck("actual_source_snapshot",I.sourceCommit.sha===contract.source_snapshot_commit);
 ck("actual_source_manifest_bytes",I.snapshotManifest===texts["SOURCE_MANIFEST.json"]);
 ck("control_and_source_roles",contract.source_snapshot_commit===delta.source_snapshot_commit&&contract.source_transport_commit===delta.source_transport_commit);
 ck("scope_unfrozen",scope.status==="UNFROZEN");
 ck("no_live_activation_or_reviews",scope.activation_base===null&&scope.root_control_review===null&&scope.peer_control_review===null);
 ck("fixed_2_4_6_9_scope",scope.new_module_count===2&&scope.new_endpoint_count===4&&scope.new_native_stage_count===6&&scope.old_module_count===9);
 ck("fixed_2_4_6_9_contract",eq(contract.required_scope,{new_modules:2,new_endpoints:4,new_native_stages:6,old_modules:9,old_builds:0,old_replays:0}));
 ck("old_native_zero",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.canonical_verifier_invoked===false);
 ck("target_order",eq(scope.targets.map(t=>t.module),contract.target_order));
 ck("endpoint_order",eq(scope.targets.flatMap(t=>t.endpoints),contract.endpoint_order));
 ck("old_input_order_preserved",eq(scope.selected_old_modules,I.baselineScope.selected_old_modules));
 ck("accepted_bound_not_selected",!scope.targets.some(t=>t.module.endsWith(".OuterSevenFourNineHead34SeventhUpperCuts"))&&!scope.selected_old_modules.some(m=>m.endsWith(".OuterSevenFourNineHead34SeventhUpperCuts")));
 ck("manifest_targets_exact",eq(I.sourceManifest.targets,scope.targets));
 ck("closure_target_order",eq(graph.project_order,scope.selected_old_modules.concat(contract.target_order)));
 ck("closure_old_inputs",eq(graph.old_modules,scope.selected_old_modules));
 ck("closure_counts",graph.old_module_count===9&&graph.new_module_count===2&&graph.new_endpoint_count===4&&graph.new_native_stages_when_frozen===6&&graph.old_native_calls===0);
 const seen=new Set(["Std"]);for(const m of graph.project_order){ck("topological_imports."+m,graph.edges[m].every(d=>seen.has(d)));seen.add(m);}
 ck("closure_has_exact_modules",eq(Object.keys(graph.edges).sort(),graph.project_order.slice().sort()));
 for(const [role,p] of Object.entries(contract.role_bindings)){const n=p.path.slice(I.prefix.length+1);pin("contract_role."+role,texts[n],p);}
 ck("scope_closure_pin",H(texts["DEPENDENCY_CLOSURE.json"]).sha256===scope.full_closure_sha256);
 ck("scope_additional_pin",H(texts["ADDITIONAL_INTAKES.json"]).sha256===scope.additional_intakes_sha256);
 ck("scope_boundary_pin",H(texts["BOUNDARY_INTAKE.json"]).sha256===scope.boundary_intake_sha256);
 ck("scope_original_two_pin",H(texts["ORIGINAL_TWO_INTAKE.json"]).sha256===scope.original_two_intake_sha256);
 ck("scope_alignment_pin",H(texts["ALIGNMENT_INTAKE.json"]).sha256===scope.alignment_intake_sha256);
 const originalNames={ORIGINAL_TWO_INTAKE:"ORIGINAL_TWO_INTAKE.json",ALIGNMENT_INTAKE:"ALIGNMENT_INTAKE.json",ADDITIONAL_INTAKES:"ADDITIONAL_INTAKES.json",BOUNDARY_INTAKE:"BOUNDARY_INTAKE.json",BOUNDARY_DESCRIPTOR:"original_intake_descriptors/GROWING_BOUNDARY_INTAKE_BOUND.json",ORIGINAL_TWO_CLOSURE:"original-two-dependency-closure.json"};
 for(const [k,p] of Object.entries(manifest.unchanged_original_inputs))pin("unchanged_original_binding."+k,texts[originalNames[k]],p);
 const boundary=JSON.parse(texts["original_intake_descriptors/GROWING_BOUNDARY_INTAKE_BOUND.json"]),slot=JSON.parse(texts["BOUNDARY_INTAKE.json"]),additional=JSON.parse(texts["ADDITIONAL_INTAKES.json"]);
 ck("boundary_completed_schema",boundary.schema==="p196-r95-original-standalone-module-intake-v1"&&boundary.status==="ORIGINAL_STANDALONE_MODULE_INTAKE_VERIFIED");
 ck("boundary_raw_payload_compatibility",boundary.original_artifact_metadata.raw_payload_status==="VERIFIED_ORIGINAL_BYTES");
 ck("boundary_truthful_storage",boundary.archive.storage_schema==="p196-boundary-chunk-only-storage-v1"&&boundary.archive.path===null&&boundary.archive.git_blob===null&&boundary.archive.whole_blob_status==="ABSENT"&&boundary.archive.local_file_role==="RECONSTRUCTED_EVIDENCE_NAME_ONLY");
 ck("boundary_receipt_binding_retained",eq(scope.boundary_descriptor_binding,slot.descriptor_binding)&&slot.completed_binding.checks_passed===1204&&slot.completed_binding.core_validator_invocations===1);
 ck("boundary_ready_genuine",scope.raw_boundary_acceptance_ready===true&&slot.status==="BOUND_ORIGINAL_STANDALONE_MODULE_INTAKE");
 for(const s of additional.modules){const m=s.expected.module;ck("old_input_trace_key_null."+m,s.trace===null&&s.canonical_replay_key===null);if(m.endsWith(".OuterElevenNineFifthTupleNineArithmetic"))ck("dedicated_q9_original_metadata",s.original_artifact_metadata.id===17847833768&&s.original_artifact_metadata.size_in_bytes===15856036);else ck("generic_original_payload_status."+m,s.original_artifact_metadata.raw_payload_status==="VERIFIED_ORIGINAL_BYTES");ck("old_input_edges."+m,eq(s.expected.source_imports,graph.edges[m]));}
 ck("boundary_old_input_edges",eq(boundary.expected.source_imports,graph.edges[boundary.expected.module]));
 const typeRecords=[];
 for(let i=0;i<scope.targets.length;i++){
  const t=scope.targets[i],src=I.targetInputs[i].source,audit=I.targetInputs[i].audit,review=JSON.parse(I.targetInputs[i].review);
  for(const role of ["source","audit"]){const text=role==="source"?src:audit;pin("target."+i+"."+role,text,{bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]});ck("target_origin."+i+"."+role,review[role].commit===t[role+"_origin_commit"]&&review[role].path===t[role+"_origin_path"]);ck("review_pin."+i+"."+role,review[role].bytes===t[role+"_bytes"]&&review[role].sha256===t[role+"_sha256"]&&review[role].git_blob_sha1===t[role+"_git_blob"]);const dir=I.sourceDirectory.find(f=>f.path===t[role+"_path"]);ck("actual_snapshot_copy."+i+"."+role,dir?.sha===t[role+"_git_blob"]);ck("transport_alignment."+i+"."+role,t[role+"_transport_commit"]===t.review.commit&&t[role+"_transport_path"]===t[role+"_path"]);}
  pin("source_review_origin."+i,I.targetInputs[i].review,t.original_source_review);
  ck("source_review_transport_pin."+i,["bytes","sha256","git_blob"].every(k=>t.original_source_review[k]===t.review[k]));
  ck("source_review_actual_copy."+i,I.reviewDirectory.find(f=>f.path===t.review.path)?.sha===t.review.git_blob);
  ck("source_review_schema."+i,review.schema==="p196-independent-source-api-review-v1"&&review.status===t.review.status&&review.native_acceptance===false&&review.checks_failed===0&&eq(review.blockers,[]));
  ck("source_review_paired_origin."+i,review.reviewed_commit===t.source_origin_commit&&review.module===t.module&&eq(review.endpoints,t.endpoints));
  ck("source_review_full_audit_flag."+i,review.full_expanded_audit_matches_public_type_byte_for_byte===true);
  const imports=src.split("\n").filter(l=>l.trim().startsWith("import ")).map(l=>l.trim().slice(7));ck("imports."+i,eq(imports,t.source_imports)&&eq(imports.filter(m=>m!=="Std"),t.imports)&&eq(graph.edges[t.module],imports));
  const prints=[...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),aprints=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  ck("source_prints."+i,eq(prints,t.source_axiom_commands));ck("audit_prints."+i,eq(aprints,t.endpoints));
  const examples=[...audit.matchAll(/^example(?=\s|\()/gm)];ck("all_audit_examples."+i,examples.length===t.endpoints.length);
  ck("complete_type_maps."+i,eq(Object.keys(review.full_public_types).sort(),t.endpoints.slice().sort())&&eq(Object.keys(review.full_expanded_types).sort(),t.endpoints.slice().sort()));
  t.endpoints.forEach((ep,j)=>{const decl="theorem "+ep.split(".").pop()+"\n";ck("single_declaration."+ep,src.split(decl).length-1===1);const b=src.indexOf(decl)+decl.length,raw=src.slice(b,src.indexOf(" := by",b)),type=raw.trim();const eb=examples[j].index+examples[j][0].length,ee=j+1<examples.length?examples[j+1].index:audit.length,ex=audit.slice(eb,ee),body=/ :=[ \t]*(?:by[ \t]*\n|\n)/.exec(ex);ck("complete_audit_body_marker."+ep,!!body);const exp=body?ex.slice(0,body.index).trim():"";
   ck("source_expanded_type_equal."+ep,type===exp);ck("source_type_descriptor."+ep,t.public_source_types[ep]===decl+raw);ck("audit_type_descriptor."+ep,t.expanded_audit_types[ep]===exp);ck("genuine_review_type."+ep,review.full_public_types[ep].trim()===type&&review.full_expanded_types[ep].trim()===exp);const lets=(type.match(/\blet\b/g)||[]).length;ck("inner_let_assignments_retained."+ep,(exp.match(/\blet\b/g)||[]).length===lets&&(!lets||exp.includes(":=")));typeRecords.push({endpoint:ep,public_type:type,expanded_type:exp,bytes:H(type).bytes,sha256:H(type).sha256,inner_let_count:lets,audit_body_offset:body?.index});
  });
 }
 ck("workflow_only_labels_changed",I.workflow.replace(/^name: .*$/m,"name: X").replace(/      - name: Check two modules, four endpoints, authentic reviews and nine original imports/,"      - name: PREFLIGHT").replace(/      - name: Two strict compiles, two official same-object replays, and two expanded type audits/,"      - name: NATIVE")===I.baselineWorkflow.replace(/^name: .*$/m,"name: X").replace(/      - name: Check three modules, six endpoints, authentic reviews and nine original imports/,"      - name: PREFLIGHT").replace(/      - name: Three strict compiles, three official same-object replays, and three expanded type audits/,"      - name: NATIVE"));
 ck("depth_two_retained",I.workflow.includes("fetch-depth: 2")&&I.baselineWorkflow.includes("fetch-depth: 2"));
 ck("immutable_supplier_depth_one",newF.fetch_commit.includes('"fetch","--no-tags","--depth=1","origin",commit'));
 ck("activation_base_ancestry_guard",newF.preflight.includes('git("merge-base","--is-ancestor",base,"HEAD")'));
 ck("activation_exact_two_paths",newF.preflight.includes('assert set(paths)=={str(SCOPE.relative_to(ROOT)),str(workflow.relative_to(ROOT))}'));
 ck("transport_reachable_in_final",I.transportCompare.status==="ahead"&&I.transportCompare.behind_by===0&&I.transportCompare.merge_base_commit.sha===contract.source_transport_commit);
 ck("actual_delta_nineteen_paths",I.compare.files.length===19&&I.compare.files.every(f=>f.filename.startsWith(I.prefix+"/")));
 ck("no_workflow_activation_in_preparation",I.compare.files.every(f=>!f.filename.startsWith(".github/workflows/")));
 ck("no_original_input_or_evidence_mutation",I.compare.files.every(f=>!f.filename.includes("/evidence/")&&!f.filename.endsWith(".zip")&&!f.filename.includes("/original_boundary_chunks/")&&!f.filename.includes("/original_intake_descriptors/")));
 const changedPaths=new Set(I.compare.files.map(f=>f.filename));ck("only_expected_q9_metadata_changed",!changedPaths.has(scope.targets[1].source_path)&&!changedPaths.has(scope.targets[1].audit_path)&&!changedPaths.has(scope.targets[1].review.path));
 ck("only_expected_forward_source_changed",changedPaths.has(scope.targets[0].source_path)&&!changedPaths.has(scope.targets[0].audit_path)&&changedPaths.has(scope.targets[0].review.path));
 return {schema:"p196-r134-forward-q9-independent-control-checks-v1",checks,checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,changed_callables:changed,protected_callables:39,complete_type_records:typeRecords,controller:H(I.controller),workflow:H(I.workflow),native_calls:0,intake_validator_invocations:0,original_payload_reads:0};
}