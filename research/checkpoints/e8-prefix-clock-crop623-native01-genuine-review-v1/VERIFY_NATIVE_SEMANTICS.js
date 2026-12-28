function verifyPrefixClockNative(E, M, H, G) {
  "use strict";
  const C=[], canon=o=>JSON.stringify(H.canon(o)), eq=(a,b)=>canon(a)===canon(b);
  const ck=(check,ok,detail={})=>{C.push({check,result:ok?"PASS":"FAIL",detail});return ok;};
  const get=k=>JSON.parse(E[k]), pin=k=>G.textPin(E[k]);
  const mod="P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion";
  const ep="NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.returning_phase_eight_seven_prefix_classes_impossible";
  const root="reports/research/EightPrefixClockCrop623Native01/52186955465/";
  const hist=root+"original_output/history/e8-native-fixed-crop623-prefixclock01-52186955465/";
  const pub=get("publication"), master=get("master"), target=get("target"), plan=get("source_plan"), map=get("input_map");
  const receipt=get("input_receipt"), ip=get("input_plan"), wrapper=get("wrapper_plan"), restore=get("restore");
  const context=get("native_context"), summary=get("target_summary"), deps=get("source_dependencies"), api=get("source_api"), genuine=get("source_genuine");
  const am=get("artifact_manifest"), packet=get("packet_files"), dir=get("artifact_directory"), rows=pub.files.slice(0,1950);
  const byPath=new Map(rows.map((r,i)=>[r.path,{...r,index:i}]));
  const source=E.source, binding=plan.modules[mod], endpoint=api.sources.find(x=>x.role==="prefix_clock").declarations.find(x=>x.name===ep.split(".").at(-1));
  const pinRow=r=>r?{git_blob:r.git_blob_sha,sha256:r.sha256,bytes:r.bytes}:null;
  const expected={
    source:{git_blob:"9beadd7ab51b29c4427c237889d3b71ca9240f8b",sha256:"f022674e4cbb14b47655e321194cfdc976d35e7e40ee67a809983c6503fdda65",bytes:76273},
    object:{git_blob:"22d5ea785ea5dc191c75ead57b39dedcf691c40f",sha256:"9c7cc4dc00c221ec554c0cc0d55e5b631278660961b6f4a085f2e565c994557d",bytes:4773368},
    target:{git_blob:"9af1252089ac36327366c5dec90024eec0277fc6",sha256:"8548711df9b1cdb52e5a398439adc24e50c854ee409fec6f0ee62661b5860f88",bytes:5773},
    master:{git_blob:"435e5ac6fd99f58be41f675e44f4d872ae56ce06",sha256:"9cd7bd16e53d3dd376aa307ecd3f8b5e45892fe38748b626de5bcc3682aa9424",bytes:1943303},
    compiler:"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
    checker:"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
    checker_commit:"e11f65c651edd58d68ba260015d2bfde5102cd7f",checker_tree:"2153faeae5e2e0fd2a8bc04bde47f0c81174dc20",
    source_commit:"6823353c10ce87a3c2989ab18b99803c44f7b8c8",source_tree:"a4c7f87b890baca01f0d59d6e4a89917bd8c2fe3",
    bundle_sha256:"9ec8edd8e4800e0b6186d73abb6bb224b29b26a98174621f7d097134b86411ef",bundle_base:"d788998ed6ac44d7ec5c3549ab48990e47ec417d",
    source_plan:{git_blob:"fdad7e86e34e109d108a13e3bdb67ccc172e0645",sha256:"00919d9c779d1cc78e5cc91962bf52f16e6e1cfb38d2fc9007589c83884df932",bytes:295681},
    input_map:{git_blob:"7381d875a11e393d1f8d9784acedc30916167d6c",sha256:"958c4bfcbd68c07cd7e36d3763b223c1e58974cb8aed024b217efdec01f4f07c",bytes:1815228},
    input_receipt:{git_blob:"465929d999faebe01931b4ca1d3a54c60d921a82",sha256:"2823da5ca10d4a1da4fe42231075fb9f7a9dbcc71bac1d8d304e574ad01b1d42",bytes:588971},
    input_plan:{git_blob:"e8eb5bd406704b32bcbdd7e6d86b4d3a2c20f5d7",sha256:"d117852bbe3a04b178cf69273eae84112d240b1e55a0c0700e89e0121c504f09",bytes:3671}
  };
  for(const entry of M.inputs) ck("ordinary_complete_text_identity/"+entry.role,typeof E[entry.role]==="string"&&eq(pin(entry.role),entry.pin),{pin:entry.pin});
  for(const role of ["source","target","master","source_plan","input_map","input_receipt","input_plan"]) ck("fixed_authority/"+role,eq(pin(role),expected[role]),expected[role]);
  ck("collector_preserved_failure",pub.status==="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"&&pub.error_type==="RuntimeError"&&eq(pub.failed_api_request,{method:"POST",path:"/git/blobs",status:401}),{status:pub.status,failure:pub.failed_api_request});
  ck("collector_native_identity",pub.original_head==="0da2ba0ee4fefeb58f41a12787e152ebfe59115c"&&pub.original_run===52186955465&&pub.original_job===161377456558&&pub.original_attempt===1,{head:pub.original_head,run:pub.original_run,job:pub.original_job});
  ck("collector_own_identity",pub.publisher_commit==="86b991eb261b0742c024ae84f4aee24c2be7c36a"&&pub.publisher_run===52191338419,{head:pub.publisher_commit,run:pub.publisher_run});
  ck("partial_tree_identity",pub.base_tree==="272ea71e2c75ce41de9c543013ddfc8f47ed1cef"&&pub.current_tree==="65133f8d43a7ecbac745d51ff28705eb101d75d7",{base:pub.base_tree,current:pub.current_tree});
  ck("prepared_vs_committed_counts",pub.files.length===1953&&pub.trees.reduce((n,t)=>n+t.entries,0)===1950&&pub.trees.at(-1).tree===pub.current_tree,{prepared:pub.files.length,committed:1950,flushes:pub.trees.length});
  ck("collector_no_proof_or_ref_calls",pub.proof_calls===0&&pub.intake_calls===0&&pub.source_helper_calls===0&&pub.ref_writes===0&&pub.commit_writes===0,{proof:pub.proof_calls,intake:pub.intake_calls,source_helper:pub.source_helper_calls,ref:pub.ref_writes,commit:pub.commit_writes});
  ck("committed_unique_paths",byPath.size===1950,{rows:rows.length,unique_paths:byPath.size});
  const tail=pub.files.slice(1950);
  ck("three_prepared_tail_rows_are_packaging_only",eq(tail.map(r=>r.path.slice((root+"original_output/").length)),["result_packet/native_result.zip","result_packet/native_source/manifest.json","result_packet/native_source/native_source.bundle"]),{tail:tail.map(r=>({path:r.path,pin:pinRow(r)}))});
  ck("uncreated_source_manifest_excluded",tail[1].git_blob_sha==="43b452b3d4c93ee31a148dd68195284544518f78"&&!rows.some(r=>r.git_blob_sha===tail[1].git_blob_sha),{git_blob:tail[1].git_blob_sha,read:false});
  const failedUpload=pub.uploads.filter(x=>x.status!=="UPLOADED_EXACT");
  ck("failed_source_delta_upload_not_a_native_proof_record",failedUpload.length===1&&failedUpload[0].status==="STARTED"&&failedUpload[0].label.endsWith("/native_source/source_delta.zip")&&failedUpload[0].expected_git_blob==="8c5b2c800f0e0897a667ee3a35f6e60dbbce2f93",{failed:failedUpload.map(x=>({label:x.label,expected_git_blob:x.expected_git_blob,status:x.status}))});
  for(const entry of M.inputs){
    if(["publication","source_api","source_genuine","source_dependencies"].includes(entry.role)||entry.role.startsWith("root_"))continue;
    const match=rows.filter(r=>eq(pinRow(r),entry.pin));
    ck("ordinary_proof_input_tree_committed/"+entry.role,match.length>0,{pin:entry.pin,indices:match.map(r=>pub.files.indexOf(r))});
  }
  for(const role of ["original_receipt_parts","original_data_parts"]){
    const parts=get(role);let offset=0;
    for(let i=0;i<parts.parts.length;i++){const q=parts.parts[i],r=byPath.get(q.path);ck("preserved_archive_part_metadata/"+parts.artifact_id+"/"+i,q.offset===offset&&r&&r.git_blob_sha===q.git_blob_sha&&r.sha256===q.sha256&&r.bytes===q.bytes,{offset:q.offset,bytes:q.bytes,pin:pinRow(r)});offset+=q.bytes;}
    ck("preserved_archive_complete_offsets/"+parts.artifact_id,offset===parts.archive_bytes&&parts.recompression===false,{bytes:offset,parts:parts.parts.length});
  }
  const dp=get("original_data_parts"),rp=get("original_receipt_parts"),upload=get("original_upload");
  ck("exact_original_pair_and_order",eq(pub.artifacts.map(a=>a.artifact_id),[18007880848,18006919212])&&rp.artifact_id===18007880848&&rp.archive_bytes===360&&dp.artifact_id===18006919212&&dp.archive_bytes===113072618,{order:pub.artifacts.map(a=>a.artifact_id),data_bytes:dp.archive_bytes});
  ck("original_archive_hashes_agree",pub.artifacts[0].sha256===rp.archive_sha256&&pub.artifacts[1].sha256===dp.archive_sha256&&dir.archive_sha256===dp.archive_sha256&&upload.ACTUAL_ARTIFACT_DIGEST===dp.archive_sha256&&upload.ACTUAL_ARTIFACT_ID===String(dp.artifact_id),{receipt_sha256:rp.archive_sha256,data_sha256:dp.archive_sha256});
  ck("original_upload_native_success_not_collector_success",upload.GATE_OUTCOME==="success"&&upload.PACKAGE_OUTCOME==="success"&&upload.ARCHIVE_OUTCOME==="success"&&upload.original622_recompiled===false&&upload.original622_replayed===false,{upload_status:upload.status,collector_status:pub.status});
  ck("original_archive_size_guards",dir.size_guard_verdict==="PASS"&&dir.expanded_bytes===298312428&&dir.maximum_regular_member_bytes===39635184&&dir.member_count===1922&&dir.unchanged_total_expanded_cap===536870912&&dir.unchanged_regular_member_cap===67108864&&dir.unchanged_member_count_cap===10000,{expanded:dir.expanded_bytes,maximum_regular_member:dir.maximum_regular_member_bytes,members:dir.member_count});
  for(const [rel,sha] of Object.entries(am)){const r=byPath.get(hist+rel);ck("original_gate_manifest_tree_binding/"+rel,!!r&&r.sha256===sha,{sha256:sha,publication_index:r?.index});}
  ck("gate_manifest_all_1785_entries_committed",Object.keys(am).length===1785,{entries:Object.keys(am).length});
  const gateMembers=Object.entries(packet.members_excluding_this_manifest).filter(([rel])=>rel.startsWith("gate/"));
  for(const [rel,v] of gateMembers){const r=byPath.get(hist+rel.slice(5));ck("packed_gate_member_bound_to_full_history/"+rel,!!r&&r.sha256===v.sha256&&r.bytes===v.bytes,{sha256:v.sha256,bytes:v.bytes,index:r?.index});}
  for(const [rel,sha] of Object.entries(packet.omitted_inherited_payload_members)){const r=byPath.get(hist+rel.slice(5));ck("packed_omission_retained_in_full_history/"+rel,rel.startsWith("gate/payload/")&&!!r&&r.sha256===sha,{sha256:sha,index:r?.index});}
  ck("packed_gate_and_full_history_scope",gateMembers.length===540&&Object.keys(packet.omitted_inherited_payload_members).length===1246&&packet.original_gate_manifest_preserved===true,{packed_gate:gateMembers.length,omitted_from_inner_zip_but_in_outer:Object.keys(packet.omitted_inherited_payload_members).length});
  ck("one_native_target_only",eq(plan.target_order,[mod])&&eq(Object.keys(plan.modules),[mod])&&eq(Object.keys(master.targets),[mod])&&eq(master.completed_targets,[mod]),{targets:plan.target_order});
  ck("master_and_target_success",master.status==="passed"&&master.proof_gate_status==="passed"&&master.execution_mode==="native"&&target.status==="passed"&&target.stage==="complete",{master:master.status,target:target.status,stage:target.stage});
  ck("complete_target_receipt_equals_master",eq(master.targets[mod],target),{target_pin:pin("target"),master_pin:pin("master")});
  ck("one_endpoint_only",eq(binding.endpoints,[ep])&&eq(target.endpoints,[ep])&&master.new_endpoint_count===1&&master.restored_endpoint_count===0,{endpoints:target.endpoints});
  ck("new_mathematical_target_only",eq(master.new_mathematical_targets,[mod])&&eq(master.new_mathematical_modules_accepted,[mod])&&eq(master.restoration_only_targets,[])&&eq(master.literal_data_targets,[])&&eq(master.restoration_modules_accepted,[])&&eq(master.literal_data_modules_accepted,[]),{accepted:master.new_mathematical_modules_accepted});
  ck("target_counts_exact",eq(plan.target_counts,{modules:1,restoration_modules:0,new_proof_modules:1,literal_data_modules:0,printed_endpoints:1,restored_endpoints:0,new_endpoints:1})&&eq(master.proposed_target_counts,plan.target_counts),plan.target_counts);
  ck("new_source_binding_complete",eq(master.new_source_bindings,plan.modules)&&binding.sha256===expected.source.sha256&&binding.bytes===expected.source.bytes,{source_pin:expected.source});
  ck("source_path_and_direct_imports",binding.module===mod&&binding.path==="research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/EightBulkFourHeadPrefixClockExclusion.lean"&&eq(binding.imports,[...source.matchAll(/^\s*import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1])),{path:binding.path,imports:binding.imports});
  ck("source_options_and_no_forbidden_constructs",eq(binding.options,["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"])&&binding.options.every(x=>source.includes(x))&&!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(source),{options:binding.options});
  ck("one_source_endpoint_print",eq([...source.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]),["returning_phase_eight_seven_prefix_classes_impossible"]),{printed_endpoints:1});
  const currentApi=api.sources.find(x=>x.role==="prefix_clock"),currentGenuine=genuine.sources.find(x=>x.role==="prefix_clock");
  ck("current_source_genuine_exact",eq(currentApi.source,expected.source)&&eq(currentGenuine.current,expected.source)&&eq(genuine.subject.current_api,pin("source_api"))&&genuine.blockers.length===0&&genuine.requested_source_changes.length===0,{review:pin("source_genuine"),api:pin("source_api")});
  ck("standalone_genuine_has_no_pending_provider",genuine.dependency_boundary.standalone_prefix.accepted_records===101&&genuine.dependency_boundary.standalone_prefix.pending_providers===0&&eq(genuine.dependency_boundary.standalone_prefix.direct_imports,binding.imports),genuine.dependency_boundary.standalone_prefix);
  ck("historical_dependency_source_qualified",deps.target.source.git_blob==="913aaca0f26d30b506cac5f004d901a676a951cf"&&eq(currentApi.historical_source,deps.target.source)&&eq(currentGenuine.historical,deps.target.source),{historical_source:deps.target.source,current_source:expected.source});
  ck("49_current_declarations_one_public_endpoint",currentApi.declarations.length===49&&currentApi.public_theorem_count===1&&currentApi.declarations.filter(x=>x.kind==="theorem"&&!x.private).length===1,{declarations:currentApi.declarations.length,public_endpoints:currentApi.public_theorem_count});
  for(const d of currentApi.declarations){
    ck("current_declaration_whole_body/"+d.name,source.slice(d.start_utf16,d.end_utf16).trim()===d.definition.trim()&&eq(G.textPin(d.definition),d.definition_pin),{source_span:[d.start_utf16,d.end_utf16],definition_pin:d.definition_pin});
    ck("current_declaration_header/"+d.name,source.slice(d.start_utf16,d.type_end_utf16).trim().startsWith(d.header)&&eq(G.textPin(d.header),d.header_pin),{header_pin:d.header_pin});
  }
  ck("public_endpoint_exact_reviewed_type",endpoint.header===currentGenuine.public_endpoints[0].header&&eq(endpoint.header_pin,currentGenuine.public_endpoints[0].header_pin),{endpoint:ep,header_pin:endpoint.header_pin});
  ck("same_return_and_width_four_scope",endpoint.header.includes("(hk : 0<k)")&&endpoint.header.includes("EightBulkMass.ReturningRightCaps (304*k) R")&&endpoint.header.includes("(hw : 4≤(R 0).length)")&&endpoint.header.includes("(hfirst : cell (fullRow k R 8) 10=18)")&&endpoint.header.includes("(hsecond : cell (fullRow k R 8) 11=18)"),{same_witness:true,width_lower_bound:4,phase:8,cells:[8,9,10,11]});
  ck("exact_seven_prefix_pair_scope",[[3,4],[3,10],[3,12],[5,6],[5,12],[11,12],[13,14]].every(([a,b])=>endpoint.header.includes("8="+a)&&endpoint.header.includes("9="+b)),{pairs:[[3,4],[3,10],[3,12],[5,6],[5,12],[11,12],[13,14]],trailing_cells:[18,18],conclusion:"False"});
  const contract={pairs:623,source_plan_sha256:expected.input_plan.sha256,intake_receipt_sha256:expected.input_receipt.sha256,modules_sha256:expected.input_map.sha256};
  ck("all_native_input_contracts_equal",eq(plan.native_input,contract)&&eq(wrapper.accepted_input,contract)&&eq(master.native_input_contract,contract)&&eq(restore.accepted_input,contract),contract);
  ck("623_complete_parent_records",Object.keys(map).length===623&&Object.keys(master.verified_import_bindings).length===623&&master.reused_source_object_pairs===623,{pairs:623});
  ck("target_not_preexisting",!(mod in map)&&!(mod in master.verified_import_bindings),{module:mod});
  const fullRecords=[];
  for(const [name,r] of Object.entries(map)){
    ck("parent_full_record_unchanged/"+name,eq(r,master.verified_import_bindings[name]),{record_sha256:H.sha256(canon(r))});
    const sr=byPath.get(hist+"payload/"+r.source),ob=byPath.get(hist+"payload/"+r.object);
    ck("parent_source_preserved/"+name,!!sr&&sr.sha256===r.source_sha256&&am["payload/"+r.source]===r.source_sha256,{pin:pinRow(sr),index:sr?.index});
    ck("parent_object_preserved/"+name,!!ob&&ob.sha256===r.object_sha256&&am["payload/"+r.object]===r.object_sha256,{pin:pinRow(ob),index:ob?.index});
    fullRecords.push({module:name,record:r,source_original:sr,object_original:ob});
  }
  const required=new Set(),tools=new Set(),work=[...binding.imports];let closureOK=true;
  while(work.length){const name=work.pop();if(!name.startsWith("P196.")){tools.add(name);continue;}if(required.has(name))continue;required.add(name);if(!map[name]){closureOK=false;continue;}work.push(...map[name].imports);}
  ck("transitive_required_exact101",closureOK&&required.size===101&&eq([...required].sort(),plan.prefix_clock_crop623_staging.accepted_dependency_names),{required:required.size,names:[...required].sort()});
  ck("toolchain_leaves_exact_unshadowed",eq([...tools].sort(),["Lean.PrivateName","Std"])&&!rows.some(r=>r.path.startsWith(hist+"payload/lib/")&&!r.path.startsWith(hist+"payload/lib/P196/")),{toolchain_leaves:[...tools].sort(),extra_shadow_objects:0});
  ck("100_original_plus_exact_crop_required",Object.keys(deps.original622_records).length===100&&deps.accepted_dependency_count===101&&deps.pending_provider_count===0&&deps.accepted_object_union_created===false,{original_required:100,accepted_crop:1,pending:0});
  for(const [name,r] of Object.entries(deps.original622_records))ck("required_original_full_record/"+name,required.has(name)&&eq(r,map[name]),{record_sha256:H.sha256(canon(r))});
  ck("required_crop_complete_record",eq(deps.accepted_crop.complete_record,map["P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"])&&required.has("P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"),{source:deps.accepted_crop.source,object:deps.accepted_crop.object,acceptance:deps.accepted_crop.root_acceptance});
  ck("current_staging_has_no_pending_dependency",plan.prefix_clock_crop623_staging.accepted_dependency_count===101&&plan.prefix_clock_crop623_staging.original_dependency_count===100&&plan.prefix_clock_crop623_staging.accepted_crop_count===1&&eq(plan.prefix_clock_crop623_staging.pending_external_source_dependencies,[])&&eq(plan.prefix_clock_crop623_staging.same_cohort_imports,[]),{accepted_dependencies:101,pending_dependencies:0});
  ck("input_intake_was_metadata_only",receipt.compilers_invoked===0&&receipt.checkers_invoked===0&&receipt.graph_queries_invoked===0&&receipt.pairs===623&&receipt.reused_existing_pair_count===622&&receipt.accepted_target_count===1&&receipt.all_original_bytes_unchanged===true&&receipt.new_mathematical_results_in_this_intake===0&&receipt.modules_sha256===expected.input_map.sha256,{status:receipt.status,pairs:receipt.pairs,new_compiler_or_checker_invocations:0});
  ck("no_accepted_proof_repetition",master.existing_pairs_compilation===false&&master.existing_pairs_replay===false&&restore.compiler_invocations===0&&restore.checker_invocations===0&&restore.proof_actions===0&&restore.original_receipts_rewritten===false,{native_reused_pairs:master.reused_source_object_pairs,restore_proof_actions:restore.proof_actions});
  ck("no_extra_claims_or_map_union",master.graph_query_invoked===false&&master.normalization_export_invoked===false&&master.p196_status==="UNDECIDED"&&master.native_rank_outcome==="UNKNOWN_SEPARATE_ATTEMPT",{p196_status:master.p196_status,native_rank_outcome:master.native_rank_outcome});
  const srcRow=byPath.get(hist+"payload/sources/P196/NeutralNineCap/EightBulkFourHeadPrefixClockExclusion.lean"),objRow=byPath.get(hist+"payload/lib/P196/NeutralNineCap/EightBulkFourHeadPrefixClockExclusion.olean");
  ck("compiled_source_committed_exact",eq(pinRow(srcRow),expected.source)&&target.source_sha256===expected.source.sha256&&am["payload/sources/P196/NeutralNineCap/EightBulkFourHeadPrefixClockExclusion.lean"]===expected.source.sha256,{pin:pinRow(srcRow),index:srcRow?.index});
  ck("compiled_object_committed_exact",eq(pinRow(objRow),expected.object)&&target.object_sha256===expected.object.sha256&&am["payload/lib/P196/NeutralNineCap/EightBulkFourHeadPrefixClockExclusion.olean"]===expected.object.sha256,{pin:pinRow(objRow),index:objRow?.index,binary_read:false});
  const objectRows=rows.filter(r=>r.path.startsWith(hist+"payload/lib/")&&r.path.endsWith(".olean"));
  const expectedObjects=new Set(Object.values(map).map(r=>hist+"payload/"+r.object));expectedObjects.add(objRow.path);
  ck("payload_object_set_exact623_plus1",objectRows.length===624&&objectRows.every(r=>expectedObjects.has(r.path)),{objects:objectRows.length,old:623,new:1});
  ck("new_target_no_predecessor_batch",eq(target.completed_predecessors,[])&&eq(target.predecessor_objects,{}),{completed_predecessors:target.completed_predecessors});
  ck("native_local_source_tuple",master.source_commit===expected.source_commit&&master.source_tree===expected.source_tree&&context.source_commit===expected.source_commit&&context.source_tree===expected.source_tree&&restore.source_commit===expected.source_commit&&restore.source_tree===expected.source_tree&&wrapper.proof.source_commit===expected.source_commit&&wrapper.proof.source_tree===expected.source_tree,{local_commit:expected.source_commit,local_tree:expected.source_tree,remote_get:false});
  ck("native_bundle_context_exact",context.source_bundle_sha256===expected.bundle_sha256&&context.source_bundle_base_commit===expected.bundle_base&&wrapper.proof.source_bundle.sha256===expected.bundle_sha256&&wrapper.proof.source_bundle.bytes===5444254,{bundle_sha256:expected.bundle_sha256,bytes:5444254,base:expected.bundle_base,opaque_body_read:false});
  ck("native_local_head_and_tree_stdout",E.native_head_stdout===expected.source_commit+"\n"&&E.native_tree_stdout===expected.source_tree+"\n"&&get("native_head").stdout_sha256===pin("native_head_stdout").sha256&&get("native_tree").stdout_sha256===pin("native_tree_stdout").sha256,{head_stdout:pin("native_head_stdout"),tree_stdout:pin("native_tree_stdout")});
  for(const role of ["native_bundle_verify","native_head","native_tree","native_clean"])ck("local_git_receipt/"+role,get(role).exit_code===0&&get(role).status==="PASS",{pin:pin(role),exit:get(role).exit_code,status:get(role).status});
  ck("bundle_prerequisite_and_local_ref",E.native_bundle_verify_stdout.includes(expected.source_commit+" refs/heads/e8-native-source/e8-prefix-clock-crop623-01")&&E.native_bundle_verify_stdout.includes(expected.bundle_base)&&get("native_bundle_verify").stdout_sha256===pin("native_bundle_verify_stdout").sha256&&get("native_bundle_verify").stderr_sha256===pin("native_bundle_verify_stderr").sha256,{bundle_verify:pin("native_bundle_verify")});
  ck("source_checkout_clean",get("native_clean").stdout_sha256===G.textPin("").sha256&&get("native_clean").stderr_sha256===G.textPin("").sha256,{receipt:pin("native_clean")});
  ck("source_plan_and_controller_context",master.source_plan_sha256===pin("source_plan").sha256&&context.source_plan_sha256===pin("source_plan").sha256&&wrapper.proof.plan_sha256===pin("source_plan").sha256&&wrapper.proof.plan_bytes===pin("source_plan").bytes&&master.native_context_sha256===pin("native_context").sha256&&eq(master.native_context,context),{plan:pin("source_plan"),context:pin("native_context")});
  ck("controller_and_utility_bytes_exact",plan.runner_sha256===pin("gate_controller").sha256&&wrapper.proof.controller_sha256===pin("gate_controller").sha256&&context.controller_sha256===pin("gate_controller").sha256&&plan.utility_sha256===pin("gate_utility").sha256&&wrapper.proof.utility_sha256===pin("gate_utility").sha256,{controller:pin("gate_controller"),utility:pin("gate_utility")});
  ck("accepted_intake_validator_exact",plan.intake_sha256==="54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26"&&ip.intake_sha256===plan.intake_sha256&&ip.intake_path===plan.intake_path&&restore.actual_intake_validator_sha256===plan.intake_sha256,{sha256:plan.intake_sha256,path:plan.intake_path});
  ck("pinned_compiler_and_checker",master.compiler_sha256===expected.compiler&&master.checker_sha256===expected.checker&&plan.runtime.compiler_sha256===expected.compiler&&plan.runtime.checker_sha256===expected.checker&&restore.runtime.compiler_sha256===expected.compiler&&restore.runtime.checker_sha256===expected.checker&&wrapper.proof.compiler_sha256===expected.compiler&&wrapper.proof.checker_sha256===expected.checker,{compiler:expected.compiler,checker:expected.checker});
  ck("official_checker_source_identity",master.checker_commit===expected.checker_commit&&master.checker_tree===expected.checker_tree&&get("checker_checkout").head===expected.checker_commit&&get("checker_checkout").tree===expected.checker_tree&&E.checker_head_stdout===expected.checker_commit+"\n"&&E.checker_tree_stdout===expected.checker_tree+"\n",{commit:expected.checker_commit,tree:expected.checker_tree});
  ck("checker_clean_runtime_exact",get("checker_checkout").status==="EXACT_CLEAN_PUBLIC_GIT_CHECKOUT_PASS"&&get("checker_checkout").tracked_diff_empty===true&&get("checker_checkout").untracked_files_empty===true&&restore.runtime.status==="COMPLETE_OFFICIAL_RUNTIME_INSTALLATION_PASS"&&master.compiler_version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)",{compiler_version:master.compiler_version,checkout:get("checker_checkout").status,runtime:restore.runtime.status});
  ck("unchanged_1200cpu_1210wall_8GiB_limits",eq(plan.limits,{cpu_affinity_count:1,threads:1,address_space_bytes:8589934592,proof_action_cpu_seconds:1200,proof_action_wall_seconds:1210,native_attempt_is_fresh:true})&&eq(wrapper.limits.original_proof_stage_limits,plan.limits),plan.limits);
  const actions=[["strict","build","strict-build-0"],["replay","replay","official-same-object-replay-0"],["audit","endpoint_audit","audit-imported-endpoints-0"]];
  ck("exact_three_actual_actions",master.actions.length===3&&eq(master.actions.map(a=>a.name),actions.map(a=>a[2])),{actions:master.actions.map(a=>a.name)});
  for(let i=0;i<actions.length;i++){const [role,key,name]=actions[i],a=get(role);
    ck("action_full_receipt/"+role,eq(a,target[key])&&eq(a,master.actions[i])&&a.name===name,{pin:pin(role),name});
    ck("action_success/"+role,a.status==="passed"&&a.exit_code===0&&a.wall_timeout===false&&a.seconds>0&&a.seconds<1210,{exit:a.exit_code,status:a.status,seconds:a.seconds,wall_timeout:a.wall_timeout});
    ck("action_resource_bounds/"+role,eq(a.cpu_affinity,[0])&&a.cpu_limit_seconds===1200&&a.wall_limit_seconds===1210&&a.address_space_limit_bytes===8589934592&&a.LEAN_NUM_THREADS==="1",{cpu:a.cpu_limit_seconds,wall:a.wall_limit_seconds,memory:a.address_space_limit_bytes,affinity:a.cpu_affinity,threads:a.LEAN_NUM_THREADS});
    ck("action_same_import_root/"+role,a.LEAN_PATH===target.object.slice(0,target.object.indexOf("/lib/")+4)&&a.cwd===target.source.slice(0,target.source.indexOf("/sources/")+8),{LEAN_PATH:a.LEAN_PATH,cwd:a.cwd});
    ck("action_log_exact/"+role,a.log_sha256===pin(role==="replay"?"replay_log":"axiom_log").sha256,{log_sha256:a.log_sha256});
  }
  ck("strict_exact_command",eq(target.build.command,[restore.runtime.compiler,"-j1","-DwarningAsError=true","-o",target.object,target.source]),{command:target.build.command});
  ck("official_replay_exact_same_module",eq(target.replay.command,[restore.runtime.checker,mod]),{command:target.replay.command});
  ck("audit_exact_command",eq(target.endpoint_audit.command,[restore.runtime.compiler,"-j1","-DwarningAsError=true",target.build.log.replace("strict-build-0.log","AuditTarget0.lean")]),{command:target.endpoint_audit.command});
  ck("audit_imports_actual_compiled_module",E.audit_source==="import "+mod+"\n#print axioms "+ep+"\n"&&target.audit_source_sha256===pin("audit_source").sha256,{audit_source:pin("audit_source"),endpoint:ep});
  const ax=[...E.axiom_log.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)].map(x=>[x[1],x[2].split(",").map(s=>s.trim()).filter(Boolean)]);
  const wanted=["propext","Classical.choice","Quot.sound"];
  ck("one_imported_axiom_record",ax.length===1&&ax[0][0]===ep&&eq(ax[0][1],wanted)&&eq(target.axioms,{[ep]:wanted})&&eq(target.build_axioms,target.axioms),{axioms:target.axioms});
  ck("strict_replay_audit_same_object",target.object_unchanged_after_replay===true&&target.source_unchanged===true&&target.object_unchanged===true&&target.strict_object_and_replayed_object_identical===true&&master.source_and_object_inputs_unchanged===true,{object:expected.object,unchanged_after_replay:target.object_unchanged_after_replay});
  ck("native_summary_exact_target",summary.targets.length===1&&summary.targets[0].module===mod&&summary.targets[0].receipt_sha256===pin("target").sha256&&summary.targets[0].source_sha256===expected.source.sha256&&summary.targets[0].object_sha256===expected.object.sha256&&summary.targets[0].accepted===true&&eq(summary.targets[0].exits,{build:0,replay:0,endpoint_audit:0})&&eq(summary.blocked_targets,[]),{summary:pin("target_summary")});
  const gw=get("gate_wrapper"),gi=get("gate_invocation");
  ck("wrapper_gate_success_exact_master",gw.status==="GATE_PASSED"&&gw.actual_master_status==="passed"&&gw.exit_code===0&&gw.outer_wall_timeout===false&&gw.master_sha256===pin("master").sha256&&gw.native_context_sha256===pin("native_context").sha256&&eq(gw.completed_targets,[mod]),{wrapper:pin("gate_wrapper"),master:pin("master")});
  ck("one_gate_invocation_identity",eq(gw.argv,gi.argv)&&eq(gw.job_provenance,gi.job_provenance)&&gw.job_provenance.workflow_source_commit===pub.original_head&&gw.job_provenance.run_id===String(pub.original_run)&&gw.job_provenance.run_attempt==="1"&&gw.job_provenance.wrapper_plan_sha256===pin("wrapper_plan").sha256,{provenance:gw.job_provenance});
  ck("native_packaging_succeeded_before_collection",get("package").status==="PACKER_PASSED"&&get("package").exit_code===0&&get("package").outer_wall_timeout===false&&get("package").argv.includes(pin("master").sha256)&&get("package").argv.includes(pin("artifact_manifest").sha256),{packager:pin("package"),collector_http_status:401});
  const guardSnippets=[
    ["source_policy","assert not re.search(r\"\\b(sorry|admit|axiom|native_decide|implemented_by)\\b\", source.read_text())"],
    ["no_old_target_overwrite",'assert not target.exists() and not intake.file_at(payload, binding["object"]).exists()'],
    ["complete_old_source_integrity",'assert sha(intake.file_at(payload, binding["source"])) == binding["source_sha256"]'],
    ["complete_old_object_integrity",'assert sha(intake.file_at(payload, binding["object"])) == binding["object_sha256"]'],
    ["exact_library_object_set",'assert {p.relative_to(payload).as_posix() for p in (payload / "lib").rglob("*.olean")} == expected'],
    ["runtime_compiler_hash",'assert sha(compiler) == runtime["compiler_sha256"] == COMPILER_SHA'],
    ["runtime_checker_hash",'assert sha(checker) == runtime["checker_sha256"] == CHECKER_SHA'],
    ["post_action_integrity",'util.run_targets(config, out, payload, compiler, checker, env, receipt, record, generated, check_inputs)\n        check_inputs()']
  ];
  for(const [name,s] of guardSnippets)ck("executed_gate_guard/"+name,E.gate_controller.includes(s),{controller:pin("gate_controller"),exact_snippet:s});
  const utilitySnippets=[
    ["allowed_standard_axioms","ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}"],
    ["axiom_subset",'assert all(set(value) <= ALLOWED_AXIOMS for value in found.values())'],
    ["compiler_error_rejection","assert action['status'] == 'passed' and action['exit_code'] == 0, ('Strict compilation failed', name)"],
    ["replay_error_rejection","assert action['status'] == 'passed' and action['exit_code'] == 0, ('Official replay failed', name)"],
    ["imported_audit_error_rejection","assert action['status'] == 'passed' and action['exit_code'] == 0, ('Endpoint audit failed', name)"],
    ["same_object_hash","target['object_unchanged_after_replay'] = sha(obj) == generated[name]; save()"],
    ["imported_build_axioms_equal","assert target['axioms'] == target['build_axioms'] and sha(audit) == target['audit_source_sha256']"],
    ["memory_cap","resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))"]
  ];
  for(const [name,s] of utilitySnippets)ck("executed_utility_guard/"+name,E.gate_utility.includes(s),{utility:pin("gate_utility"),exact_snippet:s});

  const rb=get("root_original_binding"),wm=get("root_whole_manifest"),aa=get("root_archive_audit");
  ck("root_original_binding_exact_authority",pin("root_original_binding").git_blob==="a7fee16043c989072c2cfb61ec44ea58d1dbdfe4"&&eq(rb.original_publication,pin("publication"))&&eq(rb.canonical_tree.whole,pin("root_whole_manifest"))&&eq(rb.archive_audit,pin("root_archive_audit")),{binding:pin("root_original_binding"),whole:pin("root_whole_manifest"),archives:pin("root_archive_audit")});
  ck("root_partial_tree_exact_first1950",rb.canonical_tree.current===pub.current_tree&&rb.canonical_tree.base===pub.base_tree&&rb.canonical_tree.committed_files===1950&&rb.canonical_tree.prepared_files===1953&&rb.canonical_tree.successful_flushes===36&&wm.tree===pub.current_tree&&wm.base_tree===pub.base_tree&&eq(wm.committed_file_slice,{start_inclusive:0,end_exclusive:1950,prepared_total:1953}),{tree:pub.current_tree,committed:1950,prepared:1953});
  ck("root_complete_canonical_audit_reused",wm.status==="PASS_ALL_SEVEN_EVIDENCE_PARTS_CREATED_AND_FULL_READBACK"&&wm.check_count===32540&&wm.complete_node_count===274&&wm.entry_count===1950&&wm.additions===1950&&wm.overwrites===0&&wm.deletions===0&&wm.opaque_reads===0&&wm.checks_encoding_reconstruction_verified===true,{root_checks:wm.check_count,nodes:wm.complete_node_count,files:wm.entry_count,reused_without_rebuilding_original_tree:true});
  ck("root_exact_original_subtree",rb.canonical_tree.subtree==="3e36790d7eb75c32cd8896a4da5c53b22203067a"&&wm.subtree.git_tree===rb.canonical_tree.subtree&&wm.subtree.path===root.slice(0,-1)&&wm.subtree.files===1950,{subtree:wm.subtree});
  ck("root_original_archive_audit_closed",aa.status==="PASS"&&aa.check_count===3891&&aa.checks.length===3891&&aa.checks.every(x=>x.pass===true)&&eq(aa.original_publication,pin("publication"))&&eq(aa.whole,pin("root_whole_manifest"))&&aa.binary_reads===0&&aa.original_requests===0,{audit:pin("root_archive_audit"),root_checks:3891});
  ck("root_preserved_collector_vs_native_distinction",rb.collector.conclusion==="failure"&&eq(rb.collector.failure,pub.failed_api_request)&&rb.producer.conclusion==="success"&&rb.producer.ownlog_guard==="POSSIBLY_CONSUMED_FOREVER_LOST_RESPONSE_NEVER_RETRY"&&rb.native_admission==="PENDING_INDEPENDENT_SEMANTIC_REVIEW",{collector:rb.collector.conclusion,native:rb.producer.conclusion,producer_ownlog:rb.producer.ownlog_guard});
  ck("root_no_unrequested_recovery",rb.binary_reads===0&&rb.original_requests===0&&rb.ref_actions===0&&rb.compiler_calls===0&&rb.intake_calls===0&&rb.own_artifact.status==="UNREQUESTED_UNNECESSARY",{binary_reads:0,original_requests:0,ref_actions:0,compiler_calls:0,intake_calls:0});
  ck("root_complete_archive_pair_exact",eq(rb.complete_archives.map(x=>({artifact_id:x.artifact_id,bytes:x.bytes,sha256:x.sha256,parts:x.parts})),[rp,dp].map(x=>({artifact_id:x.artifact_id,bytes:x.archive_bytes,sha256:x.archive_sha256,parts:x.parts.length}))),{archives:rb.complete_archives});
  ck("root_eight_proof_carriers_complete",rb.native_proof_carriers.length===8&&aa.proof_carriers.length===8,{carriers:rb.native_proof_carriers.map(x=>x.git_blob)});
  for(const carrier of rb.native_proof_carriers)for(const f of carrier.files){const row=byPath.get(f.path);ck("root_native_proof_carrier/"+carrier.git_blob+"/"+f.origin.zip_member,!!row&&eq({...row,index:undefined},f)&&f.git_blob_sha===carrier.git_blob,{path:f.path,pin:pinRow(f),index:row?.index});}
  ck("root_prepared_tail_exact_and_qualified",rb.prepared_unflushed.length===3&&rb.prepared_unflushed.every((r,i)=>eq(Object.fromEntries(Object.entries(r).filter(([k])=>k!=="status")),tail[i]))&&eq(rb.prepared_unflushed.map(r=>r.status),["BLOB_UPLOAD_COMPLETED_POINTER_UNFLUSHED_OPAQUE","INLINE_TEXT_PREPARED_UNCREATED_NEVER_FETCH","BLOB_UPLOAD_COMPLETED_POINTER_UNFLUSHED_OPAQUE"]),{statuses:rb.prepared_unflushed.map(r=>r.status)});
  ck("root_late_source_delta_not_fetched",rb.failed_next_member.computed_blob===failedUpload[0].expected_git_blob&&rb.failed_next_member.status==="POST_401_NOT_A_CREATED_BLOB_NEVER_FETCH"&&rb.last_member.includes("transport_artifact.json remains unprocessed"),{failed_member:rb.failed_next_member,last_member:rb.last_member});
  ck("root_whole_seven_part_inventory",wm.part_count===7&&wm.saved_parts.length===7&&wm.components.length===2,{parts:wm.part_count,components:wm.components});
  for(const comp of wm.components){let offset=0;const parts=wm.saved_parts.filter(p=>p.component===comp.name);for(let i=0;i<parts.length;i++){const p=parts[i];ck("root_whole_component_descriptor/"+comp.name+"/"+i,p.index===i&&p.offset===offset&&p.characters===p.bytes&&/^[a-f0-9]{40}$/.test(p.git_blob)&&/^[a-f0-9]{64}$/.test(p.sha256),{git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes,offset:p.offset});offset+=p.characters;}ck("root_whole_component_coverage/"+comp.name,parts.length===comp.parts&&offset===comp.characters,{parts:parts.length,characters:offset,root_complete_readback_reused:true});}

  return {schema:"p196.e8.prefix-clock.native-independent-semantic-checks.v1",reviewer:"frontier_audit",status:C.every(x=>x.result==="PASS")?"PASS_ALL_REPRODUCED_SEMANTIC_CHECKS":"FAIL",check_count:C.length,pass_count:C.filter(x=>x.result==="PASS").length,failed_checks:C.filter(x=>x.result==="FAIL"),checks:C,endpoint:{module:mod,name:ep,header:endpoint.header,header_pin:endpoint.header_pin,source:expected.source,object:expected.object,target:expected.target,master:expected.master},required_dependency_names:[...required].sort(),toolchain_leaves:[...tools].sort(),collector_publication_qualification:{status:pub.status,committed_rows:1950,prepared_tail_rows:tail,failed_source_delta:failedUpload[0],all_gate_manifest_entries_committed:true},actions:{original_requests:0,opaque_body_reads:0,local_source_commit_or_tree_requests:0,compiler_invocations:0,checker_invocations:0,ref_mutations:0}};
}
