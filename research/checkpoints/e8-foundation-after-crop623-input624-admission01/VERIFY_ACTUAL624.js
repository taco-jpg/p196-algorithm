function verifyFoundationActual624(B,H,G){
const checks=[],eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b))}),ck=(id,v)=>checks.push({id,pass:!!v});
const row=suffix=>{const x=B.metadata.find(x=>x.path.endsWith(suffix));if(!x)throw Error("metadata "+suffix);return x;},j=s=>row(s).json;
const map=j("/prefix_intake/modules.json"),receipt=j("/prefix_intake/intake_receipt.json"),plan=j("/prefix_intake/source_pins.json"),pack=j("/packed/PACK_RECEIPT.json"),parts=j("/original_member_parts/18011861910/packed/intake_delta_content.zip/PARTS.json"),pub=B.publication;
for(const x of B.metadata)eq("full_metadata."+x.path,G.textPin(x.text),x.pin);
eq("metadata.count",B.metadata.length,14);eq("map.parent_count",Object.keys(B.parent_map.json).length,623);eq("map.actual_count",Object.keys(map).length,624);
const name=B.acceptance.json.module;
eq("map.only_added_module",Object.keys(map).filter(n=>!Object.hasOwn(B.parent_map.json,n)),[name]);
for(const[n,r]of Object.entries(B.parent_map.json))eq("map.old_complete_record."+n,map[n],r);
const f=map[name],a=B.acceptance.json,m=B.master.json,t=B.target.json,p=f.provenance;
eq("new.source_sha256",f.source_sha256,a.source.sha256);eq("new.object_sha256",f.object_sha256,a.object.sha256);
eq("new.source_path",f.source,"sources/"+name.replaceAll(".","/")+".lean");eq("new.object_path",f.object,"lib/"+name.replaceAll(".","/")+".olean");
eq("new.imports",f.imports,m.new_source_bindings[name].imports);eq("new.endpoints",f.endpoints,[a.endpoint]);
eq("new.target_receipt",p.target_receipt_sha256,B.target.pin.sha256);eq("new.master_receipt",p.master_sha256,B.master.pin.sha256);
eq("new.full_original_binding",p.original_source_binding,m.new_source_bindings[name]);eq("new.original_input_map",p.original_input_map_sha256,B.parent_map.pin.sha256);
for(const key of ["source_commit","source_tree","native_run_id","native_context_sha256"])eq("new.provenance."+key,p[key],m[key]);
eq("new.retained_historical_classification",p.classification,"NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE");
eq("new.no_publication_identity",p.publication_commit,null);eq("new.source_not_publication",p.native_source_commit_is_not_publication_identity,true);
eq("prior.accepted_status",a.status,"ACCEPTED_EXACT_PASSED_PREFIX_ONE_MODULE_ONE_ENDPOINT");eq("prior.strict_replayed_object",a.strict_object_and_replayed_object_identical,true);eq("prior.master_failed",m.status,"failed");eq("prior.only_passed_target",m.completed_targets,[name]);eq("prior.target_object",t.object_sha256,a.object.sha256);
for(const n of ["P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions","P196.NeutralNineCap.EightBulkFifteenPrefixExclusion"])eq("excluded.unaccepted."+n,Object.hasOwn(map,n),false);
eq("receipt.actual_map_sha",receipt.modules_sha256,row("/prefix_intake/modules.json").pin.sha256);eq("receipt.actual_plan_sha",receipt.source_plan_sha256,row("/prefix_intake/source_pins.json").pin.sha256);
eq("receipt.parent_receipt",receipt.parent_intake_receipt_sha256,B.parent_receipt.pin.sha256);
eq("receipt.counts",[receipt.pairs,receipt.reused_existing_pair_count,receipt.accepted_target_count],[624,623,1]);
eq("receipt.no_proofs",[receipt.compilers_invoked,receipt.checkers_invoked,receipt.graph_queries_invoked,receipt.new_mathematical_results_in_this_intake],[0,0,0,0]);
eq("receipt.status",receipt.status,"EXACT_AFTER_FIXED_SCALAR_MOVING622_NATIVE_RESULTS_RESTORED_NO_PROOF_EXECUTION");
eq("receipt.original_bytes",receipt.all_original_bytes_unchanged,true);eq("receipt.unaccepted_objects",receipt.unaccepted_objects_preserved_but_excluded,{});
eq("receipt.artifact_exact_plan",receipt.artifact,plan.transport_artifact);eq("plan.same_runtime",plan.runtime,B.parent_plan.json.runtime);
eq("plan.current_intake_sha",plan.intake_sha256,"e0fb3da2de6fac53dd4f1ea218a8bd5f65ae8aeb88ed0918e0304c66cbdc2f55");
eq("plan.accepted_order",plan.transport_artifact.accepted_target_order,[name]);eq("plan.native_head",plan.transport_artifact.source_commit,m.source_commit);
eq("plan.full_selected_target",plan.transport_artifact.accepted_targets[name],{source_sha256:a.source.sha256,object_sha256:a.object.sha256,receipt_sha256:B.target.pin.sha256});
eq("ancestry.root_unchanged",receipt.ancestry.root_input,B.parent_receipt.json.ancestry.root_input);
eq("ancestry.forest_unchanged",receipt.ancestry.forest,B.parent_receipt.json.ancestry.forest);
eq("ancestry.one_native_edge",receipt.ancestry.serial_native_edges,B.parent_receipt.json.ancestry.serial_native_edges+1);
eq("ancestry.one_depth",receipt.ancestry.maximum_effective_ancestry_depth,B.parent_receipt.json.ancestry.maximum_effective_ancestry_depth+1);
const v=receipt.native_source_verification,b=v.binding;
eq("native.original_local_commit",b.source_commit,m.source_commit);eq("native.original_local_tree",b.source_tree,m.source_tree);
eq("native.packet_exact",b.source_packet,plan.transport_artifact.native_source_packet);eq("native.archived_programs_not_executed",b.archived_programs_executed,false);
const source=b.tracked_inputs[m.new_source_bindings[name].path];eq("native.full_foundation_source",source,{sha256:a.source.sha256,bytes:a.source.bytes,git_blob:a.source.git_blob,git_mode:"100644"});
ck("native.all_saved_git_validation_commands_pass",v.observation.commands.every(x=>x.exit_code===0));
const actual={intake_receipt_sha256:row("/prefix_intake/intake_receipt.json").pin.sha256,modules_sha256:row("/prefix_intake/modules.json").pin.sha256,pairs:624,source_plan_sha256:row("/prefix_intake/source_pins.json").pin.sha256};
eq("pack.actual_tuple",pack.accepted_input,actual);eq("producer.actual_tuple",j("/evidence/ACTUAL_INTAKE_BINDINGS.json"),actual);
const successor=j("/evidence/SUCCESSOR_TRANSPORT_BINDINGS.json");eq("producer.successor_tuple",successor.actual_intake,actual);eq("producer.successor_status",successor.status,"EXACT_SUCCESSOR_INTAKE_TRANSPORT_PASS");eq("producer.no_proofs",[successor.compiler_invocations,successor.checker_invocations,successor.query_invocations],[0,0,0]);
eq("pack.status",pack.status,"EXACT_DELTA_CONTENT_TRANSPORT_PACK_PASS");eq("pack.no_invocations",pack.proof_or_intake_invocations,0);eq("pack.no_original_rewrite",[pack.original_source_unchanged,pack.original_receipts_rewritten,pack.base_archive_modified],[true,false,false]);
eq("pack.sha",parts.original_member_sha256,pack.delta_archive_sha256);eq("pack.bytes",parts.original_member_bytes,pack.delta_archive_bytes);eq("pack.whole_blob_uncreated",parts.original_member_git_blob_created,false);
eq("pack.no_expand_recompress",[parts.inner_archive_expanded,parts.recompression],[false,false]);
eq("publication.original_order",pub.artifacts.map(x=>x.artifact_id),[18012261453,18011861910]);eq("publication.status",pub.status,"IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF");eq("publication.complete_raw",pub.all_original_archive_bytes_preserved,true);eq("publication.selected_complete",pub.selected_member_publication_complete,true);eq("publication.individual_all_false",pub.all_original_members_individually_published,false);
eq("publication.current_head",pub.publisher_commit,"296d0041070beb624a0d43ccf0ac74899b94be19");eq("publication.current_run",pub.publisher_run,52203652701);eq("publication.original_run",pub.original_run,52195700673);
const pubfiles=new Map(pub.files.map(x=>[x.path,x]));eq("publication.unique_files",pubfiles.size,151);
function checkParts(label,rows,total){let offset=0;for(let i=0;i<rows.length;i++){const p=rows[i],r=pubfiles.get(p.path);eq(label+"."+i+".offset",p.offset,offset);ck(label+"."+i+".bounded",0<p.bytes&&p.bytes<=4194304);ck(label+"."+i+".in_complete_tree",r);if(r){eq(label+"."+i+".identity",[p.bytes,p.sha256,p.git_blob_sha],[r.bytes,r.sha256,r.git_blob_sha]);}offset+=p.bytes;}eq(label+".complete_byte_count",offset,total);}
checkParts("packed",parts.parts,277294302);eq("packed.parts_count",parts.parts.length,67);
for(const [id,size,sha]of [[18012261453,445,"c7c124784f79af1ce13a9845d94474d52d4bcfedb6a0cef4e0954797a3245be8"],[18011861910,289189334,"9c77c014efb0b8334e48304bf42f4dc8dce7c86f9010494fe4e7f16ef62447f0"]]){
const q=j("/original_archives/"+id+"/PARTS.json");eq("archive."+id+".identity",[q.artifact_id,q.archive_bytes,q.archive_sha256],[id,size,sha]);eq("archive."+id+".not_recompressed",q.recompression,false);checkParts("archive."+id,q.parts,size);
}
const directory=j("/archive_directories/18011861910.json");eq("directory.literal_generic_FAIL",directory.size_guard_verdict,"FAIL");eq("directory.only_checked_exception",directory.packed_exception_member,"packed/intake_delta_content.zip");eq("directory.actual_sizes",[directory.member_count,directory.expanded_bytes,directory.maximum_member_bytes],[159,369886288,277294302]);
const upload=j("/original_upload_receipt/ACTUAL_UPLOAD.json");eq("upload.data_id",upload.ACTUAL_ARTIFACT_ID,"18011861910");eq("upload.no_native_retry",upload.original_foundation_native_retried,false);eq("upload.no_proof",[upload.proof_actions,upload.runtime_downloads],[0,0]);
eq("whole.actual_output_tree",B.whole.tree,pub.output_tree);eq("whole.exact_base_tree",B.whole.base_tree,pub.base_tree);eq("whole.failed",B.whole.failures.length,0);eq("whole.files",B.whole.additions.length,151);
return{schema:"p196.e8.foundation-actual624-semantic-admission-checks.v1",status:checks.every(x=>x.pass)?"PASS_ACTUAL624_MATCHES_ACCEPTED_CROP623_PLUS_FOUNDATION":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass),new_theorems:0,new_accepted_runtime_maps:checks.every(x=>x.pass)?1:0,compiler_calls:0,replays:0,original_requests:0,opaque_body_reads:0};
}