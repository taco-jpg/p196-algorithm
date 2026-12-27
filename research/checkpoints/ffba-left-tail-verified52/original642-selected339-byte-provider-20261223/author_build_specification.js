function buildCopy339Spec(old,files,H) {
 const s=JSON.parse(JSON.stringify(old)), id=t=>H.id(t);
 s.schema="p196-original642-selected339-byte-provider-spec/v1";
 s.artifact={id:17963728668,size_in_bytes:1117023216,sha256:"de4b2ae3db1a25ef26e25df61f173647525710cf2c7f0aa1d88e40abc4a519a1",workflow_run:JSON.parse(files["retained_artifact_metadata.json"])[0].workflow_run};
 s.authority={accepted_count:673,core_sha256:id(files["core673.json"]).sha256,accepted_publication:"9cc6e532dcafb796ce0f658ef035b9c163963255",accepted_tree:"a71547ad5bcde32ec16672a639db648bdb8ad02e"};
 s.original={run:52079273754,job:161031899411,attempt:1,head:"28edc112a8d881bd12a21f22c47490d20332f36e",original_log_acquisition:"PERMANENTLY_CLOSED_NOT_READ_BY_PROVIDER",acceptance_projection_sha256:id(files["original642_acceptance_projection.json"]).sha256,root_intake_sha256:id(files["root_authority/original642_root_intake.json"]).sha256,successful_prefix_ordinals:[672,673],whole_batch_passed:false,failed_target_position:3,unattempted_target_count:19,no_failed_target_object_selected:true};
 s.selected_pairs=339;s.selected_source_object_members=678;s.selected_pair_bytes=265746537;
 s.selected_manifest={path:"selected339_pairs.json",...id(files["selected339_pairs.json"])};
 s.selected_groups={ORIGINAL642_SELECTED337_INPUT:337,ORIGINAL642_ACCEPTED_SUCCESS_PREFIX:2};
 const r=s.auxiliary_runtime_archive;r.archive_suffix="p196_native642_original641_copy337/runtime/P196_Completion36_Runtime_51818078399.zip";r.original_absolute_path="/home/runner/work/_temp/"+r.archive_suffix;r.full_archive_member=null;r.crc32=null;r.archive_mode=null;
 s.selected_total_bytes=826163115;s.opened_member_body_limit=679;
 s.member_identity.reviewed_work_roots=["p196_native642_original641_copy337/lean","p196_native642_late_repeated_remaining/lean","p196_native642_original641_copy337/runtime"];
 s.member_identity.scope="Only678 exact accepted source/object bodies and one saved runtime ZIP body may be opened. No original log or other nested archive body is opened. Raw archive permissions and CRC values are not pre-copy pins.";
 s.guards.max_archive_expanded_bytes=1117023216;s.guards.transport_disk_free_minimum_bytes=2010295195;
 s.explicit_transport_bound_delta={prior_provider_sha256:id(files["history/copy_original641_selected337.py"]).sha256,prior_expanded_bytes:1094801889,new_expanded_bytes:1117023216,new_bound_equals_exact_enclosing_artifact_bytes:true,executed_upload_compression_level:0,authority:"Exact Root original642 artifact and accepted673 continuation; transport size only, unchanged native guards.",authorization_file:"transport_bound_authorization.json",excluded_enclosing_archives_by_original642_upload:[{archive_suffix:"p196_native642_original641_copy337/P196_Original641_52072994172.zip",body_open_or_extraction_allowed:false}],proof_guards:{rlimit_as_bytes:8589934592,rlimit_cpu_seconds:1200,subprocess_wall_timeout_seconds:1200,max_heartbeats:4000000,unchanged:true}};
 s.input_pins=Object.fromEntries(Object.keys(files).sort().map(p=>[p,id(files[p])]));
 return s;
}
