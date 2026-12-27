function buildCopy339Consumer(old,s,code,H) {
 const c=JSON.parse(JSON.stringify(old));
 c.schema="p196-original642-provider-consumer-interface/v1";
 c.packet_directory="research/checkpoints/ffba-left-tail-verified52/original642-selected339-byte-provider-20261223";
 c.script="copy_original642_selected339.py";c.script_identity=H.id(code);
 c.specification="copy642_spec.json";c.specification_identity=H.id(JSON.stringify(s,null,2)+"\n");
 c.receipt_file="copy642_receipt.json";c.members_file="selected339_members.json";c.members_sha256_field="selected339_manifest_sha256";
 c.receipt_expected={schema:"p196-original642-selected339-byte-copy-receipt/v1",status:"PASS_BYTE_COPY_ORIGINAL642_SELECTED339_AND_RUNTIME_ONLY",provider_authority_count:673,artifact_id:17963728668,artifact_run_id:52079273754,artifact_head:s.original.head,expected_zip_sha256:s.artifact.sha256,expected_zip_bytes:1117023216,core673_sha256:s.authority.core_sha256,copy_spec_sha256:c.specification_identity.sha256,historical_downloader_sha256:s.input_pins["historical_inventory_downloader.py"].sha256,download_attempts:1,copied_pairs:339,copied_source_files:339,copied_object_files:339,copied_runtime_archives:1,selected_pair_bytes:265746537,selected_bytes:826163115,opened_archive_member_bodies:679,archive_prefix_previously_observed:false,new_acceptance_claim:false,original642_gate_or_intake_reexecuted:false,ready_for_new_proof_gate:false,prior_authority_reused_without_reassessment:true,actual_zip_sha256:s.artifact.sha256,download_status:"DOWNLOADED_EXACT_ZIP"};
 c.typed_dynamic_fields={new_job:old.typed_dynamic_fields.new_job,first_observed_archive_prefix:"String first observed by unique suffix matching in the exact original642 ZIP; identical for all679 selected members. No original641 observation is carried forward.",actual_zip_sha256:"Must equal expected_zip_sha256.",download_status:"DOWNLOADED_EXACT_ZIP",actual_archive_member_count:"Integer <=10000, including directory entries and unselected members.",actual_archive_expanded_bytes:"Integer <=1117023216; whole directory sum, not merely copied bytes.",selected339_manifest_sha256:"SHA256 of actual emitted member-manifest bytes.",transport_disk_free_before:"Integer >=2010295195.",runtime_archive:old.typed_dynamic_fields.runtime_archive};
 c.emitted_pair_shape.provenance="ORIGINAL642_SELECTED337_INPUT or ORIGINAL642_ACCEPTED_SUCCESS_PREFIX";
 c.runtime_archive=JSON.parse(JSON.stringify(s.auxiliary_runtime_archive));
 c.downloaded_enclosing_zip_relative="P196_Original642_52079273754.zip";
 c.failure.partial_manifest="selected339_members.partial.json";
 c.future_consumer_obligation="Compare all339 current module/import/source/object tuples and actual files to the then-current accepted catalog; this provider's authority remains673. Retain all guards and do not treat the byte-copy receipt as new proof acceptance.";
 return c;
}
