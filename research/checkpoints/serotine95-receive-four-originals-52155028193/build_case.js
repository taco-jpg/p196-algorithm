function buildFourReceivingCase(I,H) {
 const read=n=>JSON.parse(I.files[n].text),s=read("scope"),t=read("full_types"),u=read("union"),a=read("acceptance"),b=read("bundle"),base=read("template_case");
 const pair=x=>({bytes:x.bytes,sha256:x.sha256}),available=new Map(u.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}]));
 const providers=I.selection.map(module=>{
  const index=s.targets.findIndex(x=>x.module===module),target=s.targets[index],record=a.accepted.find(x=>x.module===module),full=t.modules.find(x=>x.module===module);
  if(index<0||!record||!full)throw Error("Selected original accepted identity missing");
  const p={module,original_target_index:index+1,imports:target.imports,
   source:{bytes:target.source_bytes,sha256:target.source_sha256,git_blob:target.source_git_blob},
   audit:{bytes:target.audit_bytes,sha256:target.audit_sha256,git_blob:target.audit_git_blob},object:record.object};
  p.source_authority={commit:target.source_origin_commit,path:target.source_origin_path,...p.source};
  p.audit_authority={commit:target.audit_origin_commit,path:target.audit_origin_path,...p.audit};
  p.accepted_record=record;p.endpoints=target.endpoints;p.full_type=full;
  const path=module.replace(/\./g,"/"),number=String(index+1).padStart(2,"0");
  p.member_paths={source:"actual-target-files/"+path+".lean",object:"actual-target-files/"+path+".olean",audit:"original-target-inputs/"+module+"/audit.lean.txt",accepted_record:"accepted-modules/"+module+".json",compile_receipt:"stages/"+number+"-compile.json",replay_receipt:"stages/"+number+"-replay.json",audit_receipt:"stages/"+number+"-audit.json"};
  p.direct_dependency_pins=Object.fromEntries(p.imports.map(dep=>{const x=available.get(dep);if(!x)throw Error("Missing earlier accepted dependency "+dep);return [dep,x];}));
  p.accepted_key=null;p.acceptance_kind="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT";p.saved_stage_records=[];
  available.set(module,{source:pair(p.source),object:pair(p.object)});return p;
 });
 return {schema:"p196-original-group-receiving-case-v1",case_id:"run-"+a.identity.run_id,
  purpose:"Receive exactly four accepted FIVE104 objects; preserve the complete original five-target map and original104 context without recompilation.",
  original:{...a.identity,artifact_id:b.artifact.id,artifact_name:b.artifact.name,zip_bytes:b.zip.bytes,zip_sha256:b.zip.sha256,tar_member:b.raw_tar_gzip.member,tar_bytes:b.raw_tar_gzip.bytes,tar_sha256:b.raw_tar_gzip.sha256},
  original_conclusion:a.original_job_conclusion,full_cohort_acceptance_present:a.full_cohort_native_acceptance,
  original_source_packet_commit:s.source_commit,original_scope_pin:I.files.scope.pin,original_scope:s,original_partition:a.partition,
  dependency_context_sha256:a.accepted[0].dependency_context_sha256,original_old_module_count:s.old_module_count,
  expected_old_objects:Object.fromEntries(u.providers.map(p=>[p.module,pair(p.object)])),original_accepted_records:a.accepted,runtime:base.runtime,
  original_terminal_latch:"CLOSED_SPENT1",saved_parser_latch:"CLOSED_SPENT1",
  archive_latch:{owner:"Root95",state:"UNREQUESTED0",requests:0,maximum_requests:1,evidence:"Actual saved NATIVE_OUTCOME and ORIGINAL_BUNDLE_PIN at the completed retirement bind the current Root-owned archive latch; no global absence claim."},
  shared_member_paths:base.shared_member_paths,providers,
  limits:{max_zip_bytes:b.zip.bytes,max_zip_members:base.limits.max_zip_members,max_zip_uncompressed_bytes:b.raw_tar_gzip.bytes,max_tar_gzip_bytes:b.raw_tar_gzip.bytes,max_tar_members:base.limits.max_tar_members,max_total_uncompressed_bytes:base.limits.max_total_uncompressed_bytes,max_metadata_bytes:base.limits.max_metadata_bytes,max_object_bytes:Math.max(...providers.map(p=>p.object.bytes)),max_selected_total_bytes:providers.reduce((n,p)=>n+p.source.bytes+p.audit.bytes+p.object.bytes,0)+(3+4*providers.length)*base.limits.max_metadata_bytes},
  output_prefix:I.output_prefix,selected_member_count:3+7*providers.length};
}