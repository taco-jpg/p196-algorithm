function derivePrefix83RepairSourceIdentity(baseActiveManifestRaw, correctedFirstSourceRaw, H, canonical){
 const need=(condition,message)=>{if(!condition)throw Error(message)};
 const hash=raw=>H.sha256(H.utf8(raw));
 const git=raw=>H.sha1(H.utf8("blob "+H.utf8(raw).length+"\0"+raw));
 need(typeof baseActiveManifestRaw==="string"&&H.utf8(baseActiveManifestRaw).length===168394&&hash(baseActiveManifestRaw)==="057267f1034057897226ff87d954b81d232596498cd2924418c181945fcb1aee","Exact original8064 active manifest is required");
 need(typeof correctedFirstSourceRaw==="string"&&H.utf8(correctedFirstSourceRaw).length>0,"A complete owner-supplied first-source UTF8 body is required; no source hash is guessed");
 const c=JSON.parse(baseActiveManifestRaw), originalTarget=JSON.parse(JSON.stringify(c.targets[0]));
 need(c.activation_enabled===true&&c.accepted_imports.length===83&&c.targets.length===2&&c.endpoint_count===9&&c.new_native_stage_count_max===6,"Wrong original83/2/9/6 projection");
 need(hash(canonical(c.accepted_imports))==="bc43ee4ec096e5b25912ade9a7520ac6e1edda2d1560d3bde179a84c29dbe96e","Original83 rows changed");
 const scope=x=>hash(canonical(Object.fromEntries(["targets","accepted_imports","same_witness_contract"].map(k=>[k,x[k]]))));
 need(scope(c)==="9c457d3cd6198c85d86a8035e6b88f6461083e15a9e22f66d4d9d1d4818775fc","Original scope is not reproducible");
 const identity={bytes:H.utf8(correctedFirstSourceRaw).length,sha256:hash(correctedFirstSourceRaw),git_blob:git(correctedFirstSourceRaw)};
 c.targets[0].source_bytes=identity.bytes;c.targets[0].source_sha256=identity.sha256;c.targets[0].source_git_blob=identity.git_blob;
 const projectedScope=scope(c),sameSource=identity.sha256===originalTarget.source_sha256;
 const inverse=JSON.parse(JSON.stringify(c));inverse.targets[0]=originalTarget;
 need(canonical(inverse)===canonical(JSON.parse(baseActiveManifestRaw)),"Three-field source projection inverse differs");
 return {
  schema:"manager181-prefix83-next-repair-source-identity-projection-v1",
  status:sameSource?"BASELINE_SOURCE_REPRODUCED_NO_NEW_SOURCE":"DERIVED_SOURCE_IDENTITY_AND_SCOPE_ONLY_NOT_EXECUTABLE_PACKET",
  baseline_source:{bytes:originalTarget.source_bytes,sha256:originalTarget.source_sha256,git_blob:originalTarget.source_git_blob},
  candidate_source:identity,
  original_native_scope_sha256:"9c457d3cd6198c85d86a8035e6b88f6461083e15a9e22f66d4d9d1d4818775fc",
  projected_native_scope_sha256:projectedScope,
  projected_targets:c.targets,
  changed_target_fields:["targets[0].source_bytes","targets[0].source_sha256","targets[0].source_git_blob"],
  accepted_original83_rows_sha256:"bc43ee4ec096e5b25912ade9a7520ac6e1edda2d1560d3bde179a84c29dbe96e",
  full_inverse_passed:true,
  new_source_review:null,new_source_allocation:null,new_operational_release:null,
  runnable_packet:null,current_host_admission:null,current_scope_priority:null,fresh_census:null,final_grant:null,
  new_native_calls:0,proof_acceptance:null
 };
}