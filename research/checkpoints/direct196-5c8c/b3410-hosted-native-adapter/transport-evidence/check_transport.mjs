// Transport metadata only. No network, archive decoding, provider execution or Lean invocation.
export function checkTransport(input, hashText) {
  const checks = [];
  const add = (id, pass, detail = null) => checks.push({id, pass: Boolean(pass), detail});
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const triple = p => ({bytes:p?.bytes, sha256:p?.sha256, git_blob:p?.git_blob});
  const valid = p => p && Number.isSafeInteger(p.bytes) && p.bytes > 0 &&
    /^[0-9a-f]{64}$/.test(p.sha256) && /^[0-9a-f]{40}$/.test(p.git_blob);
  const json = name => JSON.parse(input[name]);
  const refs = json("CHECK_INPUTS.json");
  for (const [path,p] of Object.entries(refs.files))
    add("input-pin:"+path, typeof input[path] === "string" && eq(hashText(input[path]),triple(p)));
  const M=json("MANIFEST.json"), T=json("transport129.corrected.json");
  const O=json("reference/original_transport.json"), P=json("reference/source_plan.json");
  const R=json("route_corrections.json"), V=json("metadata_observations.json");
  const oldReview=json("reference/original_metadata_report.json"), note=json("reference/codec_note.json");
  add("metadata-scope",M.status==="EXACT129_LOCATORS_COMPLETE_RECEIVER_VERIFICATION_PENDING");
  add("reuse3325-not-rerun",oldReview.passed===3325 && oldReview.failed===0 && M.reused_metadata_review.reexecuted===false);
  add("complete-selected129",T.rows.length===129 && Object.keys(P.providers).length===129 && M.provider_count===129);
  add("unique129-modules",new Set(T.rows.map(r=>r.module)).size===129);
  add("unchanged-plan-pin",eq(triple(M.source_plan),hashText(input["reference/source_plan.json"])) &&
    eq(T.selected_plan,triple(M.source_plan)));
  add("complete-table-pin",eq(triple(M.provider_table),hashText(input["transport129.corrected.json"])));
  add("exactly-two-path-repairs",R.changes.length===2 &&
    R.changes.every(c=>c.field.endsWith("/source_transport/path")));
  let inverse=input["transport129.corrected.json"];
  for(const c of R.changes) {
    add("repair-selected-once:"+c.module,inverse.split(JSON.stringify(c.selected)).length===2);
    inverse=inverse.replace(JSON.stringify(c.selected),JSON.stringify(c.original));
  }
  add("complete-byte-inverse",inverse===input["reference/original_transport.json"]);
  add("original-transport-pin",eq(R.original_transport,hashText(inverse)));
  add("corrected-transport-pin",eq(R.corrected_transport,hashText(input["transport129.corrected.json"])));
  add("codec-contracts-literal",eq(M.codec_contracts,note.codec_contracts));
  add("archive-records-literal",eq(M.archives,T.archives) && eq(T.archives,O.archives));
  add("authority-policy-literal",eq(M.original_qualification_policy,O.authority_policy) &&
    eq(T.authority_policy,O.authority_policy));
  const physical=new Map(T.physical_git_inputs.map(x=>[x.pin.git_blob,x]));
  add("unique-physical-text90",physical.size===90 && T.physical_git_inputs.length===90);
  for(const x of T.physical_git_inputs)
    add("physical-pin:"+x.pin.git_blob,valid(x.pin) &&
      x.url==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+x.pin.git_blob);
  const observedArtifact=V.artifact_tool_response?.structuredContent?.artifacts;
  const artifact=observedArtifact?.find(x=>x.id===17973092001);
  const a=T.archives.original334_actions;
  add("fresh-artifact-metadata-present",Array.isArray(observedArtifact) && observedArtifact.length===1 && artifact?.expired===false);
  add("fresh-artifact-exact-identity",artifact?.workflow_run?.id===a.run_id &&
    artifact?.workflow_run?.head_sha===a.source_commit && artifact?.name===a.name &&
    artifact?.size_in_bytes===a.bytes && artifact?.digest==="sha256:"+a.sha256 &&
    artifact?.archive_download_url===a.archive_get_url);
  add("fresh-artifact-expiry-preserved",artifact?.expires_at===a.expires_at &&
    M.current_artifact_metadata.expires_at===a.expires_at);
  add("artifact-no-invented-git-or-download",M.current_artifact_metadata.archive_git_blob===null &&
    M.current_artifact_metadata.archive_download_tested===false);
  const tree=V.m203_complete_subtree;
  add("m203-complete-immutable-tree",tree.sha===M.ordinary_m203_routes.tree &&
    tree.truncated===false && V.m203_commit===M.ordinary_m203_routes.commit);
  const entries=new Map(tree.tree.map(e=>[e.path,e]));
  const counts={},required=[],encodedCarriers=[];
  let srcBytes=0,objBytes=0;
  for(const r of T.rows) {
    const old=O.rows.find(x=>x.module===r.module), p=P.providers[r.module];
    add("literal-accepted-row:"+r.module,eq(r.selected_record,p) && eq(r.selected_record,old?.selected_record) &&
      eq(r.imports,p?.imports) && eq(r.original_authority,old?.original_authority));
    add("complete-raw-pair:"+r.module,valid(r.raw_source)&&valid(r.raw_object)&&
      eq(r.raw_source,triple(p?.source))&&eq(r.raw_object,triple(p?.object)));
    add("no-current-byte-claim:"+r.module,r.current_receiver_bytes_verified===false);
    srcBytes+=r.raw_source.bytes; objBytes+=r.raw_object.bytes;
    const s=r.source_transport,o=r.object_transport;
    counts[o.kind]=(counts[o.kind]||0)+1;
    if(s.kind==="git_utf8_blob") {
      const v=physical.get(s.physical.git_blob);
      add("source-blob-route:"+r.module,eq(s.physical,r.raw_source)&&eq(v?.pin,s.physical));
      required.push(s.physical.git_blob);
    } else if(s.kind==="actions_artifact_member") {
      add("source-artifact-route:"+r.module,s.archive==="original334_actions" &&
        eq(s.raw_pin,r.raw_source) && s.member===a.payload_prefix+"sources/"+r.module.replaceAll(".","/")+".lean" &&
        r.observed_member_receipt?.source?.observed_member===s.member &&
        Number.isSafeInteger(r.observed_member_receipt?.source?.zip_crc));
    } else if(s.kind==="ordinary_git_file") {
      const entry=entries.get(s.path.slice(V.m203_prefix.length+1));
      add("source-ordinary-route:"+r.module,s.ref===V.m203_commit && s.path.startsWith(V.m203_prefix+"/") &&
        eq(s.raw_pin,r.raw_source) && entry?.type==="blob" &&
        entry?.sha===r.raw_source.git_blob && entry?.size===r.raw_source.bytes);
    } else add("source-kind:"+r.module,false,s.kind);
    if(o.kind==="actions_artifact_member") {
      add("object-artifact-route:"+r.module,o.archive==="original334_actions" &&
        eq(o.raw_pin,r.raw_object) && o.member===a.payload_prefix+"lib/"+r.module.replaceAll(".","/")+".olean" &&
        r.observed_member_receipt?.object?.observed_member===o.member &&
        Number.isSafeInteger(r.observed_member_receipt?.object?.zip_crc));
      add("artifact-alternate-pair:"+r.module,s.alternate_member===s.member.replace(a.payload_prefix,a.alternate_literal_copy_prefix) &&
        o.alternate_member===o.member.replace(a.payload_prefix,a.alternate_literal_copy_prefix));
    } else if(o.kind==="historical_encoded_object") {
      add("encoded-route:"+r.module,eq(o.raw_pin,r.raw_object)&&o.physical.length>0&&
        Object.hasOwn(note.codec_contracts,o.codec)&&o.fresh_decode===false);
      for(const p of o.physical) {
        add("encoded-physical:"+r.module+":"+p.git_blob,valid(p)&&eq(physical.get(p.git_blob)?.pin,triple(p)));
        required.push(p.git_blob); encodedCarriers.push(p.git_blob);
      }
      if(o.codec==="json-zlib-base64-file")
        add("exact-json-member:"+r.module,typeof o.member==="string" && o.member.endsWith(r.module.replaceAll(".","/")+".olean"));
      add("encoded-prior-observation:"+r.module,valid(r.observed_member_receipt?.object?.observed_encoded) &&
        valid(r.observed_member_receipt?.object?.observed_compressed) &&
        valid(o.prior_successful_restore?.pin));
    } else if(o.kind==="accepted_zip_member") {
      const ar=T.archives[o.archive];
      add("accepted-zip-member:"+r.module,ar?.selected_module===r.module && ar?.object_member?.path===o.member &&
        eq(o.raw_pin,r.raw_object)&&eq(triple(ar?.object_member),r.raw_object)&&o.fresh_decode===false);
    } else if(o.kind==="ordinary_git_file") {
      const entry=entries.get(o.path.slice(V.m203_prefix.length+1));
      add("object-ordinary-route:"+r.module,o.ref===V.m203_commit && o.path.startsWith(V.m203_prefix+"/") &&
        eq(o.raw_pin,r.raw_object) && entry?.type==="blob" &&
        entry?.sha===r.raw_object.git_blob && entry?.size===r.raw_object.bytes);
    } else add("object-kind:"+r.module,false,o.kind);
  }
  for(const name of ["349","1018"]) {
    const ar=T.archives[name];
    add("archive-logical-pin:"+name,valid(ar.archive)&&ar.archive_identity_is_logical_not_a_download_url===true);
    add("archive-part-count:"+name,ar.parts.length===(name==="349"?5:10));
    ar.parts.forEach((p,i)=>{
      add("archive-part:"+name+":"+i,valid(p.pin)&&eq(physical.get(p.pin.git_blob)?.pin,p.pin)&&
        p.path==="archive.part"+String(i).padStart(3,"0")+".b64");
      required.push(p.pin.git_blob);
    });
  }
  add("exact-category-counts",eq(counts,{historical_encoded_object:38,ordinary_git_file:5,actions_artifact_member:84,accepted_zip_member:2}));
  add("ninety-text-inputs-complete",required.length===93 && new Set(required).size===90 &&
    [...physical.keys()].every(k=>required.includes(k)));
  add("thirtyfive-unique-historical-carriers",encodedCarriers.length===38&&new Set(encodedCarriers).size===35);
  add("exact-expected-raw-totals",srcBytes===1546751&&objBytes===102177776&&
    srcBytes+objBytes+M.target.source.bytes+M.target.audit.bytes===103744751);
  add("receiver-observations-all-null",Object.values(M.receiver_observations).every(x=>x===null));
  add("no-missing-locator",Array.isArray(M.missing_carrier_identifiers)&&M.missing_carrier_identifiers.length===0);
  add("fresh-policy-separate",M.policy_separation.historical_entrypoint_stage_seconds===1200&&
    M.policy_separation.fresh_requested_stage_seconds===600&&M.policy_separation.fresh_requested_memory_bytes===8589934592&&
    M.policy_separation.fresh_requested_cpu_count===1&&M.policy_separation.accepted_provider_execution_count===0&&
    M.policy_separation.first_main_push_only===true&&M.policy_separation.workflow_activation===false);
  add("no-prohibited-fresh-activity",Object.values(M.fresh_activity).every(n=>n===0));
  const failed=checks.filter(c=>!c.pass);
  return {schema:"p196.b3410.transport-closure-checks.v1",
    status:failed.length?"FAILED_METADATA_CHECKS":"PASS_METADATA_ONLY_RECEIVER_VERIFICATION_PENDING",
    scope:"Bounded route closure, exact metadata joins and two path repairs. The inherited 3325 checks and accepted proofs were not rerun.",
    passed:checks.length-failed.length,failed:failed.length,checks,
    counts:{providers:129,actions_pairs:84,historical_objects:38,accepted_zip_members:2,m203_pairs:5,unique_text_inputs:90},
    execution:{engine:"JavaScript metadata verifier",host:false,native:0,raw_object_reads:0,encoded_carrier_reads:0,archive_downloads:0}};
}
if(typeof process!=="undefined" && process.argv?.[1] &&
   import.meta.url.endsWith(process.argv[1].replaceAll("\\","/"))) {
  const fs=await import("node:fs"), path=await import("node:path"), crypto=await import("node:crypto");
  const root=process.argv[2]||".";
  const refs=JSON.parse(fs.readFileSync(path.join(root,"CHECK_INPUTS.json"),"utf8"));
  const input={"CHECK_INPUTS.json":JSON.stringify(refs)};
  for(const name of Object.keys(refs.files)) input[name]=fs.readFileSync(path.join(root,name),"utf8");
  const hashText=s=>{
    const b=Buffer.from(s,"utf8");
    return {bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),
      git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};
  };
  const report=checkTransport(input,hashText);
  process.stdout.write(JSON.stringify(report,null,2)+"\n");
  if(report.failed)process.exitCode=1;
}
