/* DATA-only transformation of an already authenticated complete binding.
 * No file/network/source execution or authority issuance occurs here.
 * identityUTF8 is Root's retained streaming UTF-8 {bytes,sha256,git_blob} helper.
 */
return async function materializeContinuation({completeDonorRaw, manifestRaw, identityUTF8}) {
  const expectedDonor = {"bytes":10619393,"sha256":"c1b758a6d9df3b53fe53eaec2ee690dc73957985d22c0deaeacb754fdf73825a","git_blob":"bfa13aad95252f4cbc71878cddfc8a2ba759bcf4"};
  const expectedManifest = {"bytes":18311,"sha256":"a05be0fd1b320509e750581a40c8f7348ec5485f06e1dedcb3f6f7833d63b1d7","git_blob":"b98d794705875f041a40349e10aed12fd362dc01"};
  const need = (ok, text) => { if (!ok) throw Error(text); };
  const samePin = (a,b) => a && a.bytes===b.bytes && a.sha256===b.sha256 && a.git_blob===b.git_blob;
  const sorted = value => Array.isArray(value) ? value.map(sorted) : value && typeof value==="object" ?
    Object.fromEntries(Object.keys(value).sort().map(key=>[key,sorted(value[key])])) : value;
  const equal = (a,b) => JSON.stringify(sorted(a))===JSON.stringify(sorted(b));
  need(typeof completeDonorRaw==="string" && typeof manifestRaw==="string" && typeof identityUTF8==="function","Complete held strings and a streaming identity helper are required");
  need(samePin(await identityUTF8(completeDonorRaw), expectedDonor),"Whole original binding differs");
  need(samePin(await identityUTF8(manifestRaw), expectedManifest),"Active source manifest differs");
  for (let i=0;i<completeDonorRaw.length;i++) need(completeDonorRaw.charCodeAt(i)<128,"Original Python-compatible ASCII serialization changed");
  const fields=topFields(completeDonorRaw), manifest=JSON.parse(manifestRaw);
  const readTop=key=>{need(fields[key],"Missing original field "+key);return JSON.parse(completeDonorRaw.slice(fields[key].start,fields[key].end));};
  const old=Object.fromEntries(["schema_version","candidate_commit","candidate_tree","main_updated","compiler_policy_execution","runtime_contract","control_files","native_command","cache_epoch"].map(key=>[key,readTop(key)]));
  need(old.schema_version===1 && old.candidate_commit===manifest.actual_candidate.commit &&
       old.candidate_tree===manifest.actual_candidate.tree && old.main_updated===false,"Original candidate schema differs");
  need(old.compiler_policy_execution.mode==="same-policy-build-progress" &&
       old.compiler_policy_execution.cache_restore_allowed===true &&
       old.compiler_policy_execution.cache_fallback_allowed===false &&
       old.compiler_policy_execution.compilation_progress_only===true &&
       old.compiler_policy_execution.inherited_replay_acceptance===false &&
       old.compiler_policy_execution.fresh_official_replays_required===manifest.donor.source_counts.active_modules &&
       old.compiler_policy_execution.accepted_unchanged_count_required===0 &&
       /^[0-9a-f]{64}$/.test(old.compiler_policy_execution.source_state_sha256),
       "Original complete source/same-policy progress execution contract differs");
  need(equal(old.runtime_contract.compiler_policy,manifest.compiler_policy),"Compiler-only policy changed");
  const controls=Object.fromEntries(manifest.files.map(x=>[x.path,{bytes:x.bytes,sha256:x.sha256}]));
  const changed=new Set(["compilation_progress.py","cache_metadata_preflight.py","test_compiler_policy_transition.py","workflow.yml.in"]);
  need(Object.keys(old.control_files).length===12 && Object.keys(controls).length===12 &&
       equal(Object.keys(controls).sort(),Object.keys(old.control_files).sort()),
       "Exact control-file domain differs");
  const policyName="compiler_policy_transition.py";
  const policyFenceTransition={"before":{"bytes":22212,"sha256":"736c2e7131cf40fcdf4f95cf8061e416b93f9eff8438dc925767c4ba0e5a77ee"},"after":{"bytes":22212,"sha256":"dc03b161aa0f31c4b628c4c77487cba457e4fcc4e73e9b725b553e45f22a2aa0"}};
  need(equal(old.control_files[policyName],policyFenceTransition.before) &&
       equal(controls[policyName],policyFenceTransition.after),
       "Only the exact reviewed assembly-fence16-to17 policy transition is admitted");
  for (const [name,pin] of Object.entries(old.control_files))
    if (!changed.has(name) && name!==policyName) need(equal(pin,controls[name]),"Unchanged control differs: "+name);
  const execution={
    schema:"p196.compiler-policy.same-policy-full-continuation.v1",mode:"same-policy-build-progress",
    source_state_sha256:old.compiler_policy_execution.source_state_sha256,
    donor:manifest.donor,cache_restore_allowed:true,cache_fallback_allowed:false,
    compilation_progress_only:true,inherited_replay_acceptance:false,
    fresh_official_replays_required:manifest.donor.source_counts.active_modules,
    accepted_unchanged_count_required:0,prior_probe_success_required:false,native_acceptance:false
  };
  function stringEnd(text,start) {
    need(text[start]==='"',"JSON key/string expected");
    for(let i=start+1;i<text.length;i++){
      if(text[i]==="\\"){i++;continue;}
      if(text[i]==='"')return i+1;
    }
    throw Error("Unterminated JSON string");
  }
  function skip(text,i){while(i<text.length&&/\s/.test(text[i]))i++;return i;}
  function valueEnd(text,start){
    if(text[start]==='"')return stringEnd(text,start);
    if(text[start]!=="{"&&text[start]!=="["){
      let i=start;while(i<text.length&&text[i]!==","&&text[i]!=="}"&&!/\s/.test(text[i]))i++;
      need(i>start,"Missing JSON value");return i;
    }
    let depth=0;
    for(let i=start;i<text.length;i++){
      if(text[i]==='"'){i=stringEnd(text,i)-1;continue;}
      if(text[i]==="{"||text[i]==="[")depth++;
      else if(text[i]==="}"||text[i]==="]"){depth--;if(depth===0)return i+1;}
    }
    throw Error("Unterminated JSON object");
  }
  function topFields(text){
    let i=skip(text,0);need(text[i++]==="{","Top-level object required");
    const result={};
    while(true){
      i=skip(text,i);if(text[i]==="}")break;
      const end=stringEnd(text,i),key=JSON.parse(text.slice(i,end));
      need(!Object.prototype.hasOwnProperty.call(result,key),"Duplicate top-level field");
      i=skip(text,end);need(text[i++]===":","JSON colon required");i=skip(text,i);
      const stop=valueEnd(text,i);result[key]={start:i,end:stop};i=skip(text,stop);
      if(text[i]==="}")break;
      need(text[i++]===",","JSON comma required");
    }
    need(skip(text,i+1)===text.length,"Trailing non-JSON content");return result;
  }
  const replacement={control_files:controls,compiler_policy_execution:execution};
  const spans=Object.entries(replacement).map(([field,value])=>{
    need(fields[field],"Missing original field "+field);
    const range=fields[field];
    const fresh=JSON.stringify(sorted(value),null,2).replace(/\n/g,"\n  ");
    for(let i=0;i<fresh.length;i++)need(fresh.charCodeAt(i)<128,"Replacement is not exact ASCII JSON");
    return {field,offset:range.start,old:completeDonorRaw.slice(range.start,range.end),new:fresh};
  }).sort((a,b)=>a.offset-b.offset);
  let cursor=0;const chunks=[];
  for(const span of spans){need(span.offset>=cursor,"Overlapping binding fields");chunks.push(completeDonorRaw.slice(cursor,span.offset),span.new);cursor=span.offset+span.old.length;}
  chunks.push(completeDonorRaw.slice(cursor));
  const completeAfterRaw=chunks.join("");
  // Only two complete JSON values changed. Every other original byte is copied;
  // the large source object is neither reparsed nor reserialized.
  let shift=0;const inverse=spans.map(span=>{const v={field:span.field,offset:span.offset+shift,old:span.new,new:span.old};shift+=span.new.length-span.old.length;return v;});
  cursor=0;const restore=[];
  for(const span of inverse){need(completeAfterRaw.slice(span.offset,span.offset+span.old.length)===span.old,"Inverse preimage differs");restore.push(completeAfterRaw.slice(cursor,span.offset),span.new);cursor=span.offset+span.old.length;}
  restore.push(completeAfterRaw.slice(cursor));need(restore.join("")===completeDonorRaw,"Whole inverse differs");
  const afterIdentity=await identityUTF8(completeAfterRaw);
  need(afterIdentity.bytes===completeAfterRaw.length && afterIdentity.bytes<=16*1024*1024 &&
       afterIdentity.git_blob!==expectedDonor.git_blob,"New complete binding is invalid or over bound");
  return {schema:"p196.same-policy-full-progress.binding-materialization.v1",
    status:"DATA_ONLY_NOT_RUNTIME_ACCEPTANCE",before:expectedDonor,source_manifest:expectedManifest,
    after:afterIdentity,complete_after_utf8:completeAfterRaw,spans,inverse,
    preserved_top_level_fields:Object.keys(fields).filter(key=>!(key in replacement)).sort(),
    unchanged_complete_source:true,unchanged_runtime_contract:true,unchanged_native_command:true,
    unchanged_candidate:true,unchanged_cache_epoch:true,
    source_approval:null,input_approval:null,authority:null,controller:null,activation:null,native_result:null};
};
