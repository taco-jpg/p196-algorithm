function validateCheckedCharacterizationDecoder(raws,H) {
 let checks=0;const need=(v,m)=>{checks++;if(!v)throw Error(m);};
 const equal=(a,b,m)=>need(JSON.stringify(a)===JSON.stringify(b),m);
 const parent=raws["reference/parent_decoder.js"],child=raws["decode_owned_diagnostics.js"];
 const d=JSON.parse(raws["source_derivation.json"]),c=JSON.parse(raws["binding_contract.json"]);
 const peer=JSON.parse(raws["reference/parent_source_review.json"]),producer=raws["reference/current_producer.py"];
 const pending=JSON.parse(raws["reference/current_pending_operations.json"]),ex=JSON.parse(raws["reference/current_stdout_export_contract.json"]);
 need(H(parent).sha256==="d3c9e4eeea0d94b534811e711a990da90c8a089dfc4da518ab880b3d98fff90a","Exact reviewed decoder parent");
 need(peer.status==="PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_RESOURCE_REPAIR2_OWNED_COMPILE_STDOUT_DECODER_SOURCE" &&
      peer.decoder_sha256===H(parent).sha256&&peer.decoder_bytes===H(parent).bytes,"Exact independent parent review");
 let text=parent,n=0;
 for(const op of d.operations){
  need(op.from.length>0&&op.count>0&&op.count<=4,"Bounded literal operation");
  need(H(text).sha256===op.input_sha256&&text.split(op.from).length-1===op.count,"Exact forward predecessor and count");
  text=text.split(op.from).join(op.to);need(H(text).sha256===op.output_sha256,"Exact forward successor");n+=op.count;
 }
 equal(text,child,"Complete forward identity");
 for(const op of [...d.operations].reverse())for(const at of [...op.positions_in_output].reverse()){
  need(text.slice(at,at+op.to.length)===op.to,"Exact inverse anchor");text=text.slice(0,at)+op.from+text.slice(at+op.to.length);
 }
 equal(text,parent,"Complete inverse identity");equal([d.operation_count,d.replacement_count,n],[8,12,12],"Eight operations twelve substitutions");
 const helpers=[];
 for(const [name,start,end]of[["sha256Bytes","function sha256Bytes(","\nfunction decode"],["encode","  function encode(","\n  function decode("],["decode","  function decode(","\n  const ROOT="],["sameObject","  function sameObject(","\n  function header("],["header","  function header(","\n  const files="]]){
  const a=parent.indexOf(start),b=child.indexOf(start),ae=parent.indexOf(end,a+1),be=child.indexOf(end,b+1);
  need(a>=0&&b>=0&&ae>a&&be>b,"Exact helper boundaries");equal(parent.slice(a,ae),child.slice(b,be),"Unchanged helper "+name);helpers.push({name,...H(child.slice(b,be))});
 }
 need(c.decoder_function==="decodeCheckedNumericCharacterizationFirstCompileOwnedDiagnostics"&&child.includes("function "+c.decoder_function+"(log)"),"Exact new callable");
 need(c.decoder_sha256===H(child).sha256&&c.decoder_bytes===H(child).bytes,"Exact new decoder source");
 need(c.producer_sha256===H(producer).sha256&&c.producer_bytes===H(producer).bytes&&c.producer_sha256===ex.producer_sha256,"Exact frozen producer source");
 need(c.producer_protocol===ex.protocol_schema&&child.includes(c.producer_protocol)&&producer.includes(c.producer_protocol),"Matching framed protocol");
 need(pending.source_sha256==="d14839a1c529d46013be4b88906168817ccdeca73291a308c0f990feab91ced2"&&pending.source_bytes===3644&&
      pending.accepted_dependencies===87&&pending.target_closure===88&&pending.execution_authorized===false,"Actual accepted parent data scope, unexecuted target");
 for(const key of ["hosted_source_commit","plan_git_blob","plan_sha256","source_manifest_git_blob","source_manifest_sha256",
   "expected_activation_source_commit","expected_activation_tree","actual_artifact_bytes","actual_artifact_id","actual_artifact_sha256",
   "actual_execution_status","actual_job_id","actual_original_log_bytes","actual_original_log_sha256","actual_original_outcome",
   "actual_root_decoder_review_sha256","actual_run_attempt","actual_run_id","actual_source_commit","current_decoder_source_review_sha256"])
   need(c[key]===null,"Future operations or original field remains null "+key);
 const ROOT="/workspace/scratch/41adaf5a294f",D=ROOT+"/profile_checked_numeric_characterization/first_compile";
 const bases={ROOT,D,STATE:D+"/hosted_first_compile",STAGING:"/tmp/p196_profile_checked_numeric_characterization_first_compile_staging/ProfileCheckedNumericCharacterization/attempt_0001",
  ATTEMPT:D+"/compile_history/ProfileCheckedNumericCharacterization/attempt_0001",PACKAGE:"/home/runner/work/p196-algorithm/p196-algorithm/"+c.hosted_prefix};
 const decoderRoles=[...child.matchAll(/\['([^']+)',(PACKAGE|STATE|D|STAGING|ATTEMPT)\+'([^']+)'\]/g)].map(x=>({role:x[1],path:bases[x[2]]+x[3]}));
 const producerRoles=[...producer.matchAll(/\('([^']+)', (package|STATE|D|STAGING|ATTEMPT) \/ '([^']+)', (workspace|ROOT|STAGING)\)/g)].map(x=>({role:x[1],path:bases[x[2]==="package"?"PACKAGE":x[2]]+"/"+x[3]}));
 need(decoderRoles.length===23&&producerRoles.length===23&&c.fixed_roles.length===23,"Exactly twenty-three fixed roles");
 equal(decoderRoles,c.fixed_roles,"Decoder path and role equality");equal(producerRoles,c.fixed_roles,"Producer path and role equality");
 equal(ex.fixed_roles.map(x=>({role:x.role,path:x.path.replace("{GITHUB_WORKSPACE}","/home/runner/work/p196-algorithm/p196-algorithm")})),c.fixed_roles,"Published export contract equality");
 for(let i=0;i<23;i++){need(c.fixed_roles[i].path===decoderRoles[i].path&&c.fixed_roles[i].role===decoderRoles[i].role,"Ordered fixed role "+i);}
 equal([c.maximum_file_bytes,c.maximum_total_bytes,c.chunk_bytes],[4194304,16777216,3072],"Reviewed bounded output capacity");
 need(child.includes("v.maximum_file_bytes===4194304&&v.maximum_total_bytes===16777216&&v.chunk_bytes===3072")&&
      child.includes("v.bytes<=4194304&&total+v.bytes<=16777216")&&
      producer.includes("MAX_FILE_BYTES = 4 * 1024 * 1024")&&producer.includes("MAX_TOTAL_BYTES = 16 * 1024 * 1024"),"Exact consumer and producer bounds");
 need(child.includes(c.decoded_result_schema)&&c.original_intake_owner==="Root"&&c.actual_binding_and_independent_review_required_before_decode===true,"Separate future original intake gate");
 for(const key of ["decoder_invocations","original_log_reads","artifact_downloads","archive_scans","proof_calls"])need(c[key]===0,"No execution "+key);
 return{schema:"p196-checked-characterization-decoder-source-metadata-check-v1",status:"PASS_SOURCE_TEXT_METADATA_ONLY",checks,
  exact_operations:8,exact_substitutions:12,unchanged_helpers:helpers,fixed_roles:23,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,
  decoder_sha256:H(child).sha256,producer_sha256:H(producer).sha256,subject_source_evaluations:0,decoder_invocations:0,fixture_calls:0,
  original_log_reads:0,artifact_downloads:0,archive_scans:0,proof_calls:0};
}