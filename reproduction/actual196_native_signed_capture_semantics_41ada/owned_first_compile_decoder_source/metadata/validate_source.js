function validateSignedCaptureDecoderSource(input, H) {
  const records=[];
  const stable=x=>JSON.stringify(H.canonical(x));
  function check(name,ok,detail) {
    records.push({name,pass:ok===true,...(detail===undefined?{}:{detail})});
    if(ok!==true)throw Error("SOURCE_METADATA_CHECK_FAILED: "+name);
  }
  function equal(name,a,b) { check(name,stable(a)===stable(b)); }
  function one(raw,re,name) {
    const matches=[...raw.matchAll(re)];
    check(name+" occurrence",matches.length===1);
    return matches[0];
  }
  const F=input.raw;
  for(const [key,pin] of Object.entries(input.pins)) {
    check("raw input exists "+key,typeof F[key]==="string");
    equal("raw identity "+key,H.identity(F[key]),pin);
  }
  const parent=F.parent_decoder,current=F.decoder,oldProducer=F.parent_producer,producer=F.producer;
  const contract=JSON.parse(F.contract),parentContract=JSON.parse(F.parent_contract);
  const parentReview=JSON.parse(F.parent_review),parentRequest=JSON.parse(F.parent_request);
  const parentManifest=JSON.parse(F.parent_manifest),producerContract=JSON.parse(F.producer_contract);
  const prep=JSON.parse(F.preparation_manifest),api=JSON.parse(F.signed_source_api);
  const derivation=JSON.parse(F.derivation),helperRecord=JSON.parse(F.unchanged_helpers);
  const dataDerivation=JSON.parse(F.contract_derivation);
  equal("accepted parent source",parentReview.reviewed_commit,input.parent_source_commit);
  equal("accepted parent status",parentReview.status,"PASS_NATIVE_LOOKUP_CLAUSE_CAPTURE_OWNED_FIRST_COMPILE_STDOUT_DECODER_SOURCE");
  check("accepted parent source only",parentReview.source_only===true&&parentReview.execution_authorized===false);
  equal("accepted parent decoder SHA",parentReview.decoder_sha256,input.pins.parent_decoder.sha256);
  equal("accepted parent decoder Git",parentReview.decoder_git_blob,input.pins.parent_decoder.git_blob);
  equal("accepted parent decoder bytes",parentReview.decoder_bytes,input.pins.parent_decoder.bytes);
  equal("accepted parent contract SHA",parentReview.contract_sha256,input.pins.parent_contract.sha256);
  equal("accepted parent producer SHA",parentReview.producer_sha256,input.pins.parent_producer.sha256);
  equal("accepted parent request decoder SHA",parentRequest.decoder.sha256,input.pins.parent_decoder.sha256);
  equal("accepted parent manifest decoder SHA",parentManifest.decoder.sha256,input.pins.parent_decoder.sha256);
  equal("exact decoder operation count",derivation.operations.length,3);
  equal("exact decoder substitution count",derivation.substitution_count,8);
  let forward=parent;
  for(const [i,op] of derivation.operations.entries()) {
    check("nonempty distinct derivative "+i,typeof op.old==="string"&&op.old.length>0&&typeof op.new==="string"&&op.new.length>0&&op.old!==op.new);
    equal("decoder before pin "+i,H.identity(forward),op.before);
    equal("decoder literal occurrence count "+i,forward.split(op.old).length-1,op.substitutions);
    check("new target literal absent before "+i,!forward.includes(op.new));
    forward=forward.split(op.old).join(op.new);
    equal("decoder after pin "+i,H.identity(forward),op.after);
  }
  equal("decoder exact forward",forward,current);
  for(const op of [...derivation.operations].reverse())forward=forward.split(op.new).join(op.old);
  equal("decoder exact inverse",forward,parent);
  let fp=oldProducer;
  for(const [i,op] of derivation.producer.operations.entries()) {
    equal("producer literal count "+i,fp.split(op.old).length-1,op.substitutions);
    fp=fp.split(op.old).join(op.new);
  }
  equal("producer exact forward",fp,producer);
  for(const op of [...derivation.producer.operations].reverse())fp=fp.split(op.new).join(op.old);
  equal("producer exact inverse",fp,oldProducer);
  equal("producer operation count",derivation.producer.operation_count,3);
  equal("producer substitution count",derivation.producer.substitution_count,6);
  equal("new function name",one(current,/^function (decodeNativeSignedCaptureSemanticsOwnedCompileDiagnostics)\(log\) \{$/gm,"new entry point")[1],contract.decoder_function);
  for(const op of derivation.operations)check("old target literal excluded "+op.old,!current.includes(op.old));
  equal("five unchanged helpers",helperRecord.helpers.length,5);
  equal("helper names",helperRecord.helpers.map(x=>x.name),["sha256Bytes","encode","decode","sameObject","header"]);
  for(const h of helperRecord.helpers) {
    const a=parent.slice(h.parent_character_offset,h.parent_character_offset+h.bytes);
    const b=current.slice(h.current_character_offset,h.current_character_offset+h.bytes);
    equal("unchanged helper bytes "+h.name,a,b);
    equal("unchanged helper identity "+h.name,H.identity(a),{bytes:h.bytes,sha256:h.sha256,git_blob:h.git_blob});
    check("helper named function "+h.name,a.includes("function "+h.name+"("));
  }
  const gateStart=current.indexOf("  const MAX_ORIGINAL_LOG_UTF8_BYTES=");
  const gateEnd=current.indexOf("  const alphabet=",gateStart);
  const oldGateStart=parent.indexOf("  const MAX_ORIGINAL_LOG_UTF8_BYTES=");
  const oldGateEnd=parent.indexOf("  const alphabet=",oldGateStart);
  check("UTF8 gate occurs",gateStart>=0&&gateEnd>gateStart);
  equal("UTF8 gate unchanged",current.slice(gateStart,gateEnd),parent.slice(oldGateStart,oldGateEnd));
  equal("UTF8 gate exact identity",H.identity(current.slice(gateStart,gateEnd)),{sha256:helperRecord.whole_input_UTF8_gate.sha256,git_blob:helperRecord.whole_input_UTF8_gate.git_blob,bytes:helperRecord.whole_input_UTF8_gate.bytes});
  check("UTF8 gate before splitting",gateEnd<current.indexOf("log.split("));
  check("UTF8 gate before JSON",gateEnd<current.indexOf("JSON.parse("));
  check("whole input code point accounting retained",current.includes("for(const point of log)")&&current.includes("originalLogUtf8Bytes+=code<=0x7F?1:code<=0x7FF?2:code<=0xFFFF?3:4;"));
  check("unpaired surrogate refusal retained",current.includes("if(code>=0xD800&&code<=0xDFFF)throw Error('Original log has an unpaired surrogate');"));
  check("full nonprotocol input included",gateEnd<current.indexOf('if(!line.includes'));
  check("original input string/code-unit cap",current.includes("typeof log!=='string'||log.length>MAX_ORIGINAL_LOG_UTF8_BYTES"));
  const workspace="/home/runner/work/p196-algorithm/p196-algorithm";
  const b={workspace,ROOT:one(producer,/^ROOT = Path\('([^']+)'\)$/gm,"producer ROOT")[1]};
  const packageRelative=one(producer,/^PACKAGE = '([^']+)'$/gm,"producer package")[1];
  b.package=workspace+"/"+packageRelative;
  b.D=b.ROOT+"/"+one(producer,/^D = ROOT \/ '([^']+)'$/gm,"producer D")[1];
  b.STATE=b.D+"/"+one(producer,/^STATE = D \/ '([^']+)'$/gm,"producer STATE")[1];
  b.STAGING=one(producer,/^STAGING = Path\('([^']+)'\)$/gm,"producer STAGING")[1];
  b.ATTEMPT=b.D+"/"+one(producer,/^ATTEMPT = D \/ '([^']+)'$/gm,"producer ATTEMPT")[1];
  const d={ROOT:one(current,/^  const ROOT='([^']+)';$/gm,"decoder ROOT")[1]};
  d.D=d.ROOT+one(current,/^  const D=ROOT\+'([^']+)';$/gm,"decoder D")[1];
  d.STATE=d.D+one(current,/^  const STATE=D\+'([^']+)';$/gm,"decoder STATE")[1];
  d.STAGING=one(current,/^  const STAGING='([^']+)';$/gm,"decoder STAGING")[1];
  d.ATTEMPT=d.D+one(current,/^  const ATTEMPT=D\+'([^']+)';$/gm,"decoder ATTEMPT")[1];
  d.PACKAGE=one(current,/^  const PACKAGE='([^']+)';$/gm,"decoder PACKAGE")[1];
  for(const key of ["ROOT","D","STATE","STAGING","ATTEMPT"])equal("source origin "+key,d[key],b[key]);
  equal("source package origin",d.PACKAGE,b.package);
  equal("contract package origin",contract.origins.PACKAGE,d.PACKAGE);
  const ps=[...producer.matchAll(/^\s+\('([^']+)', ([A-Z]+|package) \/ '([^']+)', ([A-Z]+|workspace)\),$/gm)].map(m=>({role:m[1],base:m[2],tail:m[3],root:m[4],path:b[m[2]]+"/"+m[3],owned_root:b[m[4]],expression:m[2]+" / '"+m[3]+"'"}));
  const ds=[...current.matchAll(/^\s+\['([^']+)',([A-Z]+)\+'([^']+)'\],?$/gm)].map(m=>({role:m[1],path:d[m[2]]+m[3]}));
  equal("producer roles count",ps.length,23);
  equal("decoder roles count",ds.length,23);
  equal("contract roles count",contract.fixed_roles.length,23);
  equal("producer contract roles count",producerContract.ordered_roles.length,23);
  equal("ordered roles preserved",contract.fixed_roles.map(x=>x.role),parentContract.fixed_roles.map(x=>x.role));
  for(let i=0;i<23;i++) {
    const a=ps[i],z=ds[i],c=contract.fixed_roles[i],s=producerContract.ordered_roles[i];
    equal("role order "+i,[a.role,z.role,c.role,s.role],[a.role,a.role,a.role,a.role]);
    equal("producer/decoder path "+i,a.path,z.path);
    equal("contract path "+i,c.path,a.path);
    equal("owned root "+i,c.owned_root,a.owned_root);
    equal("producer expression "+i,c.producer_expression,a.expression);
    equal("prepared expression "+i,s.path_expression,a.expression);
    equal("prepared owned root expression "+i,s.owned_root_expression,a.root);
    equal("role file cap "+i,c.maximum_bytes,4194304);
  }
  equal("contract protocol",contract.protocol,"p196-native-signed-capture-semantics-owned-original-stage-stdout-v1");
  check("decoder exact protocol",current.includes("v.schema==='"+contract.protocol+"'"));
  check("producer exact protocol",producer.includes("'schema': '"+contract.protocol+"'"));
  equal("prepared protocol",producerContract.input_schema,contract.protocol);
  equal("decoded schema",contract.decoded_schema,"p196-native-signed-capture-semantics-owned-original-stage-stdout-decoding-v1");
  check("decoder output schema",current.includes("schema:'"+contract.decoded_schema+"'"));
  equal("fixed role count",contract.fixed_role_count,23);
  equal("whole log byte bound",contract.maximum_original_log_utf8_bytes,67108864);
  equal("whole log code-unit bound",contract.maximum_original_log_utf16_code_units,67108864);
  equal("per-file bound",contract.maximum_file_bytes,4194304);
  equal("aggregate raw bound",contract.maximum_total_bytes,16777216);
  equal("chunk bound",contract.chunk_bytes,3072);
  check("producer per-file bound",producer.includes("MAX_FILE_BYTES = 4 * 1024 * 1024"));
  check("producer total bound",producer.includes("MAX_TOTAL_BYTES = 16 * 1024 * 1024"));
  check("producer chunk bound",producer.includes("CHUNK_BYTES = 3072"));
  check("decoder fixed scope bounds",current.includes("v.files_planned===23&&v.maximum_file_bytes===4194304&&v.maximum_total_bytes===16777216&&v.chunk_bytes===3072"));
  check("decoder raw file budget",current.includes("v.bytes<=4194304&&total+v.bytes<=16777216"));
  check("whole log literal",current.includes("const MAX_ORIGINAL_LOG_UTF8_BYTES=67108864;"));
  for(const field of ["full_input_byte_cap_checked_before_split_and_JSON","unpaired_utf16_surrogates_refused","input_cap_includes_non_protocol_lines","hashes_apply_to_original_raw_body_bytes","canonical_binary_base64_required","full_original_artifact_remains_authoritative","proof_status_never_inferred_from_file_presence","actual_binding_and_independent_review_required_before_decode","new_original_binding_pending","final_bound_operations_source_pending","final_operations_binding_must_preserve_producer_bytes"])check("contract policy "+field,contract[field]===true);
  for(const key of ["actual_source_commit","actual_run_id","actual_job_id","actual_run_attempt","actual_original_log_bytes","actual_original_log_sha256","actual_original_outcome","actual_artifact_id","actual_artifact_bytes","actual_artifact_sha256","actual_root_decoder_review_sha256","hosted_source_commit","plan_sha256","source_manifest_sha256"])equal("unbound field "+key,contract[key],null);
  for(const key of ["decoder_invocations","fixture_calls","original_log_reads","artifact_downloads","archive_scans","compiler_calls","proof_calls","subject_calls"])equal("zero calls "+key,contract[key],0);
  check("source-only no execution",contract.source_only===true&&contract.execution_authorized===false);
  equal("original owner",contract.original_intake_owner,"Root");
  equal("Lookup FULL pending",contract.activation_precondition.lookup_full_acceptance,null);
  equal("Lookup strict-only status",contract.activation_precondition.lookup_current_status,"ACCEPTED_STRICT_COMPILE_ONLY_OFFICIAL_PENDING");
  equal("prior accepted imports",contract.activation_precondition.accepted_imports,89);
  equal("pending dependency count",contract.activation_precondition.pending_dependencies,1);
  equal("prospective imports",contract.activation_precondition.prospective_imports,90);
  equal("prospective closure",contract.activation_precondition.prospective_complete_closure,91);
  equal("future operations review",contract.activation_precondition.actual_independent_operations_review,null);
  equal("future original binding",contract.activation_precondition.actual_original_job_binding,null);
  equal("prepared source commit",contract.preparation_source.commit,"30139f2d66a683ea2ee4f87a6c67819a3490fb9c");
  equal("prepared manifest identity",contract.preparation_source.manifest,input.pins.preparation_manifest);
  equal("prepared producer identity",prep.rows.find(x=>x.path==="templates/print_retained_diagnostics.py.in").sha256,input.pins.producer.sha256);
  equal("prepared producer contract identity",prep.rows.find(x=>x.path==="owned_stdout_contract.json").sha256,input.pins.producer_contract.sha256);
  equal("Signed source API status",api.status,"PASS_NATIVE_SIGNED_CAPTURE_SEMANTICS_SOURCE_API");
  equal("Signed source API binding",contract.activation_precondition.accepted_root_source_api_review.sha256,input.pins.signed_source_api.sha256);
  equal("Signed source unchanged byte size",api.source_bytes,13047);
  equal("Signed source unchanged hash",api.source_sha256,"a8ef2b36534cb3f9dcccf454d4a49dc51536fd586d26ef116c3ba4a11b3855f4");
  equal("new decoder identity",{sha256:contract.decoder_sha256,bytes:contract.decoder_bytes,git_blob:contract.decoder_git_blob},input.pins.decoder);
  equal("new producer identity",{sha256:contract.producer_sha256,bytes:contract.producer_bytes,git_blob:contract.producer_git_blob},input.pins.producer);
  let renamed=F.parent_contract;
  for(const op of dataDerivation.literal_name_operations)renamed=renamed.split(op.old).join(op.new);
  const updated=JSON.parse(renamed);
  for(const [i,change] of dataDerivation.metadata_changes.entries()) {
    const parts=change.path.slice(1).split("/");
    let owner=updated;
    for(const key of parts.slice(0,-1))owner=owner[key];
    const key=parts[parts.length-1],present=Object.prototype.hasOwnProperty.call(owner,key);
    equal("contract old metadata "+i,present?owner[key]:{absent:true},change.old);
    if(stable(change.new)===stable({absent:true}))delete owner[key];else owner[key]=change.new;
  }
  equal("contract exact data derivation",updated,contract);
  check("metadata-only validator",input.subject_calls===0&&input.decoder_calls===0&&input.fixture_calls===0&&input.original_calls===0);
  return {schema:"p196-native-signed-capture-semantics-decoder-source-metadata-result-v1",status:"PASS_SOURCE_METADATA_ONLY",checks:records.length,failed:0,records,decoder_evaluated:false,decoder_calls:0,fixture_calls:0,old_validator_replays:0,subject_calls:0,original_calls:0,proof_calls:0,execution_authorized:false};
}
return validateSignedCaptureDecoderSource;
