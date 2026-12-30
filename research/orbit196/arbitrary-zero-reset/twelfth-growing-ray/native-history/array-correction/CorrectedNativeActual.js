/* Source-only actual-data verifier template. No I/O, native execution, archive acquisition,
   synthetic receipts, or host-schema inference. The caller must authenticate external_expected
   from the actual future host and its original log before invoking this function. */
function verifyA0Consumer25Actual(input, U) {
  const require = (v, m) => { if (!v) throw Error(m); };
  const own = (o, k) => Object.prototype.hasOwnProperty.call(o, k);
  const obj = v => v && typeof v === "object" && !Array.isArray(v);
  const same = (a, b, m) => require(U.equalLosslessValues(a, b), m);
  const keys = (a, expected, m) => same(Object.keys(a).sort(), [...expected].sort(), m);
  const checks = [];
  const pass = name => checks.push(name);
  const hex40 = v => typeof v === "string" && /^[0-9a-f]{40}$/.test(v);
  const pin = r => {
    require(obj(r) && Number.isSafeInteger(r.bytes) && r.bytes >= 0 &&
      typeof r.sha256 === "string" && /^[0-9a-f]{64}$/.test(r.sha256), "Invalid byte record");
    const git = r.git_blob || r.computed_git_blob;
    require(hex40(git), "Byte record lacks exact Git identity");
    if (r.git_blob && r.computed_git_blob) require(r.git_blob === r.computed_git_blob, "Conflicting Git aliases");
    return {bytes:r.bytes, sha256:r.sha256, computed_git_blob:git};
  };
  const pinned = (actual, expected, label) => U.assertIdentity(pin(actual), pin(expected), label);
  const safeAbs = (p, label) => require(typeof p === "string" && p.startsWith("/") &&
    !p.endsWith("/") && !p.includes("\\") && p.split("/").slice(1).every(x => x && x !== "." && x !== ".."),
    "Unbound/unsafe absolute " + label);
  const hashText = (body, record, label) => {
    require(typeof body === "string", "Missing original text: " + label);
    U.assertIdentity(U.rawIdentity(U.utf8Encode(body, U.LIMITS.logical_record_bytes)), pin(record), label);
    return U.parseLosslessJSON(body);
  };
  const numericLexeme = x => {
    if (typeof x === "number") {
      require(Number.isSafeInteger(x) && !Object.is(x, -0), "Untagged rounded numeric value");
      return String(x);
    }
    require(obj(x) && typeof x[U.NUMBER_TAG] === "string" && typeof x.source === "string", "Missing lossless number token");
    return x.source;
  };
  const ratio = x => {
    const text = numericLexeme(x);
    require(text.length <= 128, "Timing token exceeds bounded verifier format");
    const m = /^(-?)(\d+)(?:\.(\d+))?(?:[eE]([+-]?\d+))?$/.exec(text);
    require(m, "Invalid timing token");
    const exponent = Number(m[4] || "0") - (m[3] || "").length;
    require(Number.isSafeInteger(exponent) && Math.abs(exponent) <= 128, "Timing exponent bound");
    let n = BigInt(m[2] + (m[3] || ""));
    if (m[1]) n = -n;
    return exponent >= 0 ? [n * 10n ** BigInt(exponent), 1n] : [n, 10n ** BigInt(-exponent)];
  };
  const cmp = (a, b) => { const x=ratio(a),y=ratio(b),d=x[0]*y[1]-y[0]*x[1]; return d<0n?-1:d>0n?1:0; };
  const between = (x, lo, hi, label, strictLo=false, strictHi=false) =>
    require((strictLo ? cmp(x,lo)>0 : cmp(x,lo)>=0) && (strictHi ? cmp(x,hi)<0 : cmp(x,hi)<=0),
      "Numeric bound: " + label);
  const fingerprint = (r, label, maximum=536870912) => {
    keys(r, ["bytes","sha256","git_blob","device","inode","mode","size","mtime_ns","ctime_ns","links"], label+" fingerprint fields");
    pin(r);
    require(r.bytes === r.size && r.bytes <= maximum, label+" size");
    for (const k of ["device","inode","mode","size","mtime_ns","ctime_ns","links"])
      require(/^\d+$/.test(numericLexeme(r[k])), label+" nonnegative exact "+k);
    require(Number.isSafeInteger(r.mode) && (r.mode & 0o170000) === 0o100000, label+" regular mode");
    return r;
  };

  const FIXED = {"controller":{"bytes":53247,"computed_git_blob":"b5958bebc2cab6a3dc424e3c3837adc16b37759c","sha256":"94caf6eb6c4fb1e5c30a48c52177e87f4b19a3804dad56eb667c6c1355cf2cf6"},"scope":{"bytes":94988,"computed_git_blob":"27536e0efefdad42b9f2862750c263f943280f0e","sha256":"5cb28a7f7ec9f50b01a181386633ec408cb2646a1cdb55dfdaaca95012c6e0c5"},"inactive":{"bytes":1041,"computed_git_blob":"9e3fcfa852f8d975c85fa4acca20b72f4855ca37","sha256":"78393a0bb966012ed9956690ada810b293d6de739980c907d38e32c2210d26d8"},"source":{"bytes":4326,"computed_git_blob":"83c8c006dca051780069838832fac7f66665802c","sha256":"b3e21744ab0e3b3c207e693dbe25a8c36787949923867f3a12ad713a98f18664"},"audit":{"bytes":1115,"computed_git_blob":"3ba9f2c02d782c0d1fa148f42fe5a8f139ee2896","sha256":"91119249c4c8804db6651e9cbbe25c87779fae2f9b5ca8df73fe6f0c6d77224f"}};
  const externalFields = ["host_controller_record","host_run_binding_record","original_job_log_record",
    "decoder_record","binding_decoder_record","host_source_review","host_actual_output_review",
    "source_commit","base_commit","run_id","job_id","attempt","terminal_outcome","workflow_name","job_name",
    "os_defpath","runner_temp","component_binding_original","host_input_validation_original",
    "physical_transport_expected","materialization_paths","raw_file_records"];
  const executionFields=["source_commit","base_commit","run_id","job_id","attempt"];
  const authored=(wrapper,expected,label)=>{
    require(obj(wrapper),"Missing complete fixed authored wrapper: "+label);
    pinned(wrapper.record,expected,label+" pinned record");
    require(typeof wrapper.body==="string","Missing complete authored body: "+label);
    U.assertIdentity(U.rawIdentity(U.utf8Encode(wrapper.body,U.LIMITS.logical_record_bytes)),pin(expected),label);
    return JSON.parse(wrapper.body);
  };
  const original=(wrapper,label)=>{
    require(obj(wrapper)&&typeof wrapper.body==="string","Missing complete current original: "+label);
    return hashText(wrapper.body,wrapper.record,label).value;
  };
  const textOriginal=(wrapper,expected,label)=>{
    require(obj(wrapper)&&typeof wrapper.body==="string","Missing complete fixed source: "+label);
    pinned(wrapper.record,expected,label);
    U.assertIdentity(U.rawIdentity(U.utf8Encode(wrapper.body,U.LIMITS.logical_record_bytes)),pin(expected),label+" bytes");
    return wrapper.body;
  };
  const projected=map=>{
    require(obj(map),"Missing exact identity map");
    return Object.fromEntries(Object.entries(map).map(([path,r])=>[path,pin(r)]));
  };
  const literal=text=>U.parseLosslessJSON(text).value;
  const finiteFloat=x=>{
    const n=Number(numericLexeme(x));
    require(Number.isFinite(n)&&Math.abs(n)<=1000000000,"Finite bounded process numeric value");
    return n;
  };
  const floatToken=n=>{
    require(Number.isFinite(n)&&Math.abs(n)<=1000000000,"Finite bounded process arithmetic");
    return literal(JSON.stringify(n));
  };
  require(obj(input)&&input.schema==="p196-a0-consumer25-actual-input-v1","Wrong exact A0 consumer25 actual input");
  const scope=authored(input.fixed_scope,FIXED.scope,"frozen A0 scope");
  const inactive=authored(input.fixed_binding_template,FIXED.inactive,"frozen inactive A0 binding");
  const sourceText=textOriginal(input.fixed_target_source,FIXED.source,"literal full13/full12 source");
  const auditText=textOriginal(input.fixed_target_audit,FIXED.audit,"literal full13/full12 imported audit");
  const row=scope.targets[0];
  const COUNTS={accepted_pairs:39,accepted_context_objects:39,accepted_context_files:78,
    accepted_sidecar_files:38,new_source_audit_files:2,initial_context_objects:39,initial_context_files:80,
    final_context_objects:40,final_context_files:81,new_modules:1,new_endpoints:2,
    explicit_arguments:25,native_stages:3,accepted_dependency_native_calls:0};
  same(scope.counts,COUNTS,"Exact accepted39 and one full25 consumer counts");
  require(scope.schema==="p196-a0-twelfth-growing-ray-consumer25-native-scope-v1"&&
    scope.status==="INACTIVE_SOURCE_ONLY_ACCEPTED39_IDENTITIES_CURRENT_INPUT_UNBOUND"&&
    scope.repository==="taco-jpg/p196-algorithm"&&scope.targets.length===1,"Exact frozen A0 scope/state");
  same(scope.infrastructure,[],"No new support/infrastructure module");
  require(row.module==="P196.Direct196Overflow.AZeroTwelfthGrowingRayExclusion"&&
    row.namespace==="Direct196Overflow.AZeroTwelfthGrowingRayExclusion","Import module and actual namespace remain distinct");
  same(row.endpoints,[
    "Direct196Overflow.AZeroTwelfthGrowingRayExclusion.twelfth_front_nongrowing",
    "Direct196Overflow.AZeroTwelfthGrowingRayExclusion.actual_nongrowing_twelfth_from_eleventh"],
    "Exactly the two complete supplied endpoint names");
  same(row.full_statements.map(f=>f.explicit_arguments),[13,12],"Exact full13/full12 argument counts");
  same(row.audit_example_arities,[13,12],"Both complete imported callers");
  require(row.primary_explicit_arguments===25&&row.source_native_acceptance===null&&
    row.selected_source_native_attempts===0,"No prior acceptance of selected consumer bytes");
  same(row.supplemental_statements,[],"No supplemental theorem scope");
  for(const f of row.full_statements){
    require(sourceText.split(f.public_header+" := by").length===2,"Exact complete public type: "+f.endpoint);
    require(auditText.split(f.full_block).length===2,"Exact complete imported caller: "+f.endpoint);
  }
  pinned(row.source,FIXED.source,"Literal consumer source identity");
  pinned(row.audit,FIXED.audit,"Literal imported audit identity");
  same([...sourceText.matchAll(/^import (.+)$/gm)].map(m=>m[1]),row.imports,"Exact source import set");
  same([...auditText.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[row.module],"Audit imports only the consumer");
  for(const [text,tokens,endpoints,label] of [
    [sourceText,row.source_query_tokens,row.source_axiom_endpoints,"source"],
    [auditText,row.audit_query_tokens,row.audit_axiom_endpoints,"audit"]]){
    same([...text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),tokens,"Literal "+label+" queries");
    same(tokens.map(token=>row.namespace+"."+token),endpoints,"Qualified "+label+" observation names");
    same(endpoints,row.endpoints,"Both endpoints queried in "+label);
    require(!/\bsorry\b|(^|\n)\s*(axiom|unsafe)\b/.test(text),"No placeholder in selected "+label);
  }
  same(scope.stage_order,[
    {name:"01_compile_consumer",kind:"compile",original_kind:"source"},
    {name:"02_full13_full12_audit",kind:"audit",original_kind:"audit"},
    {name:"03_default_official_replay",kind:"replay",original_kind:"replay"}],
    "Compile then full audit then official same-object replay");
  same(scope.prior_native_costs,{attempts:0,active_seconds:0},"Zero prior consumer cost");
  for(const k of ["extra_native_processes","compiler_version_processes","support_calls","history_calls"])
    require(scope[k]===0,"No extra native call: "+k);
  for(const k of ["future_current_execution","future_physical_transport","future_runtime_authority",
    "future_native_result","future_native_acceptance"])require(scope[k]===null,"Fixed scope future slot remains NULL: "+k);
  require(scope.limits.aggregate_active_seconds===180&&scope.limits.overall_cpu_seconds===180&&
    scope.limits.overall_wall_seconds===180&&scope.limits.active_stop_headroom_seconds===0.2&&
    scope.limits.sampled_rss_bytes===3221225472&&scope.limits.virtual_memory_bytes===8589934592&&
    scope.limits.sample_interval_seconds===0.05&&scope.limits.cleanup_wall_seconds===5&&
    scope.limits.one_cpu===true&&scope.limits.threads===1&&scope.limits.default_stack_unchanged===true,
    "Literal active180/CPU180, RSS3GiB/AS8GiB, cleanup5 and one-CPU limits");
  require(scope.output_contract.success_raw_members===24&&scope.exporter_limits.raw_export_max_files===24&&
    scope.exporter_limits.raw_export_chunk_bytes===32768,"Exact24 original protocol");
  const authorities={};
  require(obj(input.fixed_authorities),"Missing complete immutable authority bodies");
  keys(input.fixed_authorities,Object.keys(scope.authorities),"Exactly five immutable authorities");
  for(const [role,p] of Object.entries(scope.authorities))
    authorities[role]=authored(input.fixed_authorities[role],p,"fixed authority "+role);
  const accepted={},sidecars={},manifest=authorities.accepted38_manifest;
  require(manifest.source_count===38&&manifest.object_file_count===76&&manifest.records.length===38,"Original accepted38 manifest");
  for(const r of manifest.records){
    const base=r.module.replace(/\./g,"/");
    require(!own(accepted,base+".lean"),"Duplicate original accepted module");
    accepted[base+".lean"]=pin(r.source);
    for(const product of r.objects){
      if(product.path.endsWith(".olean")){
        require(!own(accepted,base+".olean"),"Duplicate old object");accepted[base+".olean"]=pin(product);
      }else{
        require(product.path.endsWith(".ilean")&&!own(sidecars,base+".ilean"),"Exact separate old ilean");
        sidecars[base+".ilean"]=pin(product);
      }
    }
  }
  require(Object.keys(accepted).length===76&&Object.keys(sidecars).length===38,"Original38 source/object pairs plus separate38 sidecars");
  const publication=authorities.accepted38_publication_index;
  require(publication.schema==="p196-exact38-data-recovery-publication-v1"&&
    publication.selection.manifest===pin(scope.authorities.accepted38_manifest).computed_git_blob&&
    publication.selection.modules===38&&publication.selection.files===114&&
    publication.selection.matched_each_size_sha256_and_git_blob===true&&
    publication.verification.native_calls===0&&publication.verification.new_lean_acceptance===false,
    "Accepted38 DATA publication carries no new native acceptance");
  require(publication.selection.records.length===114,"Exact complete DATA publication rows");
  const seenPublication=new Set();
  for(const r of publication.selection.records){
    const name=r.module.replace(/\./g,"/")+"."+r.extension;
    require(!seenPublication.has(name),"Duplicate DATA publication name");seenPublication.add(name);
    pinned({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob_identity},
      r.extension==="ilean"?sidecars[name]:accepted[name],"Original DATA member "+name);
  }
  require(authorities.accepted38_admission.schema==="ROOT365_A0_LATE_ELEVENTH_TWELFTH_ACTUAL_ADMISSION"&&
    authorities.accepted38_admission.global_resolution===false,"Literal historical scoped accepted38 admission");
  const generic=authorities.adoption399,gm="P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay",gb=gm.replace(/\./g,"/");
  require(generic.status==="ROOT_AND_INDEPENDENT_ADMITTED_HIGH_RAY28"&&Array.isArray(generic.accepted_modules)&&generic.accepted_modules.includes(gm),"Exact generic399 scoped admission");
  accepted[gb+".lean"]=pin(generic.accepted_context[gb+".lean"]);
  accepted[gb+".olean"]=pin(generic.accepted_context[gb+".olean"]);
  require(accepted[gb+".lean"].computed_git_blob==="1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903"&&
    accepted[gb+".olean"].computed_git_blob==="c8b6795efb31e5be4b10d73fafafc27c185ab55f","Exact admitted generic ray source/object");
  same(projected(scope.accepted_context),accepted,"Exact39 source/object byte identities");
  same(projected(scope.accepted_sidecar_custody),sidecars,"Old38 ileans remain separate custody");
  require(Object.keys(accepted).length===78&&scope.accepted_pairs.length===39&&scope.direct_input_count===117,"Exact39/78 plus38 sidecars plus current117th receipt");
  same([...scope.direct_input_paths].sort(),[...Object.keys(accepted).map(p=>"context/"+p),
    ...Object.keys(sidecars).map(p=>"sidecars/"+p),"authority/host-input-validation.json"].sort(),
    "Exact117 direct input paths");
  const plan=authorities.plan;
  require(plan.source_calls===1&&plan.audit_calls===1&&plan.official_replays===1&&
    plan.support_calls===0&&plan.history_calls===0&&plan.actual_calls===0,"Original only-consumer native plan");
  same(plan.public_arities,[13,12],"Original full25 plan");
  same(plan.jobs.map(r=>r.id),scope.stage_order.map(r=>r.name),"Exact original plan order");
  pass("Fixed complete source/audit/types, immutable accepted39 and separate-sidecar authorities, and original three-call plan");

  const e=input.external_expected;
  require(obj(e),"Missing current externally authenticated host authority");
  keys(e,externalFields,"Exact22 current A0 external fields");
  for(const k of externalFields)require(e[k]!==null&&e[k]!==undefined,"Unbound current A0 field: "+k);
  for(const k of ["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record"])
    require(pin(e[k]).bytes>0,"Missing complete actual host/log/decoder identity: "+k);
  require(pin(e.decoder_record).computed_git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1",
    "Unchanged generic raw original decoder");
  for(const k of ["host_source_review","host_actual_output_review","source_commit","base_commit"])
    require(hex40(e[k]),"Missing current exact Git authority: "+k);
  for(const k of ["run_id","job_id"])
    require(Number.isSafeInteger(e[k])&&e[k]>0,"Current positive execution integer: "+k);
  require(e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome),"Exact current attempt and genuine terminal outcome");
  for(const k of ["workflow_name","job_name","os_defpath"])
    require(typeof e[k]==="string"&&e[k].length>0&&!/[\u0000\r\n]/.test(e[k]),"Unbound current execution string: "+k);
  safeAbs(e.runner_temp,"runner_temp");
  require(e.source_commit!==generic.execution.source_commit&&e.run_id!==generic.execution.run_id&&
    e.job_id!==generic.execution.job_id,"Historical generic399 execution is not this consumer execution");
  const binding=original(e.component_binding_original,"complete current component binding");
  const validation=original(e.host_input_validation_original,"genuine current117th host validation");
  require(pin(e.component_binding_original.record).bytes<=1048576&&
    pin(e.host_input_validation_original.record).bytes<=scope.limits.small_input_bytes,
    "Bounded complete separate originals");
  keys(binding,scope.binding_keys,"Exact22 producer binding keys");
  require(binding.schema==="p196-a0-consumer25-run-binding-v1"&&
    binding.state==="ROOT_BOUND_EXACT39_AND_RUNTIME_FOR_A0_CONSUMER25"&&
    binding.supplier_mode==="COPY_EXACT39_NO_ACCEPTED_NATIVE_WORK","Active exact39 consumer-only binding");
  require(inactive.state==="INACTIVE_SOURCE_ONLY_CURRENT_INPUT_AND_EXECUTION_UNBOUND","Literal inactive source template");
  keys(inactive,scope.binding_keys,"Exact fixed binding-template keys");
  for(const k of scope.binding_keys)if(inactive[k]!==null&&k!=="state")
    same(binding[k],inactive[k],"Literal fixed binding value: "+k);
  for(const k of [...executionFields,"workflow_name","job_name"])
    same(binding[k],e[k],"Current original binding/external execution: "+k);
  pinned(binding.controller_record,FIXED.controller,"Exact current native controller");
  pinned(binding.scope_record,FIXED.scope,"Exact current native scope");
  same(binding.root_source_review,e.host_source_review,"Current Root source approval");
  same(binding.current_host_source_review,e.host_source_review,"Same current host source approval");
  for(const k of ["provider_requests_by_component","accepted_dependency_native_calls","current_native_prior_attempts"])
    require(binding[k]===0,"No provider/accepted dependency/prior consumer native work: "+k);
  require(obj(e.materialization_paths),"Missing authenticated materialization/custody mapping");
  keys(e.materialization_paths,["input_root","runtime_root","custody_files"],"Exact direct-root and bounded whole-custody interface");
  const work=e.runner_temp+"/"+scope.paths.work_directory;
  const overlaps=(a,b)=>a===b||a.startsWith(b+"/")||b.startsWith(a+"/");
  for(const k of ["input_root","runtime_root"]){
    safeAbs(e.materialization_paths[k],k);same(binding[k],e.materialization_paths[k],"Exact actual "+k);
    require(!overlaps(binding[k],work),"Current "+k+" overlaps native work");
  }
  require(binding.input_root!==binding.runtime_root,"Distinct direct-input and runtime roots");
  same(binding.custody_files,e.materialization_paths.custody_files,"Exact externally authenticated local custody list");
  require(Array.isArray(binding.custody_files)&&binding.custody_files.length>0&&binding.custody_files.length<=8,
    "Nonempty bounded current whole-file custody");
  const custodyPaths=new Set();
  let physicalCovered=false;
  for(const item of binding.custody_files){
    keys(item,["path","record","role"],"Exact custody item");safeAbs(item.path,"protected custody file");
    require(typeof item.role==="string"&&item.role.length>0&&!custodyPaths.has(item.path)&&
      !overlaps(item.path,work),"Distinct outside-work original custody item");
    custodyPaths.add(item.path);
    const p=pin(item.record);
    require(p.bytes>0&&p.bytes<=scope.limits.carrier_max_bytes,"Finite current protected file size");
    if(U.equalLosslessValues(p,pin(e.physical_transport_expected)))physicalCovered=true;
  }
  require(physicalCovered,"The actual physical transport must be included in protected whole-file custody");
  pinned(binding.physical_transport_record,e.physical_transport_expected,"Current physical transport, not a virtual inner member");
  require(pin(binding.physical_transport_record).bytes>0&&
    pin(binding.physical_transport_record).bytes<=scope.limits.carrier_max_bytes,"Finite actual physical transport");
  pinned(binding.host_input_validation_record,e.host_input_validation_original.record,"Exact original117th receipt identity");
  keys(validation,scope.host_input_validation.required_fields,"Exact22 host-validation fields");
  require(validation.schema==="p196-a0-consumer25-exact39-local-input-validation-v1"&&
    validation.status==="ROOT_AUTHENTICATED_EXACT39_AND_RUNTIME_FOR_A0_CONSUMER25",
    "Genuine current exact39/runtime validation");
  keys(validation.current_execution,executionFields,"Exact current execution wrapper");
  for(const k of executionFields)same(validation.current_execution[k],e[k],"Current117th execution: "+k);
  same(validation.root_host_source_review,e.host_source_review,"Current117th source approval");
  for(const [field,role]of [
    ["accepted38_manifest_record","accepted38_manifest"],
    ["accepted38_admission_record","accepted38_admission"],
    ["accepted38_publication_record","accepted38_publication_index"],
    ["generic399_admission_record","adoption399"]])
    pinned(validation[field],scope.authorities[role],"Exact fixed current-copy authority: "+field);
  same(projected(validation.accepted_context_identity),accepted,"Exact current39 copied pair identities");
  same(projected(validation.accepted_sidecar_identity),sidecars,"Exact current38 separately retained sidecars");
  require(validation.all_direct_inputs_authenticated===true&&validation.accepted_source_object_pairs===39&&
    validation.sidecars_outside_native_context===38&&validation.accepted_dependency_native_calls===0&&
    validation.provider_requests_by_component===0&&validation.current_native_attempts===0&&
    validation.native_acceptance_claimed===false,"Current input copy has116 authenticated DATA files and no native credit");
  pinned(validation.physical_transport_record,binding.physical_transport_record,"Same actual physical transport in receipt/binding");
  same(validation.protected_custody_files,binding.custody_files,"Same actual whole-file custody in receipt/binding");
  require(validation.checker_source_commit===scope.runtime.checker_commit&&
    pin(validation.runtime_manifest_record).sha256===scope.runtime.manifest_sha256&&
    scope.runtime.regular_file_count===4672,"Exact approved R95 manifest and checker commit");
  const cores=Object.fromEntries(scope.runtime.required_original_core.map(c=>[c.role,pin(c)]));
  same(projected(validation.runtime_core_records),cores,"Exact original lean/shared/checker core bytes");
  pass("All22 current external bindings, original component binding and genuine117th validation; exact physical whole-custody and runtime authority");
  const stageRows=scope.stage_order.map((s,i)=>({...s,number:i+1,row}));
  const stageNames=stageRows.map(s=>s.name),byStage=Object.fromEntries(stageRows.map(s=>[s.name,s]));
  const expectedSuccess=[];
  for(const name of stageNames){
    for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])
      expectedSuccess.push("stages/"+name+"/"+tail);
    expectedSuccess.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
  }
  expectedSuccess.push("a0-consumer25-parent-validation.json","runtime-original-validation.json",
    "a0-consumer25-acceptance.json","attempt-result.json",
    "auxiliary-products/01_compile_consumer.json","auxiliary-products/02_full13_full12_audit.json");
  require(expectedSuccess.length===24&&new Set(expectedSuccess).size===24,"Exact18 stage files plus six original receipts");
  require(obj(input.raw_files)&&obj(e.raw_file_records),"Missing actual native original maps");
  keys(input.raw_files,Object.keys(e.raw_file_records),"Native original wrappers match outer decoder identities");
  const raw={},values={},analyses={};
  for(const [name,item]of Object.entries(input.raw_files)){
    require(expectedSuccess.includes(name)&&obj(item),"Unexpected native member or missing wrapper: "+name);
    pinned(item.record,e.raw_file_records[name],name+" actual decoder identity");
    const p=pin(item.record),maximum=name.endsWith(".bin")?16777216:8388608;
    require(p.bytes<=maximum,"Native original byte bound: "+name);
    let bytes;
    if(own(item,"base64")){
      require(!own(item,"parts")&&p.bytes<=U.LIMITS.raw_bytes,"Use canonical ordered parts for originals beyond one transport record");
      bytes=U.decodeCanonicalBase64(item.base64);
    }else{
      require(Array.isArray(item.parts)&&item.parts.length<=512,"Missing bounded original parts");
      require(p.bytes===0?item.parts.length===0:item.parts.length>0,"Exact empty-original convention");
      bytes=new Uint8Array(p.bytes);let offset=0;
      for(const part of item.parts){
        require(obj(part)&&part.offset===offset,"Contiguous ordered original part");
        const piece=U.decodeCanonicalBase64(part.base64);
        U.assertIdentity(U.rawIdentity(piece),pin(part.record),"Exact canonical original part");
        require(piece.length>0&&piece.length<=32768&&offset+piece.length<=p.bytes,"Original part length");
        bytes.set(piece,offset);offset+=piece.length;
      }
      require(offset===p.bytes,"Complete original byte range");
    }
    U.assertIdentity(U.rawIdentity(bytes),p,name+" whole exact original");
    raw[name]=bytes;
    if(name.endsWith(".json")){
      const parsed=U.parseLosslessJSON(U.utf8Decode(bytes));
      values[name]=parsed.value;analyses[name]=parsed;
    }
  }
  const missingSuccess=expectedSuccess.filter(n=>!own(raw,n));
  require(Object.keys(raw).length<=24,"Native original count bound");
  if(e.terminal_outcome==="SUCCESS")require(missingSuccess.length===0,"Successful current output lacks exact24 originals: "+missingSuccess.join(","));
  const needJSON=name=>{require(own(values,name),"Missing genuine original JSON: "+name);return values[name];};
  const rawPin=name=>{require(own(raw,name),"Missing genuine original bytes: "+name);return U.rawIdentity(raw[name]);};
  const sameExecution=(r,label)=>{
    keys(r,executionFields,label+" exact current execution fields");
    for(const k of executionFields)same(r[k],e[k],label+" "+k);
  };
  const numericTokens=()=>Object.fromEntries(Object.entries(analyses).map(([name,a])=>[name,a.number_tokens]));
  pass("Only the exact native24 member set; complete raw bytes and lossless decimal/integer observations");

  const cwd=work+"/context",evidence=work+"/evidence",runtime=binding.runtime_root;
  const lean=runtime+"/"+scope.runtime.lean_relative_path,checker=runtime+"/"+scope.runtime.checker_relative_path;
  const auxiliary=scope.auxiliary_products;
  const commands={
    "01_compile_consumer":[lean,"-DwarningAsError=true","-DElab.async=false","-o",cwd+"/"+row.context_object,
      "-i",evidence+"/"+auxiliary.compile_ilean,row.context_source],
    "02_full13_full12_audit":[lean,"-DwarningAsError=true","-DElab.async=false","-o",evidence+"/"+auxiliary.audit_olean,
      "-i",evidence+"/"+auxiliary.audit_ilean,row.context_audit],
    "03_default_official_replay":[checker,"--verbose",row.module]
  };
  const startFields=["schema","status","name","command","cwd","environment","timeout_seconds",
    "overall_remaining_seconds","cpu_remaining_seconds","cpu_affinity","virtual_memory_bytes",
    "default_stack_unchanged","source_commit","raw_stdout","raw_stderr",
    "aggregate_active_seconds_before","aggregate_active_limit_seconds","active_stop_headroom_seconds",
    "sampled_rss_limit_bytes","rss_sample_interval_seconds","cleanup_limit_seconds"];
  const resultExtraFields=["returncode","timed_out","interrupted_signal","stream_limit_exceeded","raw_streams_complete",
    "residual_group_after_leader_exit","cleanup_error","failure","warning_seen","stdout","stderr",
    "elapsed_seconds","aggregate_wall_seconds","active_seconds","cleanup_seconds","aggregate_active_seconds",
    "sampled_rss_peak_bytes","rss_samples","rss_limit_exceeded","native_process_started"];
  let environment=null,affinity=null;
  const errorRecord=(r,label)=>{
    require(r===null||obj(r),label+" nullable error object");
    if(r!==null){
      keys(r,["type","message"],label+" exact error fields");
      require(typeof r.type==="string"&&r.type.length>0&&typeof r.message==="string",label+" error text");
    }
  };
  function checkProcess(name,requirePass){
    const prefix="stages/"+name+"/",start=needJSON(prefix+"started.json"),p=needJSON(prefix+"process-result.json");
    keys(start,startFields,name+" exact process-start fields");
    keys(p,[...startFields,...resultExtraFields],name+" exact process-result fields");
    require(start.schema==="p196-original18-owned-stage-start-v1"&&start.status==="STARTED"&&
      p.schema==="p196-original18-owned-stage-result-v1"&&["PASS","FAILED"].includes(p.status),name+" process schemas/statuses");
    for(const k of startFields)if(k!=="schema"&&k!=="status")same(p[k],start[k],name+" original start/result "+k);
    require(start.name===name&&start.cwd===cwd&&start.source_commit===e.source_commit&&
      start.raw_stdout==="stdout.bin"&&start.raw_stderr==="stderr.bin",name+" exact execution/stream fields");
    same(start.command,commands[name],name+" exact consumer-only command");
    const env=start.environment;
    require(obj(env)&&env.LEAN_PATH===cwd&&env.LEAN_SYSROOT===runtime+"/runtime/toolchain"&&
      env.PATH===runtime+"/runtime/toolchain/bin:"+e.os_defpath&&env.LC_ALL==="C"&&
      env.LEAN_NUM_THREADS==="1"&&env.KERNEL_REPLAY_JOBS==="1"&&env.KERNEL_REPLAY_BATCH_SIZE==="1"&&
      env.TMPDIR===e.runner_temp&&env.NO_COLOR==="1",name+" exact serial runtime environment");
    keys(env,["LEAN_PATH","LEAN_SYSROOT","PATH","LC_ALL","LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS",
      "KERNEL_REPLAY_BATCH_SIZE","TMPDIR","NO_COLOR",...(own(env,"RUNNER_TRACKING_ID")?["RUNNER_TRACKING_ID"]:[])],
      name+" exact environment keys");
    if(own(env,"RUNNER_TRACKING_ID"))require(typeof env.RUNNER_TRACKING_ID==="string"&&env.RUNNER_TRACKING_ID.length>0,"Nonempty original runner tracking ID");
    if(environment===null)environment=env;else same(env,environment,"Unchanged current native environment");
    require(Array.isArray(start.cpu_affinity)&&start.cpu_affinity.length===1&&
      Number.isSafeInteger(start.cpu_affinity[0])&&start.cpu_affinity[0]>=0&&
      start.virtual_memory_bytes===8589934592&&start.default_stack_unchanged===true,
      name+" one CPU, exact address space and unchanged stack");
    if(affinity===null)affinity=start.cpu_affinity;else same(start.cpu_affinity,affinity,"One unchanged CPU affinity");
    require(start.aggregate_active_limit_seconds===180&&start.sampled_rss_limit_bytes===3221225472&&
      start.cleanup_limit_seconds===5,"Exact active/RSS/cleanup process bounds");
    require(cmp(start.active_stop_headroom_seconds,literal("0.2"))===0&&
      cmp(start.rss_sample_interval_seconds,literal("0.05"))===0,"Exact headroom and RSS sampling interval");
    between(start.aggregate_active_seconds_before,0,180,name+" previous active duration");
    between(start.overall_remaining_seconds,literal("0.2"),180,name+" remaining active budget",true);
    between(start.cpu_remaining_seconds,1,180,name+" remaining measured child CPU envelope");
    require(cmp(start.overall_remaining_seconds,floatToken(180-finiteFloat(start.aggregate_active_seconds_before)))===0,
      name+" literal binary64 remaining-active subtraction");
    require(cmp(start.timeout_seconds,floatToken(Math.min(finiteFloat(start.overall_remaining_seconds)-0.2,180)))===0,
      name+" literal timeout min with active headroom");
    for(const k of ["timed_out","stream_limit_exceeded","raw_streams_complete","residual_group_after_leader_exit",
      "warning_seen","rss_limit_exceeded","native_process_started"])require(typeof p[k]==="boolean",name+" original boolean "+k);
    require(p.returncode===null||Number.isSafeInteger(p.returncode),name+" original return code");
    require(p.interrupted_signal===null||(Number.isSafeInteger(p.interrupted_signal)&&p.interrupted_signal>0),name+" interruption signal");
    require(p.cleanup_error===null||typeof p.cleanup_error==="string",name+" cleanup failure text");
    errorRecord(p.failure,name+" process failure");
    require(p.raw_streams_complete===(!p.timed_out&&p.interrupted_signal===null&&!p.stream_limit_exceeded&&
      !p.rss_limit_exceeded&&p.cleanup_error===null),name+" exact stream-completeness predicate");
    const passed=p.returncode===0&&p.raw_streams_complete&&p.failure===null&&!p.warning_seen&&!p.residual_group_after_leader_exit;
    require((p.status==="PASS")===passed,name+" exact owned-process verdict");
    for(const k of ["elapsed_seconds","aggregate_wall_seconds","active_seconds","cleanup_seconds","aggregate_active_seconds"])
      require(cmp(p[k],0)>=0,name+" nonnegative exact "+k);
    require(cmp(p.elapsed_seconds,p.active_seconds)>=0&&cmp(p.elapsed_seconds,p.cleanup_seconds)>=0&&
      cmp(p.aggregate_wall_seconds,p.elapsed_seconds)>=0,name+" observed elapsed/active/cleanup relationships");
    require(cmp(p.aggregate_active_seconds,floatToken(finiteFloat(start.aggregate_active_seconds_before)+finiteFloat(p.active_seconds)))===0,
      name+" literal binary64 aggregate-active update");
    for(const k of ["sampled_rss_peak_bytes","rss_samples"])
      require(Number.isSafeInteger(p[k])&&p[k]>=0,name+" exact nonnegative "+k);
    require(p.rss_limit_exceeded===(p.sampled_rss_peak_bytes>3221225472),name+" exact sampled RSS bound flag");
    for(const [tail,key]of [["stdout.bin","stdout"],["stderr.bin","stderr"]]){
      if(p[key]===null)require(!own(raw,prefix+tail),name+" absent stream has no invented raw bytes");
      else{
        fingerprint(p[key],name+" "+key,16777216);
        pinned(p[key],rawPin(prefix+tail),name+" exact original "+key);
      }
    }
    if(requirePass){
      require(passed&&p.native_process_started&&p.stdout!==null&&p.stderr!==null,name+" complete successful owned process");
      between(p.aggregate_active_seconds,0,180,name+" aggregate active duration within180");
      between(p.cleanup_seconds,0,5,name+" cleanup duration within5");
      require(p.sampled_rss_peak_bytes<=3221225472,name+" sampled RSS within3GiB");
      const text=U.utf8Decode(raw[prefix+"stdout.bin"])+"\n"+U.utf8Decode(raw[prefix+"stderr.bin"]);
      require(!/\bwarning\s*:|declaration uses ['"]sorry/im.test(text),name+" no original warning or sorry");
    }
    return {start,result:p};
  }
  function parseAxioms(name,expected){
    const text=U.utf8Decode(raw["stages/"+name+"/stdout.bin"])+"\n"+U.utf8Decode(raw["stages/"+name+"/stderr.bin"]);
    const observed={};
    for(const m of text.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)){
      require(!own(observed,m[1]),"Duplicate exact printed endpoint: "+m[1]);
      observed[m[1]]=m[2].split(",").map(x=>x.trim()).filter(Boolean).sort();
    }
    for(const m of text.matchAll(/'([^']+)' does not depend on any axioms/g)){
      require(!own(observed,m[1]),"Duplicate axiom-free endpoint: "+m[1]);observed[m[1]]=[];
    }
    keys(observed,expected,name+" exact complete original axiom-query set");
    for(const [endpoint,axioms]of Object.entries(observed))
      require(axioms.every(a=>scope.allowed_axioms.includes(a)),endpoint+" only ordinary allowed axioms");
    return observed;
  }
  function checkRuntimeReceipt(){
    const r=needJSON("runtime-original-validation.json");
    keys(r,["schema","status","manifest_record","core_records","checker_source_commit",
      "compiler_version_processes","tool_builds","compatibility_inferred"],"Exact native runtime receipt keys");
    require(r.schema==="p196-a0-consumer25-original-runtime-validation-v1"&&
      r.status==="EXACT_R95_TREE_AND_ORIGINAL_RUNTIME36_CORE_BYTES_AUTHENTICATED",
      "Exact complete R95 tree and original core validation");
    fingerprint(r.manifest_record,"native current runtime manifest",8388608);
    pinned(r.manifest_record,validation.runtime_manifest_record,"Runtime manifest/current117th byte identity");
    require(r.manifest_record.sha256===scope.runtime.manifest_sha256&&r.checker_source_commit===scope.runtime.checker_commit,
      "Exact frozen R95 runtime manifest/checker source");
    same(projected(r.core_records),cores,"All three original runtime cores");
    require(r.compiler_version_processes===0&&r.tool_builds===0&&r.compatibility_inferred===false,
      "Runtime proof is actual original-byte authentication without extra native processes or inferred compatibility");
    return r;
  }
  function context(map,expectedPins,label,readonly=true){
    require(obj(map),label+" context map");keys(map,Object.keys(expectedPins),label+" exact member set");
    for(const [path,expected]of Object.entries(expectedPins)){
      fingerprint(map[path],label+" "+path);pinned(map[path],expected,label+" "+path+" bytes");
      if(readonly)require((map[path].mode&0o222)===0,label+" read-only "+path);
    }
    return map;
  }
  function checkParentReceipt(){
    const p=needJSON("a0-consumer25-parent-validation.json");
    keys(p,["schema","status","current_execution","input_validation_record","accepted38_manifest_record",
      "accepted38_admission_record","accepted38_publication_record","generic399_admission_record",
      "accepted_context_identity","accepted_sidecar_identity","restored_context_epoch","restored_object_epoch",
      "initial_context_epoch","runtime_manifest_record","runtime_core_records","accepted_dependency_native_calls",
      "sidecar_context_installations","provider_requests_by_component","physical_transport_record","canonical_ledger_written"],
      "Exact native accepted39 parent validation fields");
    require(p.schema==="p196-a0-consumer25-exact39-parent-validation-v1"&&
      p.status==="EXACT39_PAIRS_AND38_SEPARATE_SIDECARS_RESTORED","Exact accepted39 native restoration receipt");
    sameExecution(p.current_execution,"Native accepted39 parent receipt");
    pinned(p.input_validation_record,e.host_input_validation_original.record,"Native receipt authenticates the genuine117th original");
    for(const [field,role]of [
      ["accepted38_manifest_record","accepted38_manifest"],["accepted38_admission_record","accepted38_admission"],
      ["accepted38_publication_record","accepted38_publication_index"],["generic399_admission_record","adoption399"]]){
      same(p[field],scope.authorities[role],"Literal immutable parent authority record: "+field);
    }
    same(projected(p.accepted_context_identity),accepted,"Exactly39 native copied source/object pairs");
    same(projected(p.accepted_sidecar_identity),sidecars,"Exactly38 separate old sidecar identities");
    context(p.restored_context_epoch,accepted,"Original restored39/78 epoch");
    const objectNames=Object.keys(accepted).filter(path=>path.endsWith(".olean")).map(path=>path.slice(0,-6).replace(/\//g,"."));
    keys(p.restored_object_epoch,objectNames,"Exact39 restored object registry");
    for(const module of objectNames)same(p.restored_object_epoch[module],p.restored_context_epoch[module.replace(/\./g,"/")+".olean"],"Restored object/context epoch "+module);
    const initialPins={...accepted,[row.context_source]:pin(row.source),[row.context_audit]:pin(row.audit)};
    context(p.initial_context_epoch,initialPins,"Initial strict39/80 epoch");
    for(const path of Object.keys(accepted))same(p.initial_context_epoch[path],p.restored_context_epoch[path],"Accepted epoch unchanged during new text installation: "+path);
    pinned(p.runtime_manifest_record,validation.runtime_manifest_record,"Parent/current runtime manifest");
    same(projected(p.runtime_core_records),cores,"Parent exact original runtime cores");
    require(p.accepted_dependency_native_calls===0&&p.sidecar_context_installations===0&&
      p.provider_requests_by_component===0&&p.canonical_ledger_written===false,"No accepted work, sidecar context or canonical ledger");
    pinned(p.physical_transport_record,e.physical_transport_expected,"Parent current physical transport");
    return p;
  }
  function costs(c,label,success){
    keys(c,["aggregate_active_seconds","aggregate_measured_child_cpu_seconds","active_cap_seconds",
      "sampled_rss_limit_bytes","address_space_limit_bytes","cleanup_limit_seconds_per_call",
      "attempted_consumer_calls","prior_consumer_attempts","accepted_dependency_native_calls"],label+" exact measured-cost fields");
    require(c.active_cap_seconds===180&&c.sampled_rss_limit_bytes===3221225472&&
      c.address_space_limit_bytes===8589934592&&c.cleanup_limit_seconds_per_call===5&&
      c.prior_consumer_attempts===0&&c.accepted_dependency_native_calls===0,
      label+" literal original finite cost envelope");
    require(Number.isSafeInteger(c.attempted_consumer_calls)&&c.attempted_consumer_calls>=0&&c.attempted_consumer_calls<=3,
      label+" bounded attempted consumer calls, distinct from a successful process count");
    require(cmp(c.aggregate_active_seconds,0)>=0&&cmp(c.aggregate_measured_child_cpu_seconds,0)>=0,label+" nonnegative measured durations");
    if(success){
      require(c.attempted_consumer_calls===3,label+" exactly three attempted consumer calls");
      between(c.aggregate_active_seconds,0,180,label+" measured aggregate active duration");
      between(c.aggregate_measured_child_cpu_seconds,0,180,label+" measured aggregate child CPU");
    }
    return c;
  }

  const attemptFields=["schema","status","current_execution","last_started_stage","failure","counts",
    "accepted_fresh_modules","present_fresh_objects","completed_stage_records","process_records","auxiliary_records",
    "input_validation_record","native_costs","accepted_dependency_native_calls","compiler_version_processes",
    "provider_requests_by_component","raw_export_errors","completed_prefix_requires_separate_root_and_peer_admission",
    "partial_objects_are_not_acceptance","canonical_ledger_written"];
  const stageFields=["schema","status","module","classification","kind","original_plan_job","command","process",
    "context_before","context_after","direct_dependency_objects","observed_axioms","auxiliary_products","error",
    "canonical_replay_key","ledger_written","trace_synthesized","accepted_dependency_native_calls"];
  const inputFields=["module","classification","kind","original_plan_job","context_before","direct_dependency_objects",
    "source","full_interface_count","new_mathematical_credit"];
  function checkAttemptShape(a,success){
    keys(a,attemptFields,"Exact original attempt-result fields");
    require(a.schema==="p196-a0-consumer25-attempt-v1","Exact original A0 attempt schema");
    sameExecution(a.current_execution,"Original attempt execution");
    same(a.counts,COUNTS,"Original attempt exact scope");
    errorRecord(a.failure,"Original attempt failure");
    require(a.last_started_stage===null||stageNames.includes(a.last_started_stage),"Only an original consumer stage may be last started");
    require(obj(a.accepted_fresh_modules)&&obj(a.present_fresh_objects)&&obj(a.auxiliary_records)&&
      Array.isArray(a.completed_stage_records)&&Array.isArray(a.process_records)&&Array.isArray(a.raw_export_errors),
      "Original attempt collections");
    require(a.completed_stage_records.length<=3&&a.process_records.length<=3,"At most three current stage/process records");
    for(const k of ["accepted_dependency_native_calls","compiler_version_processes","provider_requests_by_component"])
      require(a[k]===0,"No additional attempt operation: "+k);
    require(a.completed_prefix_requires_separate_root_and_peer_admission===true&&a.partial_objects_are_not_acceptance===true&&
      a.canonical_ledger_written===false,"Failed/partial originals never grant completed-scope acceptance");
    if(a.input_validation_record!==null)pinned(a.input_validation_record,e.host_input_validation_original.record,"Original attempt/current117th record");
    for(const module of Object.keys(a.present_fresh_objects))require(module===row.module,"No unrelated diagnostic object");
    for(const module of Object.keys(a.accepted_fresh_modules))require(module===row.module,"No unrelated accepted current module");
    costs(a.native_costs,"Original attempt costs",success);
    if(success){
      require(a.status==="A0_CONSUMER25_COMPLETE_TWO_ENDPOINTS_ACCEPTED"&&a.failure===null&&
        a.last_started_stage==="03_default_official_replay","Complete original successful attempt");
      same(a.raw_export_errors,[],"No reported raw export errors");
    }else require(["FAILED_NO_A0_CONSUMER25_ACCEPTANCE","A0_CONSUMER25_COMPLETE_TWO_ENDPOINTS_ACCEPTED"].includes(a.status),
      "Diagnostic attempt status is a literal producer status");
    return a;
  }
  if(e.terminal_outcome==="FAILURE"){
    const runtimeReceipt=own(values,"runtime-original-validation.json")?checkRuntimeReceipt():null;
    const parentReceipt=own(values,"a0-consumer25-parent-validation.json")?checkParentReceipt():null;
    const attempt=own(values,"attempt-result.json")?checkAttemptShape(needJSON("attempt-result.json"),false):null;
    const observed=[];
    for(const s of stageRows){
      const base="stages/"+s.name+"/",processName=base+"process-result.json",stageName="stage-results/"+s.name+".json";
      let p=null;
      if(own(values,processName)&&own(values,base+"started.json")){
        const candidate=values[processName];
        const streamsAvailable=["stdout","stderr"].every(k=>candidate[k]===null||own(raw,base+k+".bin"));
        if(streamsAvailable)p=checkProcess(s.name,false).result;
      }
      const stage=own(values,stageName)?values[stageName]:null;
      if(stage!==null){
        keys(stage,stageFields,"Diagnostic original stage fields: "+s.name);
        require(stage.schema==="p196-a0-consumer25-native-stage-v1"&&stage.module===row.module&&
          stage.classification==="NEW_SOURCE"&&stage.kind===s.kind&&stage.original_plan_job===s.name&&
          ["PASS","FAILED"].includes(stage.status),"Diagnostic stage identity");
        same(stage.command,commands[s.name],"Diagnostic current command");
        require(stage.canonical_replay_key===null&&stage.ledger_written===false&&stage.trace_synthesized===false&&
          stage.accepted_dependency_native_calls===0,"Diagnostic stage no invented ledger/trace/dependency work");
        errorRecord(stage.error,"Diagnostic stage error");
        if(stage.process!==null&&p!==null)same(stage.process,p,"Diagnostic embedded/original process");
        if(p!==null&&p.status==="FAILED"){
          require(stage.status==="FAILED"&&stage.process===null&&stage.context_after===null,
            "A failed process() leaves embedded process and context_after NULL");
        }
        if(stage.status==="PASS")require(stage.error===null&&stage.process!==null&&stage.context_after!==null,
          "Reported successful stage retains its original process/context");
      }
      if(stage!==null||p!==null)observed.push({name:s.name,kind:s.kind,
        original_stage_record:stage===null?null:rawPin(stageName),
        reported_stage_status:stage===null?null:stage.status,
        original_process_record:p===null?null:rawPin(processName),
        reported_process_status:p===null?null:p.status,
        reported_context_after:stage===null?null:stage.context_after,
        mathematical_acceptance_claimed:false});
    }
    pass("Diagnostic-only original failure projection; missing files and NULL process/epoch fields remain explicit");
    return {
      schema:"p196-a0-consumer25-actual-result-v1",
      status:"QUALIFIED_A0_CONSUMER25_FAILURE_OR_INCOMPLETE_NO_ADMISSION",
      current_execution:Object.fromEntries(executionFields.map(k=>[k,e[k]])),
      original_job_log_record:pin(e.original_job_log_record),
      host_actual_output_review:e.host_actual_output_review,
      original_raw_records:Object.fromEntries(Object.keys(raw).map(n=>[n,rawPin(n)])),
      native_raw_file_count:Object.keys(raw).length,missing_success_originals:missingSuccess,
      runtime_validation_original:runtimeReceipt,parent_validation_original:parentReceipt,
      attempt_original:attempt,observed_stage_diagnostics:observed,
      reported_acceptance_original_present:own(values,"a0-consumer25-acceptance.json"),
      numeric_tokens:numericTokens(),native_success_predicates_completed:false,
      completed_scope_admission:false,accepted_endpoints:[],new_global_resolution:false,
      qualification:"Authenticated current original bytes and diagnostic producer fields only. No missing file, cost, process, epoch, or acceptance is synthesized. A separately reported success receipt does not change this terminal-failure verdict; Root and independent review remain required.",
      checks,check_count:checks.length
    };
  }
  const runtimeReceipt=checkRuntimeReceipt(),parent=checkParentReceipt();
  same(parent.runtime_manifest_record,runtimeReceipt.manifest_record,"One unchanged original runtime manifest epoch");
  pass("Actual complete R95/original-core receipt and exact39/78 restoration with38 sidecars outside strict context");
  const processResults=[],stageResults=[],stageRecords=[],auxiliaryReceipts={},axiomMaps={};
  let previousContext=parent.initial_context_epoch,previousActive=0,previousCPU=180,previousWall=0,newObject=null;
  const direct=Object.fromEntries(row.imports.map(module=>[module,parent.restored_object_epoch[module]]));
  require(Object.values(direct).every(Boolean),"Both original imported objects were in the accepted39 registry");
  for(const s of stageRows){
    const {start,result:p}=checkProcess(s.name,true);
    require(cmp(start.aggregate_active_seconds_before,previousActive)===0,"Exact serial aggregate-active boundary: "+s.name);
    require(cmp(start.cpu_remaining_seconds,previousCPU)<=0,"Measured child CPU budget cannot reset between calls");
    require(cmp(p.aggregate_wall_seconds,previousWall)>=0,"Observed aggregate wall time is monotone");
    previousActive=p.aggregate_active_seconds;previousCPU=start.cpu_remaining_seconds;previousWall=p.aggregate_wall_seconds;
    const i=needJSON("stage-inputs/"+s.name+".json"),r=needJSON("stage-results/"+s.name+".json");
    keys(i,inputFields,"Exact original stage-input fields: "+s.name);
    keys(r,stageFields,"Exact original native stage fields: "+s.name);
    for(const q of [i,r]){
      require(q.module===row.module&&q.classification==="NEW_SOURCE"&&q.kind===s.kind&&
        q.original_plan_job===s.name,"Only the exact current consumer stage: "+s.name);
      same(q.context_before,previousContext,"Exact serial context-before epoch: "+s.name);
      same(q.direct_dependency_objects,direct,"Exact unchanged accepted direct-import object epochs: "+s.name);
    }
    same(i.source,parent.initial_context_epoch[row.context_source],"Original selected source epoch");
    require(i.full_interface_count===(s.kind==="audit"?2:null)&&i.new_mathematical_credit===null,
      "Only the full imported audit carries two literal interface callers; no predeclared credit");
    require(r.schema==="p196-a0-consumer25-native-stage-v1"&&r.status==="PASS"&&r.error===null&&
      r.canonical_replay_key===null&&r.ledger_written===false&&r.trace_synthesized===false&&
      r.accepted_dependency_native_calls===0,"Successful exact stage without ledger/trace or accepted native work");
    same(r.command,commands[s.name],"Original stage exact command");
    same(r.process,p,"Embedded receipt is the complete original process-result");
    if(s.kind==="compile"){
      require(!own(previousContext,row.context_object),"No consumer object existed before the only compile");
      const pins={...projected(previousContext),[row.context_object]:pin(r.context_after[row.context_object])};
      context(r.context_after,pins,"Compiled strict40/81 context");
      require(r.context_after[row.context_object].bytes>0,"Nonempty generated consumer object");
      for(const path of Object.keys(previousContext))same(r.context_after[path],previousContext[path],"Compile preserved existing epoch: "+path);
      newObject=r.context_after[row.context_object];
    }else{
      same(r.context_after,previousContext,"Full audit/replay leaves every source/object epoch unchanged");
      same(r.context_after[row.context_object],newObject,"Same exact compiled consumer object at "+s.name);
    }
    if(s.kind==="replay"){
      require(r.observed_axioms===null,"Official replay does not invent axiom-query observations");
      same(r.auxiliary_products,{},"Replay has no auxiliary compilation products");
    }else{
      const observed=parseAxioms(s.name,s.kind==="compile"?row.source_axiom_endpoints:row.audit_axiom_endpoints);
      same(r.observed_axioms,observed,"Axiom map equals complete both-stream original observations");
      axiomMaps[s.kind]=observed;
      const receiptName="auxiliary-products/"+s.name+".json",aux=needJSON(receiptName);
      keys(aux,["schema","stage","products","native_context_installations","mathematical_acceptance_claimed"],
        "Exact auxiliary product receipt fields");
      require(aux.schema==="p196-a0-consumer25-auxiliary-products-v1"&&aux.stage===s.name&&
        aux.native_context_installations===0&&aux.mathematical_acceptance_claimed===false,
        "Auxiliary products remain outside native context and carry no theorem credit");
      keys(aux.products,s.kind==="compile"?["consumer_ilean"]:["audit_olean","audit_ilean"],"Exact auxiliary product roles");
      for(const [role,product]of Object.entries(aux.products)){
        fingerprint(product,s.name+" "+role);require(product.bytes>0&&(product.mode&0o222)===0,"Complete read-only auxiliary product");
      }
      same(r.auxiliary_products,aux.products,"Stage auxiliary products equal original separate receipt");
      auxiliaryReceipts[s.name]=aux;
    }
    previousContext=r.context_after;
    processResults.push(p);stageResults.push(r);
    stageRecords.push({name:s.name,module:row.module,kind:s.kind,classification:"NEW_SOURCE",status:"PASS",
      record:rawPin("stage-results/"+s.name+".json")});
  }
  same(axiomMaps.compile,axiomMaps.audit,"Complete source/full13/full12 audit axiom maps agree");
  require(Object.keys(previousContext).length===81&&Object.keys(previousContext).filter(p=>p.endsWith(".olean")).length===40,
    "Exactly one new consumer object in final40/81 context");
  for(const path of Object.keys(parent.restored_context_epoch))same(previousContext[path],parent.restored_context_epoch[path],"All accepted39 epochs remain unchanged through every current call");
  pass("All three serial original process bundles: compile→full13/full12 imported audit→official same-object replay, with exact auxiliary isolation and axiom observations");
  function completedRecords(records,label){
    require(Array.isArray(records)&&records.length===3,label+" three completed stage records");
    for(let i=0;i<3;i++){
      keys(records[i],["name","module","kind","classification","status","record"],label+" exact stage-record keys");
      for(const k of ["name","module","kind","classification","status"])same(records[i][k],stageRecords[i][k],label+" ordered "+k);
      fingerprint(records[i].record,label+" original stage receipt");
      pinned(records[i].record,stageRecords[i].record,label+" byte-exact stage-result join");
    }
  }
  const a=needJSON("a0-consumer25-acceptance.json");
  keys(a,["schema","status","current_execution","controller_record","scope_record","input_validation_record",
    "physical_transport_record","accepted_parent_objects","accepted_parent_context","initial_context","final_context",
    "accepted_fresh_modules","completed_stage_records","auxiliary_records","runtime_manifest_record","counts","stage_order",
    "native_costs","source_namespace","source_and_audit_bytes_unchanged","accepted_dependency_native_calls",
    "compiler_version_processes","provider_requests_by_component","canonical_ledger_written","new_global_resolution"],
    "Exact current scoped acceptance receipt fields");
  require(a.schema==="p196-a0-consumer25-scoped-acceptance-v1"&&
    a.status==="A0_CONSUMER25_COMPLETE_TWO_ENDPOINTS_ACCEPTED","Exact complete A0 consumer success receipt");
  sameExecution(a.current_execution,"Current scoped acceptance execution");
  same(a.controller_record,binding.controller_record,"Acceptance current native controller");
  pinned(a.scope_record,FIXED.scope,"Acceptance frozen scope");
  pinned(a.input_validation_record,e.host_input_validation_original.record,"Acceptance exact original117th receipt");
  same(a.physical_transport_record,binding.physical_transport_record,"Acceptance actual physical transport");
  same(a.accepted_parent_objects,parent.restored_object_epoch,"Acceptance unchanged39 object epochs");
  same(a.accepted_parent_context,parent.restored_context_epoch,"Acceptance unchanged78 original file epochs");
  same(a.initial_context,parent.initial_context_epoch,"Acceptance original39/80 context");
  same(a.final_context,previousContext,"Acceptance original final40/81 context");
  same(a.runtime_manifest_record,runtimeReceipt.manifest_record,"Acceptance unchanged exact runtime manifest epoch");
  same(a.counts,COUNTS,"Exact one-module/two-endpoint/full25 scoped acceptance counts");
  same(a.stage_order,scope.stage_order,"Complete original compile/audit/replay order");
  require(a.source_namespace===row.namespace&&a.source_and_audit_bytes_unchanged===true&&
    a.accepted_dependency_native_calls===0&&a.compiler_version_processes===0&&a.provider_requests_by_component===0&&
    a.canonical_ledger_written===false&&a.new_global_resolution===false,"Exact scoped success and zero-extra-work qualifications");
  keys(a.accepted_fresh_modules,[row.module],"Only one new consumer module may be accepted");
  const acceptedCurrent=a.accepted_fresh_modules[row.module];
  keys(acceptedCurrent,["status","source","object","endpoints","full_statements","full_audit_example_count",
    "explicit_arguments","source_observed_axioms","observed_axioms","canonical_replay_key","ledger_written"],
    "Exact accepted consumer full-interface fields");
  require(acceptedCurrent.status==="EXACT_SOURCE_FULL13_FULL12_AUDIT_SAME_OBJECT_OFFICIAL_REPLAY_ACCEPTED"&&
    acceptedCurrent.full_audit_example_count===2&&acceptedCurrent.explicit_arguments===25&&
    acceptedCurrent.canonical_replay_key===null&&acceptedCurrent.ledger_written===false,"Complete full25 admission candidate only");
  pinned(acceptedCurrent.source,row.source,"Exact unchanged source admitted candidate");
  same(acceptedCurrent.object,newObject,"Exactly the one compiled/audited/replayed object");
  same(acceptedCurrent.endpoints,row.endpoints,"Both exact endpoint names");
  same(acceptedCurrent.full_statements,row.full_statements,"Both complete original types and imported applications");
  same(acceptedCurrent.source_observed_axioms,axiomMaps.compile,"Complete original source axiom map");
  same(acceptedCurrent.observed_axioms,axiomMaps.audit,"Complete original imported-audit axiom map");
  completedRecords(a.completed_stage_records,"Acceptance");
  same(a.auxiliary_records,auxiliaryReceipts,"Acceptance preserves both complete auxiliary receipts");
  costs(a.native_costs,"Acceptance native costs",true);
  require(cmp(a.native_costs.aggregate_active_seconds,previousActive)===0,"Acceptance active total equals exactly the three current processes");
  const attempt=checkAttemptShape(needJSON("attempt-result.json"),true);
  same(attempt.input_validation_record,a.input_validation_record,"Final attempt exact current validation");
  same(attempt.accepted_fresh_modules,a.accepted_fresh_modules,"Attempt and acceptance agree on the full current scope");
  keys(attempt.present_fresh_objects,[row.module],"Exactly the current object is present");
  same(attempt.present_fresh_objects[row.module],newObject,"Final object preserves the complete compile/audit/replay epoch");
  completedRecords(attempt.completed_stage_records,"Attempt");
  same(attempt.completed_stage_records,a.completed_stage_records,"Attempt/acceptance same original stage-record epochs");
  same(attempt.process_records,processResults,"Attempt preserves all three complete original process results");
  same(attempt.auxiliary_records,auxiliaryReceipts,"Attempt retains both exact auxiliary-product receipts");
  require(cmp(attempt.native_costs.aggregate_active_seconds,previousActive)===0&&
    cmp(attempt.native_costs.aggregate_measured_child_cpu_seconds,a.native_costs.aggregate_measured_child_cpu_seconds)>=0,
    "Final measured active total is exact and child CPU observation does not reset");
  pass("Full25 scoped acceptance and final attempt join every original, complete endpoint, unchanged object/parent/runtime epoch and bounded native cost");
  const originalRecords=Object.fromEntries(expectedSuccess.map(n=>[n,rawPin(n)]));
  return {
    schema:"p196-a0-consumer25-actual-result-v1",
    status:"MATCHED_A0_CONSUMER25_FULL13_FULL12_ORIGINALS_PENDING_ROOT_AND_PEER_ADMISSION",
    current_execution:Object.fromEntries(executionFields.map(k=>[k,e[k]])),
    original_job_log_record:pin(e.original_job_log_record),
    host_controller_record:pin(e.host_controller_record),host_run_binding_record:pin(e.host_run_binding_record),
    host_source_review:e.host_source_review,host_actual_output_review:e.host_actual_output_review,
    native_controller_record:FIXED.controller,native_scope_record:FIXED.scope,
    native_raw_file_count:24,separate_original_count:2,original_raw_records:originalRecords,
    component_binding_original_record:pin(e.component_binding_original.record),
    host_input_validation_original_record:pin(e.host_input_validation_original.record),
    physical_transport_record:pin(e.physical_transport_expected),
    protected_custody_files:binding.custody_files,
    full_endpoints:row.endpoints,full_statements:row.full_statements,explicit_arguments:25,
    accepted_parent_objects:parent.restored_object_epoch,accepted_parent_context:parent.restored_context_epoch,
    initial_context:parent.initial_context_epoch,final_context:previousContext,
    new_object_record:newObject,object_payload_locally_acquired:false,
    source_observed_axioms:axiomMaps.compile,observed_axioms:axiomMaps.audit,
    source_audit_bytes_unchanged:true,auxiliary_records:auxiliaryReceipts,
    native_costs:a.native_costs,attempt_native_costs:attempt.native_costs,
    runtime_validation:runtimeReceipt,numeric_tokens:numericTokens(),
    native_success_predicates_completed:true,completed_scope_admission:false,
    accepted_dependency_native_calls:0,compiler_version_processes:0,provider_requests_by_verifier:0,
    native_calls_by_verifier:0,new_global_resolution:false,
    qualification:"Exact genuine native24 and two separate originals match the frozen consumer plan. The new object remains original-worker-authenticated artifact-only bytes. This pure reader grants no final Root/peer admission, creates no ledger, invokes no native process, and makes no global first-palindrome conclusion.",
    checks,check_count:checks.length
  };
}
