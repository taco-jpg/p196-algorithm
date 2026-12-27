/* Source-only actual-data verifier template. No I/O, native execution, archive acquisition,
   synthetic receipts, or host-schema inference. The caller must authenticate external_expected
   from the actual future host and its original log before invoking this function. */
function verifyA0Next18Actual(input, U) {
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
  require(obj(input) && input.schema === "p196-a0-next18-actual-input-v1", "Wrong actual input schema");
  require(obj(input.fixed_scope), "Missing fixed scope");
  pinned(input.fixed_scope.record, {bytes:96578,git_blob:"ad7c740fdeed7a4835616306a3be6a20eca265f7",sha256:"ffdf35b57990b8cdb5646b8b172fb75947412e010881eb310460a0998b1df623"}, "frozen next18 scope");
  const scope = hashText(input.fixed_scope.body, input.fixed_scope.record, "fixed scope").value;
  const row = scope.targets[0], module = row.module;
  require(scope.targets.length === 1 && module === "P196.Direct196Overflow.AZeroMinimumWidthPalindromicCore", "Wrong next18 target");
  same(row.full_statements.map(x => x.explicit_arguments), [9,9], "Full9+9 scope");
  pinned(row.source,{bytes:8161,git_blob:"850f33c42c050d25f282ff83c6b0dbbfc7937da8",sha256:"634098516aba4021e02235e1b9e16e861b9d582cb67ddebc0603037c6d08abde"},"selected next18 source");
  const fixedSource=scope.fixed_input_files.find(x=>x.path===row.source.path);
  require(fixedSource,"Missing fixed repaired source");
  pinned(fixedSource.record,row.source,"Fixed input and selected source agree");
  const prior=scope.native_prior_debits,budget=scope.native_group_caps;
  require(obj(prior)&&obj(budget),"Missing next18 finite group budget");
  same(budget,{wall_seconds:1200,cpu_seconds:1200},"New next18 group caps");
  require(prior.wall_seconds===0&&prior.cpu_seconds===0&&scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800,"Zero previous next18 attempts and unchanged recorded limits");
  const availableGroupWall=budget.wall_seconds-prior.wall_seconds;
  const availableGroupCPU=budget.cpu_seconds-prior.cpu_seconds;
  require(availableGroupWall===1200&&availableGroupCPU===1200,"Next18 group has no prior attempt debit");
  const checkPriorReceipt=(r,label)=>{
    same(r.native_group_caps,budget,label+" exact next18 group caps");
    same(r.native_prior_debits,prior,label+" exact zero previous next18 attempt debit");
  };
  const e = input.external_expected;
  require(obj(e), "Missing mandatory external expected host/execution/binding authority");
  for (const k of ["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record"]) pin(e[k]);
  for (const k of ["host_source_review","host_actual_output_review","source_commit","base_commit"])
    require(hex40(e[k]), "Unbound external "+k);
  for (const k of ["run_id","job_id"]) require(Number.isSafeInteger(e[k]) && e[k] > 0, "Unbound external "+k);
  require(e.attempt === 1 && ["SUCCESS","FAILURE"].includes(e.terminal_outcome), "Unbound attempt/terminal outcome");
  require(e.run_id!==52076781155&&e.job_id!==161023910363&&e.source_commit!=="854d6bb25158a0356e488e4b77a6d771ab718895","Accepted A0 originals cannot be current next18 output");
  for (const k of ["workflow_name","job_name","os_defpath"])
    require(typeof e[k] === "string" && e[k].length > 0, "Unbound external "+k);
  safeAbs(e.runner_temp, "runner_temp");
  require(obj(e.root_component_binding) && obj(e.effective_component_binding), "Missing both actual component bindings");
  const root = hashText(e.root_component_binding.body,e.root_component_binding.record,"original Root component binding").value;
  const binding = hashText(e.effective_component_binding.body,e.effective_component_binding.record,"effective component binding").value;
  const execution = ["source_commit","base_commit","run_id","job_id","attempt"];
  for (const k of [...execution,"workflow_name","job_name"]) {
    same(root[k],e[k],"External/Root binding "+k); same(binding[k],e[k],"External/effective binding "+k);
  }
  require(root.schema === "p196-a0-next18-run-binding-v1" &&
    root.state === "ROOT_BOUND_ACCEPTED_A0_PARENT26_FOR_NEXT18" &&
    root.supplier_mode === "RESTORE_ACCEPTED26_BUILD_NEXT18" && root.provider_requests_by_component === 0,
    "Inactive or wrong actual component binding");
  require(hex40(root.root_input_review), "Missing Root input review");
  same(root.root_input_review,e.host_source_review,"Same actual Root host source review");
  pinned(root.controller_record,{bytes:48095,git_blob:"a3ba3cf4d2eafa5aa870d8321d2ff0defe0a9ab2",sha256:"ecb4464a035d80e7f2d262338d047027455458f25afae1895aaaeb221bbcac3a"},"selected next18 controller");
  pinned(root.scope_record,input.fixed_scope.record,"bound scope");
  same(root.parent,scope.admitted_parent,"Historical317 authority");
  const acceptedA0=root.accepted_a0,core=scope.accepted_a0_requirement.core;
  require(obj(e.accepted_a0_expected)&&obj(acceptedA0),"Missing independently bound accepted A0 authority");
  same(acceptedA0,e.accepted_a0_expected,"Exact external accepted A0 authority");
  require(acceptedA0.status==="ROOT_AND_INDEPENDENT_ADMITTED_A0_CORE14","A0 parent not admitted");
  const acceptedExecution={source_commit:"854d6bb25158a0356e488e4b77a6d771ab718895",base_commit:"7c47019cc8b64d9c5e884da157cdadcd497bcda7",run_id:52076781155,job_id:161023910363,attempt:1};
  for(const[k,v]of Object.entries(acceptedExecution))same(acceptedA0.execution[k],v,"Frozen genuine A0 execution "+k);
  require(acceptedA0.execution.workflow_name==="Retry A0 core two full7 endpoints from six companion R95"&&acceptedA0.execution.job_name==="a0_core14_retry_r95","Accepted A0 workflow identity");
  for(const k of["root_admission_record","independent_review_record","carrier_binding_record","object_record"])pin(acceptedA0[k]);
  require(pin(acceptedA0.root_admission_record).computed_git_blob!==pin(acceptedA0.independent_review_record).computed_git_blob,"Separate Root and independent A0 reviews");
  pinned(acceptedA0.controller_record,scope.accepted_a0_requirement.controller_record,"Admitted A0 controller");
  pinned(acceptedA0.scope_record,scope.accepted_a0_requirement.scope_record,"Admitted A0 scope");
  pinned(acceptedA0.object_record,{bytes:475112,computed_git_blob:"c39965095ea8ae2d23a413fa960f2285d74f17a1",sha256:"4abc0a3ff779287e12cf4300ea4cf95e4957875998060fb810f09c473861104b"},"Known genuine A0 object");
  require(obj(e.accepted_a0_original_acceptance),"Missing complete original accepted A0 receipt");
  pinned(e.accepted_a0_original_acceptance.record,{bytes:72454,computed_git_blob:"750b9db9882448542a5a35214402720b61f609dc",sha256:"e816ecae06967986cd5ab1ff7b3fa34bea9f34db080218ac3fa91a69edabfdaa"},"Exact genuine actual346 acceptance");
  const originalA0=hashText(e.accepted_a0_original_acceptance.body,e.accepted_a0_original_acceptance.record,"original admitted A0 receipt").value;
  require(originalA0.schema===scope.accepted_a0_requirement.native_acceptance_schema&&originalA0.status===scope.accepted_a0_requirement.native_acceptance_status,"Literal accepted A0 schema/status");
  for(const[k,v]of Object.entries(acceptedExecution))same(originalA0[k],v,"Original accepted A0 execution "+k);
  require(originalA0.fresh_module_count===1&&originalA0.fresh_full_endpoint_count===2&&originalA0.fresh_explicit_arguments===14&&originalA0.final_context_objects===26&&originalA0.final_context_files===63,"Accepted A0 full14 context");
  const originalA0Module=originalA0.fresh_modules[core.module];
  same(originalA0Module.full_statements,core.full_statements,"Complete accepted A0 full7+7 retained");
  pinned(originalA0Module.object,acceptedA0.object_record,"Accepted A0 original object");
  const acceptedA0Raw={"a0-core14-acceptance.json":{"bytes":72454,"computed_git_blob":"750b9db9882448542a5a35214402720b61f609dc","sha256":"e816ecae06967986cd5ab1ff7b3fa34bea9f34db080218ac3fa91a69edabfdaa"},"a0-core14-parent-validation.json":{"bytes":40530,"computed_git_blob":"0eacd7d6ee6fd44056ed0180432b6d96aaa54497","sha256":"3476d28d053392b2c46ad4405f29000d5ff50375a887b6046b13b6af24ff717f"},"attempt-result.json":{"bytes":8966,"computed_git_blob":"441f267edf6f01a30efa2b0e7e0f9f0c1c95a783","sha256":"3aaaafc55846c07f6f0bb215142acc2be7e260f84e4e984ddae37872cae808e2"},"compiler-after-native.json":{"bytes":3100,"computed_git_blob":"62a53c93f4400adfef334f063058672e56d38493","sha256":"fbbd51f9d741086dfb2fee30fcfe70a981284d41a9d882e4380b5c18bb72267f"},"compiler-before-native.json":{"bytes":3097,"computed_git_blob":"23db6528d773560e921d8b66d2f8950ac6a7d8af","sha256":"87fb012999a4253023836290c33bc1783728be573521ecc7cf5305a8b25bfd16"},"stage-inputs/01-compile.json":{"bytes":27861,"computed_git_blob":"bdd0630d2ba6e4007933aff799a9da35febe165a","sha256":"2a11cafdcb3d71cbdefc45e1e3655b4a9ac11074572c266648588ac6b7485151"},"stage-inputs/02-replay.json":{"bytes":28289,"computed_git_blob":"381525b7b277a2119f90711530144113dcce8c40","sha256":"54cb814336c45344d15ccdb10d7f022717b7083247e7c01a8935dbafa8c56b7d"},"stage-inputs/03-audit.json":{"bytes":28286,"computed_git_blob":"5cec7b2650c1eea0d4a6cf827c502bd421ab6124","sha256":"3fc6ea49fb42d67369a00e15f1524e8ba01bad06c2a67bd81fc6bc7454b208cb"},"stage-results/01-compile.json":{"bytes":58362,"computed_git_blob":"bc5b6533d0a650138250d82e4e31a2c607951dc2","sha256":"84230ac9a8c85cf2bb0f5a86be39fcd699cbd569dbeceba9249cb4bc4109a23e"},"stage-results/02-replay.json":{"bytes":58084,"computed_git_blob":"aa3d7c43d5f10bf68cbfd0c117d9f1e28143a95b","sha256":"80493e1f8261809558737dd78d01486012e1842486a354820c2c8d83a0dde50c"},"stage-results/03-audit.json":{"bytes":58614,"computed_git_blob":"7ca3a7e9dd7087e2ab6f49edb7cc8bd54302108e","sha256":"2ae2d045fed3c8a428d418908d57beebf9998ca5cb9609fea3486f86f467a2fc"},"stages/01-compile/process-result.json":{"bytes":2506,"computed_git_blob":"aae5ead50d2058fd26c0f09972b494564d738fdb","sha256":"76616b9f691c0483eb5ca5b881ac0c40621b9c2fd0f83b2d388068c509fb4315"},"stages/01-compile/started.json":{"bytes":1478,"computed_git_blob":"94f39b7d9d4e2a0c8992fd39b216de569ba6e2d8","sha256":"76e2ab8e5cced6af4b828f27232ba53f0c9c21ca8038ddb01128f022a0a57c28"},"stages/01-compile/stderr.bin":{"bytes":0,"computed_git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"stages/01-compile/stdout.bin":{"bytes":233,"computed_git_blob":"fe2e72bdd134138acd9d500a9312aa11a4981f3e","sha256":"62d4afadcdd816e571e63519ab94823e5bdbb5e574516d74669a67a670ae1d91"},"stages/02-replay/process-result.json":{"bytes":2283,"computed_git_blob":"27305363c8e297304817155f837a9ee91cbfc857","sha256":"a10612820c3e1885adce5262c54e990ce611eb5c857b9190897f5e4a2cc907ca"},"stages/02-replay/started.json":{"bytes":1258,"computed_git_blob":"9875f8b0026c2526529fb405fd8b7d9a71fdd918","sha256":"b351df61a81d31b65272df4f92cf4d1e7066af56d9b2747db3d24d4af28000b1"},"stages/02-replay/stderr.bin":{"bytes":0,"computed_git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"stages/02-replay/stdout.bin":{"bytes":62,"computed_git_blob":"5dbf70343d2dbf260c051f7059267ec56cc781d9","sha256":"66f13a0964a12f827a88f0c80b29a210feae19b94d26674724da76f0ace6cab6"},"stages/03-audit/process-result.json":{"bytes":2414,"computed_git_blob":"1be02beecbabdd47e57a1ab8fb5f9c5e0d62d34f","sha256":"b7f6e5bad19d6c57304a008c96d1e40b26b7bbf07932e214e64d15d57a66df40"},"stages/03-audit/started.json":{"bytes":1385,"computed_git_blob":"80c713f4513fe43bd1baae61527e09ddb8cf5cec","sha256":"ec5b04192326b91f3a60979b9321b448a2c0a0948d7362e193784cc63dfa21c3"},"stages/03-audit/stderr.bin":{"bytes":0,"computed_git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"stages/03-audit/stdout.bin":{"bytes":233,"computed_git_blob":"fe2e72bdd134138acd9d500a9312aa11a4981f3e","sha256":"62d4afadcdd816e571e63519ab94823e5bdbb5e574516d74669a67a670ae1d91"},"stages/compiler-after-native/process-result.json":{"bytes":2214,"computed_git_blob":"922d04d4c6bca3d6b7cc350900b53b8973b7e067","sha256":"d1716f0447632c50eaffc055a6a86253dae81dcfa99accb8b965dda50b0be344"},"stages/compiler-after-native/started.json":{"bytes":1187,"computed_git_blob":"1045390e91ddbe1aed6f9a82b582389305c946f3","sha256":"bf66bf12e0f09220375908a65a8b5cfeade4daa5d5004929ffeda650ab548493"},"stages/compiler-after-native/stderr.bin":{"bytes":0,"computed_git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"stages/compiler-after-native/stdout.bin":{"bytes":78,"computed_git_blob":"507e58dc270fb40a999f3a0a9f2245cc58f7fa19","sha256":"5362a246ce2545424db10a77de8fd4694f4cf8b0170dfd43fa727acf7f7f259b"},"stages/compiler-before-native/process-result.json":{"bytes":2210,"computed_git_blob":"36f7afd0b744c52205bf37a61c03fb1956a5e8b9","sha256":"ed592430790215fdac29529a5886cb5af0397a6cf9d6002d7aa78476662b7a7f"},"stages/compiler-before-native/started.json":{"bytes":1184,"computed_git_blob":"b2ad8634a1fc7fe2cae9dc8a7c22e119f531d85c","sha256":"c2db2cca2dd35ee0728b12c25060094b49ccb12617fef322cc1924e076e1e4b8"},"stages/compiler-before-native/stderr.bin":{"bytes":0,"computed_git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"stages/compiler-before-native/stdout.bin":{"bytes":78,"computed_git_blob":"507e58dc270fb40a999f3a0a9f2245cc58f7fa19","sha256":"5362a246ce2545424db10a77de8fd4694f4cf8b0170dfd43fa727acf7f7f259b"}};
  keys(acceptedA0Raw,scope.accepted_a0_requirement.raw_members,"Exact inherited native31 set");
  for(const[name,r]of Object.entries(acceptedA0Raw))pinned(acceptedA0.evidence_members["native/"+name].record,r,"Known genuine A0 original "+name);
  const acceptedA0Carrier=acceptedA0.carrier;
  require(obj(acceptedA0Carrier)&&Number.isSafeInteger(acceptedA0Carrier.artifact_id)&&acceptedA0Carrier.artifact_id>0&&obj(acceptedA0Carrier.archive_record)&&Number.isSafeInteger(acceptedA0Carrier.archive_record.bytes)&&acceptedA0Carrier.archive_record.bytes>0&&/^[0-9a-f]{64}$/.test(acceptedA0Carrier.archive_record.sha256),"Bound genuine A0 carrier");
  pass("Previously admitted actual346 full14 retained through exact original receipt and external Root/peer authority");

  keys(binding,Object.keys(root),"Only original component binding fields");
  for (const k of Object.keys(root)) if (!["input_root","runtime_root","whole_current_carrier_custody"].includes(k))
    same(binding[k],root[k],"Only actual materialization path substitution: "+k);
  require(binding.input_root === e.runner_temp+"/"+scope.paths.input_directory &&
    binding.runtime_root === e.runner_temp+"/"+scope.paths.runtime_directory &&
    binding.whole_current_carrier_custody === root.whole_compact_carrier_custody,"Effective materialization binding");
  safeAbs(binding.whole_current_carrier_custody,"whole compact path");
  require(binding.whole_current_carrier_custody.startsWith(e.runner_temp+"/"),"Compact outside actual runner storage");
  const compact = root.compact_parent;
  require(obj(compact) && compact.status === "ROOT_AUTHENTICATED_COMPACT25_CUSTODY" &&
    Number.isSafeInteger(compact.artifact_id) && compact.artifact_id > 0 &&
    Number.isSafeInteger(compact.run_id) && compact.run_id > 0 &&
    Number.isSafeInteger(compact.job_id) && compact.job_id > 0 && compact.attempt === 1,"Unbound compact authority");
  for (const k of ["source_commit","base_commit","root_custody_review"]) require(hex40(compact[k]),"Compact "+k);
  pin(compact.primary_binding_record);
  if (compact.selection_record !== null) pin(compact.selection_record);
  for (const r of [compact.archive_record,compact.primary_archive_record])
    require(obj(r) && Number.isSafeInteger(r.bytes) && r.bytes > 0 && /^[0-9a-f]{64}$/.test(r.sha256),"Compact/full archive pin");
  require(Number.isSafeInteger(compact.selected_files) && compact.selected_files > 0 && compact.selected_files < scope.preparation_limits.selected_file_limit &&
    Number.isSafeInteger(compact.archive_files) && Number.isSafeInteger(compact.primary_artifact_id) &&
    compact.archive_files === compact.selected_files+1 && compact.artifact_id !== root.parent.artifact_id &&
    compact.source_commit !== e.source_commit && compact.primary_artifact_id > 0 &&
    compact.primary_artifact_id !== compact.artifact_id &&
    compact.selection_identity_mode === scope.compact_producer.selection_identity_resolution &&
    compact.source_compiles_claimed === 0 && compact.new_mathematical_credit === 0 &&
    compact.interoperability_success_required === false,"Compact source/count/credit boundary");
  pass("Mandatory external host/execution provenance and both actual component bindings");
  const names = ["compiler-before-native","01-compile","02-replay","03-audit","compiler-after-native"];
  const expectedSuccess = ["next18-parent26-validation.json"];
  for (const n of names) {
    for (const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"]) expectedSuccess.push("stages/"+n+"/"+tail);
    if (n.startsWith("compiler-")) expectedSuccess.push(n+".json");
    else expectedSuccess.push("stage-inputs/"+n+".json","stage-results/"+n+".json");
  }
  expectedSuccess.push("next18-acceptance.json","attempt-result.json");
  require(obj(input.raw_files) && obj(e.raw_file_records), "Missing actual original file map");
  keys(input.raw_files,Object.keys(e.raw_file_records),"Original file map/external decoder equality");
  const raw = {}, values = {}, analyses = {};
  for (const [name, item] of Object.entries(input.raw_files)) {
    require(expectedSuccess.includes(name), "Unexpected component raw member: "+name);
    require(obj(item),"Missing original file wrapper");
    pinned(item.record,e.raw_file_records[name],name+" external decoded pin");
    const p=pin(item.record), max=name.endsWith(".bin")?16777216:8388608;
    require(p.bytes <= max,name+" byte limit");
    let bytes;
    if (own(item,"base64")) {
      require(!own(item,"parts"),"Ambiguous original transport");
      bytes=U.decodeCanonicalBase64(item.base64);
    } else {
      require(Array.isArray(item.parts) && item.parts.length <= 512,"Missing bounded canonical original parts");
      require(p.bytes===0 ? item.parts.length===0 : item.parts.length>0,"Empty original part convention");
      bytes=new Uint8Array(p.bytes); let offset=0;
      for (const part of item.parts) {
        require(part.offset===offset,"Original part offset/gap");
        const piece=U.decodeCanonicalBase64(part.base64);
        U.assertIdentity(U.rawIdentity(piece),pin(part.record),"Original part");
        require(piece.length>0 && piece.length<=32768 && offset+piece.length<=p.bytes,"Original part bounds");
        bytes.set(piece,offset); offset+=piece.length;
      }
      require(offset===p.bytes,"Incomplete original parts");
    }
    U.assertIdentity(U.rawIdentity(bytes),p,name+" exact original bytes");
    raw[name]=bytes;
    if (name.endsWith(".json")) {
      const a=U.parseLosslessJSON(U.utf8Decode(bytes)); analyses[name]=a;
      values[name]=a.value;
    }
  }
  const missingSuccess=expectedSuccess.filter(n=>!own(raw,n));
  require(Object.keys(raw).length<=31,"A0 native raw file bound");
  if (e.terminal_outcome==="SUCCESS") require(missingSuccess.length===0,"Successful output lacks exact31 raw originals: "+missingSuccess.join(","));
  pass("Authenticated whole raw bytes; decimal and large-integer tokens parsed losslessly");
  const needJSON = name => { require(own(values,name),"Missing raw JSON: "+name); return values[name]; };
  const rawPin = name => { require(own(raw,name),"Missing raw bytes: "+name); return U.rawIdentity(raw[name]); };
  const sameExecution = (r,label) => { for (const k of execution) same(r[k],e[k],label+" "+k); };
  const cwd=e.runner_temp+"/"+scope.work_directory+"/context";
  const runtime=binding.runtime_root, lean=runtime+"/"+scope.runtime.lean_relative_path, checker=runtime+"/"+scope.runtime.checker_relative_path;
  const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
  const commands={
    "compiler-before-native":[lean,"--version"], "compiler-after-native":[lean,"--version"],
    "01-compile":[lean,...flags,"--root="+cwd,"-o",row.context_object,row.context_source],
    "02-replay":[checker,"-v",module],
    "03-audit":[lean,...flags,"--root="+cwd,row.context_audit]
  };
  let environment=null,affinity=null;
  function checkProcess(name, requirePass) {
    const prefix="stages/"+name+"/",start=needJSON(prefix+"started.json"),p=needJSON(prefix+"process-result.json");
    require(start.schema==="p196-original18-owned-stage-start-v1" && start.status==="STARTED" &&
      p.schema==="p196-original18-owned-stage-result-v1","Process schema "+name);
    keys(start,["schema","status","name","command","cwd","environment","timeout_seconds","overall_remaining_seconds","cpu_remaining_seconds","cpu_affinity","virtual_memory_bytes","default_stack_unchanged","source_commit","raw_stdout","raw_stderr"],"Exact process-start fields");
    keys(p,[...Object.keys(start),"returncode","timed_out","interrupted_signal","stream_limit_exceeded","raw_streams_complete","residual_group_after_leader_exit","cleanup_error","failure","warning_seen","stdout","stderr","elapsed_seconds","aggregate_wall_seconds"],"Exact process-result fields");
    require(start.raw_stdout==="stdout.bin" && start.raw_stderr==="stderr.bin","Exact stream names");
    for (const k of Object.keys(start)) if (!["schema","status"].includes(k)) same(p[k],start[k],name+" original start/result "+k);
    require(start.name===name && start.cwd===cwd && start.source_commit===e.source_commit,"Process identity "+name);
    same(start.command,commands[name],"Exact command "+name);
    const env=start.environment;
    require(obj(env) && env.LEAN_PATH===cwd && env.LEAN_SYSROOT===runtime+"/runtime/toolchain" &&
      env.PATH===runtime+"/runtime/toolchain/bin:"+e.os_defpath && env.LC_ALL==="C" &&
      env.LEAN_NUM_THREADS==="1" && env.KERNEL_REPLAY_JOBS==="1" && env.KERNEL_REPLAY_BATCH_SIZE==="1" &&
      env.TMPDIR===e.runner_temp,"Exact native environment "+name);
    keys(env,["LEAN_PATH","LEAN_SYSROOT","PATH","LC_ALL","LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE","TMPDIR",...(own(env,"RUNNER_TRACKING_ID")?["RUNNER_TRACKING_ID"]:[])],"Environment fields");
    if (environment===null) environment=env; else same(env,environment,"Unchanged environment");
    require(Array.isArray(start.cpu_affinity) && start.cpu_affinity.length===1 &&
      Number.isSafeInteger(start.cpu_affinity[0]) && start.cpu_affinity[0]>=0 &&
      start.virtual_memory_bytes===8589934592 && start.default_stack_unchanged===true,"Finite resource controls "+name);
    if (affinity===null) affinity=start.cpu_affinity; else same(start.cpu_affinity,affinity,"One unchanged CPU");
    between(start.overall_remaining_seconds,0,availableGroupWall,"prior-inclusive cumulative wall remaining",true);
    between(start.cpu_remaining_seconds,1,availableGroupCPU,"prior-inclusive cumulative CPU remaining");
    const cap=name.startsWith("compiler-")?30:name==="03-audit"?60:1800;
    require(cmp(start.timeout_seconds,cmp(start.overall_remaining_seconds,cap)<0?start.overall_remaining_seconds:cap)===0,"Exact process timeout min");
    require(cmp(p.elapsed_seconds,0)>=0,"Negative process elapsed");
    require(cmp(p.aggregate_wall_seconds,0)>=0,"Negative aggregate elapsed");
    for (const tail of ["stdout.bin","stderr.bin"]) {
      const k=tail==="stdout.bin"?"stdout":"stderr";
      if (p[k]!==null) { fingerprint(p[k],name+" "+k); pinned(p[k],rawPin(prefix+tail),name+" "+k+" raw join"); }
      else require(!own(raw,prefix+tail),"Null stream record conflicts with original");
    }
    const decodeClean = requirePass || p.status==="PASS";
    const out=decodeClean && own(raw,prefix+"stdout.bin")?U.utf8Decode(raw[prefix+"stdout.bin"]):null;
    const err=decodeClean && own(raw,prefix+"stderr.bin")?U.utf8Decode(raw[prefix+"stderr.bin"]):null;
    if (requirePass || p.status==="PASS") {
      require(p.status==="PASS" && p.returncode===0 && p.timed_out===false && p.interrupted_signal===null &&
        p.stream_limit_exceeded===false && p.raw_streams_complete===true &&
        p.residual_group_after_leader_exit===false && p.cleanup_error===null && p.failure===null &&
        p.warning_seen===false && out!==null && err!==null,"Clean successful process "+name);
      require(!/\bwarning\s*:|declaration uses ['"]sorry/im.test(out+"\n"+err),"Raw warning "+name);
    } else require(p.status==="FAILED","Unknown failed process status");
    pass("Actual process/command/streams/resources "+name);
    return p;
  }
  function printed(name) {
    const text=U.utf8Decode(raw["stages/"+name+"/stdout.bin"])+"\n"+U.utf8Decode(raw["stages/"+name+"/stderr.bin"]);
    const out={};
    for (const m of text.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)) {
      require(!own(out,m[1]),"Duplicate axiom endpoint");out[m[1]]=m[2].split(",").map(x=>x.trim()).filter(Boolean).sort();
    }
    for (const m of text.matchAll(/'([^']+)' does not depend on any axioms/g)) {
      require(!own(out,m[1]),"Duplicate axiom-free endpoint");out[m[1]]=[];
    }
    keys(out,row.endpoints,"Exactly two qualified A0 axiom names");
    for (const list of Object.values(out)) require(list.every(x=>scope.allowed_axioms.includes(x)),"Disallowed axiom");
    return out;
  }

  const stageNames=["01-compile","02-replay","03-audit"];
  const attempted=stageNames.filter(n=>own(values,"stage-results/"+n+".json"));
  same(attempted,stageNames.slice(0,attempted.length),"Only the actual contiguous native prefix");
  const attempt=needJSON("attempt-result.json");
  require(attempt.schema==="p196-a0-next18-attempt-v1","Attempt schema");
  sameExecution(attempt,"Attempt execution");
  checkPriorReceipt(attempt,"Attempt");
  if (own(values,"next18-acceptance.json"))
    checkPriorReceipt(needJSON("next18-acceptance.json"),"Acceptance");
  require(attempt.retained_prefix_native_runs===0 && attempt.provider_requests_by_component===0 &&
    attempt.canonical_ledger_written===false && attempt.partial_object_presence_is_not_acceptance===true &&
    Array.isArray(attempt.completed_stage_records) && Array.isArray(attempt.raw_export_errors),"Attempt zero-credit/custody fields");
  require(attempt.completed_stage_records.length===attempted.length,"Attempt/raw stage count");
  const observedProcesses={},observedCompilers={},stages={},stageInputs={};
  for (const name of names) {
    const prefix="stages/"+name+"/";
    if (own(values,prefix+"process-result.json")) {
      observedProcesses[name]=checkProcess(name,e.terminal_outcome==="SUCCESS");
    } else if (e.terminal_outcome==="SUCCESS") require(false,"Missing success process: "+name);
  }
  for (const phase of ["before-native","after-native"]) {
    const name="compiler-"+phase, path=name+".json";
    if (!own(values,path)) continue;
    const c=values[path],p=observedProcesses[name];
    require(p && p.status==="PASS" && c.schema==="p196-original18-exact-compiler-observation-v1" &&
      c.status==="EXACT_VERSION_PASSED" && c.phase===phase &&
      c.version===scope.runtime.expected_version && c.stderr_used_for_version===false,"Compiler observation "+phase);
    same(c.command,commands[name],"Compiler command");
    same(c.process,p,"Compiler original process");
    require(U.utf8Decode(raw["stages/"+name+"/stdout.bin"]).trim()===scope.runtime.expected_version,"Strict stdout version");
    fingerprint(c.lean_identity,"compiler executable");
    require(c.lean_identity.sha256===scope.runtime.lean_sha256,"Exact R95 Lean executable");
    observedCompilers[phase]=c;
  }
  for (const [i,name] of attempted.entries()) {
    const r=needJSON("stage-results/"+name+".json"),si=needJSON("stage-inputs/"+name+".json");
    const kind=["compile","replay","audit"][i],p=observedProcesses[name];
    require(r.schema==="p196-original18-native-stage-v1" && r.module===module &&
      r.kind===kind && r.classification==="NEW_SOURCE" && ["PASS","FAILED"].includes(r.status),"Native stage identity");
    require(r.canonical_replay_key===null && r.ledger_written===false && r.trace_synthesized===false &&
      r.mathematical_endpoint_credit===null,"No canonical ledger/key or fabricated stage credit");
    same(r.command,commands[name],"Native exact command");
    require(si.module===module && si.classification==="NEW_SOURCE" &&
      si.full_interface_count===(kind==="audit"?2:null) && si.new_mathematical_credit===null,"Stage input/full interface count");
    same(si.context_before,r.context_before,"Original stage input/before epoch");
    same(si.direct_dependency_objects,r.direct_dependency_objects,"Original direct dependency epoch");
    keys(r.direct_dependency_objects,row.imports,"Only accepted A0 direct dependency");
    same(si.source,r.context_before[row.context_source],"Stage source fingerprint");
    pinned(si.source,row.source,"Exact A0 source");
    pinned(r.context_before[row.context_audit],row.audit,"Exact full audit");
    same(r.direct_dependency_objects[row.imports[0]],r.context_before[row.imports[0].replace(/\./g,"/")+".olean"],"Same accepted A0 object");
    if (r.process!==null) { require(p,"Embedded process lacks separate original"); same(r.process,p,"Exact embedded/process original"); }
    if (r.status==="PASS") {
      require(p && p.status==="PASS" && r.process!==null && r.context_after!==null && r.error===null,"Clean native pass");
      if (kind!=="replay") same(r.observed_axioms,printed(name),"Raw source/audit qualified axiom map");
      else require(r.observed_axioms===null,"Replay does not invent axiom print map");
    } else {
      require(r.error!==null,"Failed stage lacks actual error");
      require(i===attempted.length-1,"A failed native stage has later native execution");
      // A throwing process legitimately leaves both fields null. Preserve actual bytes as-is.
    }
    const reference=attempt.completed_stage_records[i];
    require(reference.name===name && reference.module===module && reference.kind===kind &&
      reference.classification==="NEW_SOURCE" && reference.status===r.status,"Attempt/stage reference");
    pinned(reference.record,rawPin("stage-results/"+name+".json"),"Attempt/raw stage receipt");
    stages[name]=r; stageInputs[name]=si;
  }
  pass("Exact attempted prefix, full-interface counts, qualified source/audit prints and zero-ledger fields");
  if (attempted.length) require(observedCompilers["before-native"],"Native prefix lacks strict before-native compiler record");
  if (observedCompilers["after-native"]) require(attempted.length===3 && Object.values(stages).every(r=>r.status==="PASS"),"After-native compiler without full passing native triple");
  let previousAggregate=null;
  for (const name of names) if (observedProcesses[name]) {
    const value=observedProcesses[name].aggregate_wall_seconds;
    if (previousAggregate!==null) require(cmp(value,previousAggregate)>=0,"Nonmonotone original process sequence");
    previousAggregate=value;
  }
  const haveParent=own(values,"next18-parent26-validation.json");
  let parent=null,baseEpoch=null,finalEpoch=null,objectPin=null;
  if(haveParent){
    parent=values["next18-parent26-validation.json"];
    require(parent.schema==="p196-next18-parent26-validation-v1"&&parent.status==="EXACT26_PARENT_OBJECTS_AND_FULL63_CONTEXT_RESTORED","Parent26 validation");
    same(parent.base_native_parent,root.parent,"Exact historical base25 authority");
    same(parent.accepted_a0_parent,acceptedA0,"Exact independently bound admitted A0 parent");
    same(parent.compact_carrier,compact,"Exact actual retained compact authority");
    require(parent.retained_objects===26&&parent.retained_context_files===63&&parent.new_source_audit_files===2&&parent.new_source_compilations===0&&parent.accepted_object_recompilations===0&&parent.accepted_object_replays===0&&parent.runtime_provider_requests===0&&parent.provider_requests_by_component===0&&parent.canonical_ledger_written===false&&parent.trace_synthesized===false,"Parent26 restore scope and zero native reruns");
    same(parent.whole_genuine_ledger,scope.parent_contract.genuine_current295_ledger,"Whole genuine ledger identity");
    fingerprint(parent.whole_compact_record,"Whole compact",scope.preparation_limits.archive_cap_bytes);
    require(parent.whole_compact_record.bytes===compact.archive_record.bytes&&parent.whole_compact_record.sha256===compact.archive_record.sha256,"Whole compact byte identity");
    const base25=parent.base_parent_context_epoch;
    keys(base25,Object.keys(scope.parent_context),"Exactly restored base60 paths");
    for(const[path,expected]of Object.entries(scope.parent_context)){fingerprint(base25[path],path);pinned(base25[path],expected,"Restored base25 bytes "+path);}
    baseEpoch=parent.parent_context_epoch;
    keys(baseEpoch,Object.keys(originalA0.final_context_records),"Exactly admitted and restored63 parent paths");
    require(Object.keys(baseEpoch).length===63,"Full parent26/63");
    for(const[path,old]of Object.entries(originalA0.final_context_records)){fingerprint(baseEpoch[path],path);pinned(baseEpoch[path],old,"Admitted A0 final bytes restored "+path);}
    for(const[path,rec]of Object.entries(base25))same(baseEpoch[path],rec,"Base25 epoch retained within restored26 "+path);
    const modules=[...scope.parent_contract.modules,core.module];
    keys(parent.parent_object_epoch,modules,"Exactly26 restored parent objects");
    for(const m of modules)same(parent.parent_object_epoch[m],baseEpoch[m.replace(/\./g,"/")+".olean"],"Parent module/path epoch "+m);
    const restored=parent.accepted_a0_validation;
    require(restored.schema==="p196-next18-accepted-a0-parent26-validation-v1"&&restored.status==="GENUINE_A0_FULL14_RESTORED_WITHOUT_NATIVE_RERUN","Complete genuine A0 restoration receipt");
    same(restored.execution,acceptedA0.execution,"Restored A0 execution");
    same(restored.carrier,acceptedA0.carrier,"Restored A0 carrier");
    for(const k of["carrier_binding_record","root_admission_record","independent_review_record"])pinned(restored[k],acceptedA0[k],"Restored A0 evidence "+k);
    pinned(restored.original_acceptance_record,e.accepted_a0_original_acceptance.record,"Restored A0 original acceptance");
    keys(restored.original_raw31_records,Object.keys(acceptedA0Raw),"Exact old native31 identity set");
    for(const[name,r]of Object.entries(acceptedA0Raw))pinned(restored.original_raw31_records[name],r,"Restored actual346 raw original "+name);
    same(restored.original_object,originalA0Module.object,"Same complete original A0 object fingerprint");
    same(restored.original_final26_context,originalA0.final_context_records,"Complete original A0 final63 epoch retained losslessly");
    same(restored.new_parent26_context_epoch,baseEpoch,"Separate current parent26 restoration epoch");
    same(restored.installed_object,baseEpoch[core.context_object],"Installed admitted A0 object current epoch");
    pinned(restored.installed_object,acceptedA0.object_record,"Admitted A0 object whole bytes");
    same(restored.full_statements,core.full_statements,"All admitted A0 arguments retained");
    same(restored.observed_axioms,originalA0Module.observed_axioms,"Admitted A0 axiom map retained");
    for(const k of["accepted_source_compiles","accepted_object_replays","accepted_full_audit_reruns","new_mathematical_credit"])require(restored[k]===0,"No repeated A0 native action "+k);
    require(restored.canonical_replay_key===null&&restored.ledger_written===false&&restored.trace_synthesized===false,"No invented A0 key ledger or trace");
    same(restored.whole_genuine_ledger,scope.parent_contract.genuine_current295_ledger,"Restored A0 same genuine ledger");
    pass("Actual restored26/63 includes accepted actual346 full14 and distinct unchanged base25 epoch");
  }
  if (attempted.length) {
    require(baseEpoch,"Native stage without original parent validation");
    const initial=stages["01-compile"].context_before;
    keys(initial,[...Object.keys(baseEpoch),row.context_source,row.context_audit],"Exact initial26/65 context");
    for (const path of Object.keys(baseEpoch)) same(initial[path],baseEpoch[path],"Same restored parent epoch "+path);
    fingerprint(initial[row.context_source],"new source"); fingerprint(initial[row.context_audit],"full audit");
    if (stages["01-compile"].status==="PASS") {
      const after=stages["01-compile"].context_after;
      keys(after,[...Object.keys(initial),row.context_object],"Only one compiled .olean addition");
      for (const path of Object.keys(initial)) same(after[path],initial[path],"Compile preserves prior65 "+path);
      fingerprint(after[row.context_object],"new .olean");
      require(after[row.context_object].bytes>0,"Empty compiled object");
      objectPin=pin(after[row.context_object]); finalEpoch=after;
    }
    for (const name of ["02-replay","03-audit"]) if (stages[name]) {
      require(finalEpoch,"Later native stage lacks passing compilation");
      same(stages[name].context_before,finalEpoch,"Same27/66 epoch before "+name);
      if (stages[name].status==="PASS") same(stages[name].context_after,finalEpoch,"Unchanged whole27/66 epoch "+name);
    }
    if (e.terminal_outcome==="SUCCESS" && stages["03-audit"] && stages["03-audit"].status==="PASS")
      same(stages["01-compile"].observed_axioms,stages["03-audit"].observed_axioms,"Identical source/full audit axiom sets");
    pass("Initial26/65 and genuine compile27/66, unchanged replay/audit object epochs where observed");
  }
  const numericTokens={};
  for (const [name,a] of Object.entries(analyses)) numericTokens[name]={
    record:pin(e.raw_file_records[name]),tokens:a.number_tokens
  };
  const common={
    schema:"p196-a0-next18-original-data-verification-v1",
    scope:"COMPONENT_NATIVE_ORIGINALS_AGAINST_EXTERNAL_HOST_AUTHORITY",
    host_custody_or_archive_authenticated_by_this_verifier:false,
    binary_payloads_acquired_or_authenticated_by_this_verifier:false,
    execution:Object.fromEntries(execution.map(k=>[k,e[k]])),
    host_controller_record:pin(e.host_controller_record),
    host_run_binding_record:pin(e.host_run_binding_record),
    host_source_review:e.host_source_review,host_actual_output_review:e.host_actual_output_review,
    original_log_record:pin(e.original_job_log_record),decoder_record:pin(e.decoder_record),
    raw_file_count:Object.keys(raw).length,raw_records:Object.fromEntries(Object.entries(e.raw_file_records).map(([k,v])=>[k,pin(v)])),
    successful_output_missing_members:missingSuccess,
    attempted_native_stages:attempted,compiler_observations:Object.keys(observedCompilers),
    all_original_number_tokens:numericTokens,
    accepted_a0_history:{execution:acceptedA0.execution,original_acceptance_record:pin(e.accepted_a0_original_acceptance.record),root_admission_record:pin(acceptedA0.root_admission_record),independent_review_record:pin(acceptedA0.independent_review_record)},native_prior_debits:prior,native_group_caps:budget,
    current_native_group_budget_after_prior:{wall_seconds:availableGroupWall,cpu_seconds:availableGroupCPU},
    prior_cpu_debit_is_measurement:false,final_cpu_measurement:null,
    old_proof_suites_executed:0,native_processes_executed_by_verifier:0,
    checks,check_count:checks.length
  };
  if (e.terminal_outcome==="FAILURE") {
    require(attempt.status==="FAILED_NO_FULL_NEXT18_ACCEPTANCE" || attempt.status==="A0_NEXT_ONE_MODULE_TWO_FULL_ENDPOINTS18_ACCEPTED",
      "Unknown actual failure-bound attempt state");
    // A late host/export failure may preserve an earlier successful component receipt.
    // The terminal failure still receives no full gate/native-admission verdict here.
    return {...common,status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION",
      full_component_admission:false,attempt_status:attempt.status,failure:attempt.failure,
      completed_stage_statuses:attempt.completed_stage_records,
      present_fresh_objects:attempt.present_fresh_objects,
      diagnostic_accepted_fresh_modules:attempt.accepted_fresh_modules,
      original_acceptance_present:own(values,"next18-acceptance.json"),
      source_audit_axiom_maps_agree:stages["01-compile"] && stages["03-audit"] ? U.equalLosslessValues(stages["01-compile"].observed_axioms,stages["03-audit"].observed_axioms) : null,
      raw_export_errors:attempt.raw_export_errors,
      no_missing_context_or_stream_reconstructed:true};
  }
  require(haveParent && attempted.length===3 && Object.values(stages).every(r=>r.status==="PASS"),"Incomplete successful native triple");
  keys(observedCompilers,["before-native","after-native"],"Both exact compiler observations");
  const a=needJSON("next18-acceptance.json");
  require(a.schema==="p196-a0-next18-scoped-acceptance-v1" &&
    a.status==="A0_NEXT_ONE_MODULE_TWO_FULL_ENDPOINTS18_ACCEPTED","A0 full scoped acceptance schema/status");
  sameExecution(a,"Acceptance execution");
  same(a.base_native_parent,root.parent,"Acceptance base25 parent");
  same(a.accepted_a0_parent,acceptedA0,"Acceptance admitted A0 parent");
  same(a.accepted_a0_validation,parent.accepted_a0_validation,"Acceptance same complete A0 restoration");
  same(a.compact_carrier,compact,"Acceptance compact");
  const expectedCounts={fresh_module_count:1,fresh_full_endpoint_count:2,fresh_explicit_arguments:18,
    fresh_source_compilations:1,fresh_same_object_replays:1,fresh_full_imported_audits:1,
    retained_parent_objects:26,retained_parent_context_files:63,retained_prefix_recompilations:0,
    retained_prefix_replays:0,retained_prefix_audit_reruns:0,infrastructure_new_mathematical_credit:0,
    final_context_objects:27,final_context_files:66,canonical_ledger_entries_added:0,provider_requests_by_component:0};
  for (const [k,v] of Object.entries(expectedCounts)) require(a[k]===v,"Acceptance exact count "+k);
  require(a.whole_genuine_ledger_unchanged===true && a.canonical_replay_key===null &&
    a.canonical_ledger_written===false && a.trace_synthesized===false &&
    a.historical_full_custody_relocated_or_relabelled===false,"Acceptance ledger/custody qualification");
  same(a.parent_context_epoch,baseEpoch,"Acceptance same parent epoch");
  same(a.final_context_records,finalEpoch,"Acceptance same final66 epoch");
  same(a.whole_compact_preserved,parent.whole_compact_record,"Whole compact same epoch");
  same(a.whole_genuine_current295_ledger,scope.parent_contract.genuine_current295_ledger,"Acceptance whole genuine ledger");
  same(a.compiler_observations,observedCompilers,"Acceptance actual compiler records");
  same(a.current_stage_records,attempt.completed_stage_records,"Acceptance/attempt actual stage references");
  keys(a.fresh_modules,[module],"Exactly one new accepted module");
  const fresh=a.fresh_modules[module];
  require(fresh.status==="STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED" &&
    fresh.canonical_replay_key===null && fresh.ledger_written===false && fresh.trace===null,"Fresh module qualification");
  pinned(fresh.source,row.source,"Fresh exact source");
  same(fresh.object,finalEpoch[row.context_object],"Accepted same compiled/replayed/audited object");
  same(fresh.endpoints,row.endpoints,"Both fully qualified endpoints");
  same(fresh.full_statements,row.full_statements,"Literal complete full9+9 types/calls/argument order");
  same(fresh.observed_axioms,stages["03-audit"].observed_axioms,"Accepted exact axiom map");
  between(a.aggregate_native_wall_seconds,0,availableGroupWall,"Final next18 native wall is below1200",false,true);
  require(attempt.status===a.status && attempt.failure===null &&
    attempt.last_started_stage==="compiler-after-native" && attempt.raw_export_errors.length===0,"Successful final attempt/export");
  same(attempt.accepted_fresh_modules,a.fresh_modules,"Final attempt accepted map");
  keys(attempt.present_fresh_objects,[module],"One observed successful fresh object");
  same(attempt.present_fresh_objects[module],fresh.object,"Same final object in attempt");
  require(cmp(attempt.aggregate_native_wall_seconds,a.aggregate_native_wall_seconds)>=0,"Attempt follows acceptance");
  pass("Actual one-module/full9+9 acceptance, exact final66, no old native or ledger credit");
  return {...common,checks,check_count:checks.length,status:"MATCHED_A0_NEXT18_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION",
    full_component_originals_matched:true,full_host_or_archive_admission:false,
    actual_acceptance_record:rawPin("next18-acceptance.json"),
    accepted_module:module,new_object_record:objectPin,full_endpoints:row.endpoints,
    full_statements:row.full_statements,explicit_arguments:18,native_stages:3,
    compiler_observation_count:2,parent_context_files:63,initial_context_files:65,final_context_files:66,
    parent_objects:26,final_objects:27,canonical_replay_key:null,canonical_ledger_entries_added:0,
    aggregate_native_wall_lexeme:numericLexeme(a.aggregate_native_wall_seconds)};
}
