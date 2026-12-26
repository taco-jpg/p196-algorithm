"use strict";
function verifyNative2Original255(input) {
  const U = new Function(input.utility.source + "\nreturn P196RawDataBytes;")();
  const identity = s => U.rawIdentity(U.utf8Encode(s));
  const git = s => identity(s).computed_git_blob;
  const F=input.source_files, B=input.baseline_source_files, T=input.constants;
  const M=input.manifest, C=input.carrier_spec, S=input.original_selection_spec;
  const checks=[], details={};
  function stable(x) { if(Array.isArray(x))return "["+x.map(stable).join(",")+"]";if(x&&typeof x==="object")return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";return JSON.stringify(x); }
  const eq=(a,b)=>stable(a)===stable(b);
  function check(name,value){if(!value)throw Error("FAIL: "+name);checks.push({check:name,status:"PASS"});}
  const count=(s,x)=>s.split(x).length-1;
  function contains(name,s,parts){check(name,parts.every(p=>s.includes(p)));}
  function fn(s,name) {const start=s.indexOf("def "+name+"(");if(start<0)throw Error("Missing "+name);const suffix=s.slice(start+1);const m=suffix.match(/\n(?:def |class |if __name__)/);return s.slice(start,m?start+1+m.index:s.length).trim();}
  function arity(header) {
    let p=header.match(/^(?:theorem\s+[A-Za-z0-9_]+|example)/)[0].length,total=0;
    while(p<header.length){const ch=header[p];if(ch===":")break;if(!"({[".includes(ch)){p++;continue;}
      const close={"(":")","{":"}","[":"]"}[ch];let depth=1,j=p+1;
      for(;j<header.length&&depth;j++){if(header[j]===ch)depth++;if(header[j]===close)depth--;}
      if(depth)throw Error("Incomplete binder");const b=header.slice(p+1,j-1).match(/^([A-Za-z_][A-Za-z0-9_]*(?:\s+[A-Za-z_][A-Za-z0-9_]*)*)\s*:/);
      if(!b)throw Error("Unrecognized binder");total+=b[1].trim().split(/\s+/).length;p=j;
    }return total;
  }
  const core=F["restore_inputs.py"], collector=F["collect_evidence.py"], fetch=F["fetch_original255.py"], workflow=F["workflow.yml"];
  check("Exact23 selected source/data files",Object.keys(F).length===23);
  check("Exact utility pin",git(input.utility.source)==="61094a018a439ca09337395e61977ffd1612c009");
  for(const [name,source] of Object.entries(F))check("Exact selected UTF8 identity: "+name,eq(identity(source),input.source_identities[name]));
  const inv=input.inverse;
  check("Complete inverse covers every selected path",eq(inv.files.map(x=>x.path).sort(),Object.keys(F).sort()));
  let stageCount=0,unchanged=0,created=0,changed=0;
  for(const pair of inv.files){
    check("Whole before/after bodies: "+pair.path,pair.before===(B[pair.path]||"")&&pair.after===F[pair.path]&&eq(identity(pair.before),pair.before_identity)&&eq(identity(pair.after),pair.after_identity));
    let state=pair.before;
    for(const st of pair.stages){
      if(!eq(identity(state),st.before_identity)||state.slice(st.position_utf16,st.position_utf16+st.remove.length)!==st.remove)throw Error("Forward stage mismatch "+pair.path);
      state=state.slice(0,st.position_utf16)+st.insert+state.slice(st.position_utf16+st.remove.length);
      if(!eq(identity(state),st.after_identity))throw Error("Forward hash "+pair.path);
      stageCount++;
    }
    if(state!==pair.after)throw Error("Forward endpoint "+pair.path);
    for(const st of [...pair.stages].reverse()){
      if(state.slice(st.position_utf16,st.position_utf16+st.insert.length)!==st.insert)throw Error("Reverse stage "+pair.path);
      state=state.slice(0,st.position_utf16)+st.remove+state.slice(st.position_utf16+st.insert.length);
    }
    check("Full forward/inverse: "+pair.path,state===pair.before);
    if(pair.before===pair.after)unchanged++;else if(pair.before==="")created++;else changed++;
  }
  check("Exact50 stages and15 retained/four changed/four new files",stageCount===50&&unchanged===15&&created===4&&changed===4&&eq(inv.counts,{files:23,byte_exact:15,changed:4,new:4,stages:50,positions:50}));
  details.inverse=inv.counts;
  for(const name of ["foundation_authority.py","fetch_foundation_parent.py","foundation-parent-spec.json","native2_inputs.py","target_constants.py","preflight.py","run_imported_audits.py","check.py","Registry.json","original251-provider.json","original251-collector-summary.json"])
    check("Immutable historical/front-end file: "+name,F[name]===B[name]);
  check("Selected historical authority and selector pins",git(F["foundation_authority.py"])==="488fbe8c5ed4a1831020ec8e09a28f41da65ce63"&&git(F["fetch_foundation_parent.py"])==="a8cf1efee2fabad79dce4d0be3c103df2d1b275d"&&git(F["foundation-parent-spec.json"])==="ea398f4d04597ef5f7d9abfe214d4170cb9e4bfb");
  for(const name of ["install_exact","module_key","fingerprint_modules","installed_file_fingerprint","protect_sources","compare_protected","validate_current_canonical","validate_full_imported"])
    check("Unchanged installation/native/stat guard: "+name,fn(core,name)===fn(B["restore_inputs.py"],name));
  const constantMatch=F["target_constants.py"].match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/);
  check("Constants decode exactly",constantMatch&&eq(JSON.parse(constantMatch[1]),T));
  check("Scope2 new/one old/six full51",T.APPLICATION_MODULES.length===2&&T.APPLICATION_ACCEPTED_MODULES.length===1&&T.APPLICATION_AUDITS.length===6&&eq(T.APPLICATION_AUDITS.map(e=>T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]),[8,8,8,8,10,9]));
  check("Frozen Foundation source/key",T.FOUNDATION_SOURCE.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&T.FOUNDATION_KEY==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7");
  check("Genuine ledger stays10148 with known absent Foundation",T.ORIGINAL239_LEDGER.bytes===10148&&T.ORIGINAL239_LEDGER.computed_git_blob==="f96ff5093e88ba8a05c919b83bb1702bd4e8c43c"&&T.FOUNDATION_KNOWN_ABSENT_FROM_PARENT_LEDGER===true);
  check("Exact seven retained/fourteen fresh products",T.APPLICATION_RETAINED_PRODUCT_PATHS.length===7&&T.APPLICATION_FRESH_PRODUCT_PATHS.length===14);
  const packet=T.APPLICATION_PACKET+"/";
  for(const row of T.APPLICATION_SOURCE_INPUTS){
    const name=row.path.slice(packet.length),source=F[name];
    check("Unchanged mathematical source: "+row.module,source===B[name]&&git(source)===row.git_blob&&identity(source).bytes===row.bytes);
    for(const e of T.APPLICATION_ENDPOINTS[row.module]){
      const header=T.APPLICATION_PUBLIC_TYPES[e];
      check("Full source declaration and explicit arity: "+e,count(source,header+" := by")===1&&arity(header)===T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]&&typeof T.APPLICATION_RESULT_TYPES[e]==="string"&&T.APPLICATION_RESULT_TYPES[e].length>0);
    }
  }
  for(const row of T.APPLICATION_IMPORTED_AUDIT_INPUTS){
    const name=row.path.slice(packet.length),source=F[name];
    check("Unchanged full imported audit: "+row.module,source===B[name]&&git(source)===row.git_blob&&identity(source).bytes===row.bytes);
    row.endpoints.forEach((e,i)=>check("Full imported boundary: "+e,count(source,row.full_example_headers[i]+" := by")===1&&arity(row.full_example_headers[i])===T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]));
  }

  const helpers=JSON.parse(core.match(/HELPER_BLOBS = (\{[\s\S]*?\})\nINPUTS_BLOB/)[1]);
  const workflowPins=JSON.parse(workflow.match(/          pins = (\{[\s\S]*?\})\n          for name/)[1]);
  check("Exact15 helper bindings plus CORE and Registry",Object.keys(helpers).length===15&&Object.keys(workflowPins).length===17);
  for(const [name,pin]of Object.entries(helpers))check("Current helper pin: "+name,pin===git(F[name])&&M.helper_blobs[name]===pin&&workflowPins[name]===pin);
  check("Exact workflow CORE/registry pins",workflowPins["restore_inputs.py"]===git(core)&&workflowPins["Registry.json"]===git(F["Registry.json"]));
  const baselineManifest=JSON.parse(B["candidate-inputs.json"]);
  const expectedManifest={...baselineManifest,restorer_source_git_blob:git(core),helper_blobs:helpers,
    current_acquisition_carrier:C,compiler_observation_contract:C.compiler_observation};
  check("All54 exact manifest fields from four-field overlay",Object.keys(M).length===54&&eq(M,expectedManifest)&&eq(JSON.parse(F["candidate-inputs.json"]),M));
  check("All future current identities remain NULL",M.base_commit===null&&Object.values(M.current_runtime_authority).every(x=>x===null||x===false)&&Object.values(C.current_runtime).every(x=>x===null||x===false));
  check("Original251 selection specification remains literal",eq(S,JSON.parse(F["foundation-parent-spec.json"]))&&eq(M.original_parent_selection,S));
  check("Current carrier specification exact",eq(JSON.parse(F["original255-carrier-spec.json"]),C)&&fetch.includes('CARRIER_SPEC_BLOB = "'+git(F["original255-carrier-spec.json"])+'"'));
  const provider=JSON.parse(F["original255-provider.json"]), summary=JSON.parse(F["original255-collector-summary.json"]),p=C.parent;
  check("Actual255 provider metadata exact raw identity",git(F["original255-provider.json"])==="b7ca59334081aeaf8755d366d08cf0d2c826c971"&&provider.total_count===1&&provider.artifacts.length===1);
  const pa=provider.artifacts[0];
  check("Actual255 artifact tuple",pa.id===17915427425&&pa.size_in_bytes===1844315770&&pa.digest==="sha256:c754aa0af821d5c1295fbba74c82dd461fee88f052a2b90b51b59909f80ff52e"&&pa.id===p.artifact.id&&pa.name===p.artifact.name&&pa.size_in_bytes===p.artifact.bytes&&pa.digest==="sha256:"+p.artifact.sha256);
  check("Actual255 source/run/job binding",pa.workflow_run.head_sha===p.source_commit&&p.source_commit==="4e3cffb6b62d92540a233c72f9448bc95f1d2385"&&pa.workflow_run.id===p.run_id&&p.run_id===51957155062&&p.job_id===160641962551&&p.run_attempt===1);
  check("Sole current255 endpoint",p.artifact.archive_download_url==="https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17915427425/zip");
  check("Actual255 summary exact raw identity",git(F["original255-collector-summary.json"])==="9d4d782afbea8c7c150a6bce153e4d6cee877135"&&eq(summary.binding,p.binding));
  check("Actual255 complete52/51 inventory and retained251",summary.copied_files===51&&p.expected_payloads===51&&p.expected_total_files===52&&summary.original251_complete_zip_retained===true&&summary.current_parent_acquisitions===1&&summary.current_parent_acquisition_count_known===true&&summary.custody_errors.length===0&&Object.keys(summary.unverified_diagnostic_files).length===0);
  const missing=[...T.APPLICATION_RETAINED_PRODUCT_PATHS,...T.APPLICATION_FRESH_PRODUCT_PATHS,T.LEDGER,...["-acceptance.json","-after.json","-full-imported-audits.json","-intake.json","-verification.json","-verification.log"].map(x=>T.APPLICATION_RUNTIME+x)].sort();
  check("Actual255 missing28 means no installed/new products or acceptance",eq(summary.missing,missing)&&eq(p.expected_missing,missing)&&missing.length===28&&summary.acceptance_claimed===false);
  check("Raw255 binding is pinned without pretending its body was fetched",p.binding.bytes===18304&&p.binding.computed_git_blob==="aa900f367cb69c2121ebe58eecbfaf5e5f6375c1"&&p.binding.sha256==="43dcab4316e3f95a7e8589420ecc9d9b24f1f1c11ecf3bd5cd7b80c596488227"&&input.actual255.raw_binding===null&&input.actual255.raw_archive===null);
  check("Historical251 artifact and route remain exact",eq(C.original251.artifact,S.parent.artifact)&&C.original251.member==="original/original251.zip"&&C.original251.provider_request_count===0&&C.original251.exact_original239_prefix===S.original239_prefix);
  check("Actual original compiler text remains explicitly unknown",input.actual255.raw_compiler_stdout===null&&input.actual255.raw_compiler_stderr===null&&input.actual255.returncode_receipt===null&&input.actual255.compiler_failure_cause_beyond_exact_version_mismatch===null);
  check("Saved original255 log is actual failure only",git(input.actual255.log.source)==="ee6e3dc0f9ab333ef0355de4898a46a4fd99dadf"&&input.actual255.log.source.includes('RuntimeError: Live compiler differs from the accepted4.19.0 authority'));
  const measured=fn(core,"measured_compiler");
  contains("Separate bounded binary compiler capture",measured,['stdout=subprocess.PIPE, stderr=subprocess.PIPE','timeout=30, check=False','except subprocess.TimeoutExpired as error','stdout_raw, stderr_raw = error.stdout or b"", error.stderr or b""','observation["returncode"] = result.returncode']);
  check("Old merged stream is removed only from compiler observation",!measured.includes("stderr=subprocess.STDOUT"));
  const timeline=['f._owned_file_write(tmp, stdout_name, stdout_raw)','f._owned_file_write(tmp, stderr_name, stderr_raw)','"status": "RAW_STREAMS_RETAINED"','require(observation["returncode"] == 0','stdout_raw.decode("utf-8", errors="strict").strip()','require(text == COMPILER_VERSION'];
  check("Both raw streams precede exit/UTF8/exact-version checks",timeline.map(x=>measured.indexOf(x)).every((x,i,a)=>x>=0&&(!i||a[i-1]<x)));
  contains("Failure and success receipts retain explicit phase/return status",measured,['"before-acquisition", "before-installation", "after-native"','"returncode": None','"timed_out": False','"status": "FAILED_CLOSED"','"EXACT_COMPILER_VERSION_PASSED"','raise failure']);
  check("Exact version string and30sec contract retained",T.COMPILER_VERSION===input.strict_version&&C.compiler_observation.timeout_seconds===30&&C.compiler_observation.exact_version_check_unchanged===true);
  const compilerRecord=fn(core,"compiler_observation_record");
  contains("Compiler downstream record independently checks raw bytes and strict result",compilerRecord,['observation["source_commit"] == os.environ["GITHUB_SHA"]','observation["returncode"] == 0','observation["timed_out"] is False','record(stdout_raw)','record(stderr_raw)','stdout_raw.decode("utf-8", errors="strict").strip() == COMPILER_VERSION']);
  check("All three strict observations are live calls once",count(core,'measured_compiler(root, "before-acquisition")')===1&&count(core,'measured_compiler(root, "before-installation")')===1&&count(core,'measured_compiler(root, "after-native")')===1);
  const beforeCompiler=fn(core,"check_compiler_before_acquisition");
  contains("Compiler pre-intake command requires source protection and absent intake paths",beforeCompiler,['current_manifest(root)','protect_sources(root)','require_fresh_products_absent(root)','not archive.exists()','not retained.exists()','not view.exists()','compare_protected(root, protected)']);
  const strict=x=>x.rc===0&&!x.timeout&&x.valid_utf8&&x.stdout.trim()===T.COMPILER_VERSION;
  const compilerCases=[
    ["valid stdout with independent stderr", {rc:0,timeout:false,valid_utf8:true,stdout:T.COMPILER_VERSION+"\n",stderr:"diagnostic on stderr\n"},true],
    ["wrong actual stdout version",{rc:0,timeout:false,valid_utf8:true,stdout:"Lean other",stderr:""},false],
    ["chatter on stdout still rejected",{rc:0,timeout:false,valid_utf8:true,stdout:"chatter\n"+T.COMPILER_VERSION,stderr:""},false],
    ["nonzero exit cannot pass",{rc:1,timeout:false,valid_utf8:true,stdout:T.COMPILER_VERSION,stderr:""},false],
    ["timeout cannot pass",{rc:null,timeout:true,valid_utf8:true,stdout:T.COMPILER_VERSION,stderr:""},false],
    ["invalid UTF8 cannot pass",{rc:0,timeout:false,valid_utf8:false,stdout:T.COMPILER_VERSION,stderr:""},false]
  ];
  for(const[n,x,want]of compilerCases)check("Synthetic strict-predicate fixture, not runtime: "+n,strict(x)===want);
  details.compiler_fixture_scope="Six synthetic predicate checks only; no original255 compiler streams reconstructed and no subprocess run.";

  contains("Current reader pins immutable251 reader and exact carrier spec",fetch,[
    'ORIGINAL251_READER_BLOB = "a8cf1efee2fabad79dce4d0be3c103df2d1b275d"',
    '_loader.loader.exec_module(original251)','CARRIER_RAW = c.regular_bytes(_PACKET, "original255-carrier-spec.json")']);
  check("No old251 network/main invocation",!fetch.includes("original251.main(")&&!fetch.includes("original251._archive_response("));
  check("Only one call of immutable DATA selector",count(fetch,"original251.select_raw_members(")===1);
  const net=fn(fetch,"_archive_response");
  contains("Sole255 network endpoint and no forwarded credentials",net,['CARRIER["parent"]["artifact"]["archive_download_url"]','urllib.request.build_opener(_NoRedirect()).open(','urllib.request.Request(location, headers={"User-Agent": "p196-native2-data-intake"})','error.code != 302','parsed.scheme == "https"','parsed.username is None','parsed.password is None']);
  const main=fn(fetch,"main");
  check("Strict compiler record read precedes the sole endpoint call",main.indexOf("require_preacquisition_compiler(root, tmp)")>=0&&main.indexOf("require_preacquisition_compiler(root, tmp)")<main.indexOf("_archive_response(token)")&&count(main,"_archive_response(token)")===1);
  contains("Download counter saved before contacting endpoint",main,['receipt["archive_endpoint_request_count"] = 1','receipt["current_parent_acquisitions"] = 1','write_receipt(receipt_path, receipt)\n        response = _archive_response(token)','"original251_provider_acquisitions": 0']);
  contains("Exact archive size/SHA and original stream preservation",main,['total <= parent["artifact"]["bytes"]','total == parent["artifact"]["bytes"] and sha.hexdigest() == parent["artifact"]["sha256"]','partial.replace(archive)','COMPLETE_ORIGINAL255_ZIP_AUTHENTICATED','COMPLETE255_RETAINED251_AND_FIFTEEN_RAW_MEMBERS_AUTHENTICATED','time.monotonic() - started <= 300']);
  const binding=fn(fetch,"validate_outer_binding");
  contains("Exact255 binding/all51 files/failure scope",binding,['a._check_known(raw, p["binding"]','a._binding_file_records(binding, "Original255", p["expected_payloads"])','binding["copied_files"] == len(files) == 51','binding["missing"] == p["expected_missing"]','binding["custody_errors"] == []','binding["unverified_diagnostic_files"] == {}','binding["original251_complete_zip_retained"] is True','binding["native_acceptance_claimed_by_collector"] is False']);
  contains("Exact retained251 artifact provenance",binding,['binding["original251_artifact"] == SPEC["parent"]["artifact"]','nested["bytes"] == SPEC["parent"]["artifact"]["bytes"]','nested["sha256"] == SPEC["parent"]["artifact"]["sha256"]','binding["current_parent_acquisition_count_known"] is True']);
  const transport=fn(fetch,"retained_transport");
  contains("Complete outer ZIP path and inventory checks",transport,['info.orig_filename == info.filename','"\\0" not in info.filename','"\\\\" not in info.filename','not info.flag_bits & 1','name not in seen','c._relative(name)','stat.S_IFDIR if info.is_dir() else stat.S_IFREG','parent["expected_total_files"] == 52','not set(members) & directories','set(members) == set(binding["files"]) | {"artifact-bindings.json"}','members[name].file_size == pin["bytes"]']);
  contains("Only retained251 is streamed to an owned O_EXCL path",transport,['nested_name = CARRIER["original251"]["member"]','os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW','with z.open(members[nested_name], "r")','total <= nested_pin["bytes"]','a._identity_pin(nested_identity, "Extracted251")','partial.replace(retained251)']);
  contains("Fresh later revalidation hashes both actual archives",transport,['identity = carrier_archive_identity(archive, check_time)','original251.archive_identity(retained251, check_time)','a._identity_pin(nested_identity, "Live retained251")','c.regular_bytes(tmp, binding_name) == binding_raw']);
  const select=fn(fetch,"select_foundation");
  contains("Historical count fields omitted from new current observation",select,['original_fields = ("archive", "archive_total_files", "archive_declared_uncompressed_bytes"','"original251_selection": {name: prior[name] for name in original_fields}','"current_parent_acquisitions": 1','"original251_provider_acquisitions": 0','"accepted_input_compilations": 0','"accepted_input_replays": 0']);
  const fieldsBlock=select.slice(select.indexOf('original_fields = ('),select.indexOf('\n    return {'));
  check("No legacy acquisition counter copied in current selected data",!fieldsBlock.includes("current_parent_acquisitions")&&!fieldsBlock.includes("old_provider_acquisitions"));
  const acquisition=fn(core,"validate_acquisition");
  contains("Source before installation and after reauthenticates whole chain",acquisition,['g.retained_transport(archive, retained, remaining, materialize=False)','selection["transport"] == transport','selection["original251_selection"] == prior','download["parent"] == CARRIER["parent"]','download["archive"] == transport["archive"]','selection["files"] == authority["records"]','authority["selected_data"]["authority/carrier-binding.json"]']);
  contains("Count semantics require one255 and zero251 requests",acquisition,['download["current_parent_acquisitions"] == 1','download["original251_provider_acquisitions"] == download["old_provider_acquisitions"]','selection["current_parent_acquisitions"] == 1','selection["original251_provider_acquisitions"] == selection["old_original_provider_acquisitions"]']);
  const prep=fn(core,"prepare_restore_admit");
  const orderPrep=['authority = a.authenticate_foundation(root, view)','acquisition = validate_acquisition(tmp, archive, authority)','compiler = measured_compiler(root, "before-installation")','install_exact(root, name, raw)'];
  check("Live raw authority/complete carrier/compiler precede installation",orderPrep.map(x=>prep.indexOf(x)).every((x,i,a)=>x>=0&&(!i||a[i-1]<x)));
  contains("Current installation is still exactly seven products plus raw ledger",prep,['len(install) == 8','len(authority["products"]) == 7','regular_bytes(root, LEDGER) == authority["ledger_raw"]','len(before) == 7','"compiler_observation_record": compiler_capture']);
  contains("After reads fresh raw authority and invokes unchanged native checks",fn(core,"finish_after_and_check"),['authority = a.authenticate_foundation(root, view)','measured_compiler(root, "after-native")','validate_intake(root, tmp, manifest_raw, manifest, authority)','validate_current_canonical(root, tmp, manifest, authority)','validate_full_imported(root, tmp, canonical)','"compiler_observations": compiler_captures']);
  contains("Intake flag cannot replace fresh acquisition validation",fn(core,"validate_intake"),['intake["acquisition"] == validate_acquisition(tmp, archive, authority)','intake["compiler_observation_record"] == compiler_observation_record(root, tmp, "before-installation")']);
  const oldBindings=fn(F["foundation_authority.py"],"validate_bindings");
  check("Historical239 has no synthetic copied_files counter",oldBindings.includes('len(old_files) == old["payload_files"] == 22642')&&!oldBindings.includes('original["copied_files"]'));
  contains("Old251 actual counter and full binding still authenticated",oldBindings,['len(outer_files) == outer["copied_files"] == p["expected_payloads"]','outer["missing"] == p["expected_missing"]','old_files = _binding_file_records(original, "Original239", old["payload_files"])']);

  const preserve=fn(collector,"preserve_archive"), cm=fn(collector,"main"), counter=fn(collector,"preserve_acquisition_accounting");
  contains("Early raw archive diagnostic link remains before bounded hash",preserve,['os.link(source, target, follow_symlinks=False)','"UNVERIFIED_RAW_DIAGNOSTIC_NOT_ACCEPTANCE_AUTHORITY"','identity = g.carrier_archive_identity(target, remaining)','promote(target, name, identity, True)']);
  check("Whole255 link precedes its expensive checksum",preserve.indexOf('target = link_before_hash(archive, name)')<preserve.indexOf('g.carrier_archive_identity(target, remaining)'));
  contains("Only the complete outer255 is promoted once",preserve,['output_path("original/original255.zip")','FILES["original/original255.zip"] = identity','"diagnostics/original255-incomplete.zip.partial"','CARRIER["parent"]["artifact"]["sha256"]']);
  check("No redundant retained251 output archive copy",!preserve.includes('output_path("original/original251.zip")')&&!preserve.includes('FILES["original/original251.zip"]'));
  check("Unknown acquisition count never defaults to measured zero",collector.includes("CURRENT_ACQUISITIONS = None")&&!collector.includes("CURRENT_ACQUISITIONS = 0"));
  contains("Current counter is explicit and phase-correct",counter,['p196-native2-original255-download-v1','receipt["parent"] == CARRIER["parent"]','receipt["original251_provider_acquisitions"] == 0','type(count) is int and count in (0, 1)','CURRENT_ACQUISITIONS = count']);
  const collectionOrder=['("acquisition_accounting", preserve_acquisition_accounting)','("raw_compiler_observations", preserve_compiler_observations)','("whole_original_archive", preserve_archive)','("selected_raw_authorities", preserve_selected)','("current_source_and_receipts", preserve_current)'];
  check("Counters and compiler streams precede costly archive work",collectionOrder.map(x=>cm.indexOf(x)).every((x,i,a)=>x>=0&&(!i||a[i-1]<x)));
  contains("All nine raw compiler files collected",fn(collector,"preserve_compiler_observations"),['("before-acquisition", "before-installation", "after-native")','(".stdout", ".stderr", ".json")','copy_small(TMP, RUNTIME + "-compiler-" + phase + extension)']);
  contains("Collector retains exact raw binding and complete current receipts",fn(collector,"preserve_current"),['copy_small(TMP, CARRIER["runtime"]["binding_name"])','"-verification.json", "-verification.log", "-full-imported-audits.json"','"-after.json", "-acceptance.json", "-check-failure.json"']);
  contains("Future artifact exposes exact outer/retained boundary",cm,['"original255_complete_zip_retained": ARCHIVE_COMPLETE','"original255_artifact": CARRIER["parent"]["artifact"]','"retained_original251_artifact": SPEC["parent"]["artifact"]','"original251_provider_acquisitions": 0','"current_parent_acquisition_count_known": CURRENT_ACQUISITIONS is not None','"native_acceptance_claimed_by_collector": False','"raw_json_reserialized": False']);

  const stageOrder=[
    "Check every pinned native2 source before any parent intake",
    "Require the exact five-path activation and six full public statements",
    "Install the pinned Lean toolchain manager",
    "restore_inputs.py check_compiler",
    "fetch_original255.py",
    "restore_inputs.py prepare_restore_admit",
    "tools/verify.py --changed",
    "run_imported_audits.py",
    "check.py",
    "collect_evidence.py",
    "uses: actions/upload-artifact@v4"
  ];
  let cursor=0;for(const stage of stageOrder){const pos=workflow.indexOf(stage,cursor);check("Ordered workflow stage: "+stage,pos>=cursor);cursor=pos+stage.length;}
  check("No workflow old251 acquisition command",!workflow.includes('/fetch_foundation_parent.py\n'));
  contains("Unchanged canonical native limits and no extra native scope",workflow,['ulimit -v 8388608','ulimit -t 1800','timeout 1800 python3 -B tools/verify.py','ulimit -t 900','timeout 900 python3 -B','cancel-in-progress: false','timeout-minutes: 60','LEAN_NUM_THREADS: "1"','KERNEL_REPLAY_JOBS: "1"']);
  check("All existing limits remain literal",eq(M.resource_limits,JSON.parse(B["candidate-inputs.json"]).resource_limits)&&eq(M.resource_limits,T.RESOURCE_LIMITS));
  check("Both source/registry/active workflow additions and bound manifest still exactly five paths",F["preflight.py"].includes("assert len(exact_paths) == 5")&&F["preflight.py"].includes('changed == exact_paths')&&F["preflight.py"]===B["preflight.py"]);
  check("Inactive packet/runtime names unchanged",M.packet===JSON.parse(B["candidate-inputs.json"]).packet&&M.runtime===JSON.parse(B["candidate-inputs.json"]).runtime&&M.workflow_path===JSON.parse(B["candidate-inputs.json"]).workflow_path);
  contains("Current workflow guards actual255 artifact/run",workflow,['parent["artifact"]["id"] == 17915427425','parent["artifact"]["bytes"] == 1844315770','parent["run_id"] == 51957155062 and parent["job_id"] == 160641962551']);
  check("No new math/accepted proof or provider execution by author",Object.values(input.operations).every(v=>v===0)&&input.qualification.pure_js_source_data_and_inverse_checks_only===true&&input.qualification.current_runtime_acceptance===false);
  details.selected=Object.fromEntries(Object.entries(F).map(([n,s])=>[n,identity(s)]));
  details.scope=input.scope;
  details.current_carrier={source:p.source_commit,run:p.run_id,job:p.job_id,artifact:p.artifact,binding:p.binding,archive_files:52,payloads:51,missing:28,local_actual_archive_or_binding_read:false};
  details.old_authority={selector:git(F["fetch_foundation_parent.py"]),authority:git(F["foundation_authority.py"]),spec:git(F["foundation-parent-spec.json"]),old_provider_calls:0,genuine_ledger_bytes:10148,foundation_absent_preserved:true};
  details.qualification=input.qualification;
  return {schema:"p196-native2-original255-successor-author-results-v1",status:"PASS_SOURCE_DATA_AND_INVERSES_ONLY",count:checks.length,checks,details};
}
