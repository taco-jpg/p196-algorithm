function verifyChild295Independent(ReviewInput) {
  "use strict";
  const Auth=JSON.parse(ReviewInput.author_input_text), Pool=Auth.inverse.source_pool;
  const I={
    schema:"p196-child295-independent-source-review-input-v1",
    byte_utility:Pool[Auth.byte_utility.git_blob],
    runtime:{
      intake:Pool[Auth.selected["child295_intake.py"]],
      spec:Pool[Auth.selected["original295-spec.json"]],
      wrapper:Pool[Auth.selected["run_child295.py"]],
      collector:Pool[Auth.selected["collect_child295.py"]],
      binding:Pool[Auth.selected["run-binding.template.json"]],
      scope:Pool[Auth.selected["standalone/scope.json"]],
      standalone:Pool[Auth.selected["standalone/standalone_gate.py"]]
    },
    baseline:{
      spec:Pool["cddff01722a57b3bace0e5091e36783fbfcdf51a"],
      scope:Pool["e167ee7ee31a54fedd25ba7c03b58eb6ca40ed3f"],
      standalone:Pool["b2144948e8a16ce4a37393a21ea4fc3558b8e50b"]
    },
    actual295:Object.fromEntries(["canonical","acceptance","imported","intake"].map(k=>[k,Pool[Auth.raw_actual295[k].computed_git_blob]])),
    producer_handoff:Pool[Auth.raw295_producer_handoff.computed_git_blob],
    prior_reviews:{actual295:"127e463469274d31615bea4c1dd384533c3147b8",standalone:"5d810dbf75b2315c0a5ae42cec251f37fc04dc8d",amendment:"61f49d2bdca5a8d5460d6a6516dd3c2f6a85ead2"},
    review_actions:{python_execution:false,lean_execution:false,provider_requests:0,original_archive_acquisitions:0,binary_product_bodies_read:false}
  };
  const U = new Function(I.byte_utility + ";return P196RawDataBytes;")();
  const rows = [];
  function ck(name, condition, detail) {
    rows.push({name, status: condition ? "PASS" : "FAIL", ...(detail === undefined ? {} : {detail})});
    if (!condition) throw new Error(name + (detail === undefined ? "" : ": " + JSON.stringify(detail)));
  }
  const stable = x => JSON.stringify(x, (_,v) => v && typeof v === "object" && !Array.isArray(v) ?
    Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])) : v);
  const eq=(a,b)=>stable(a)===stable(b);
  const keys=x=>Object.keys(x).sort();
  const identityCache=new Map();
  const identity=s=>{if(!identityCache.has(s))identityCache.set(s,U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)));return identityCache.get(s);};
  const normalized=r=>({bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.computed_git_blob||r.git_blob});
  const same=(a,b)=>eq(normalized(a),normalized(b));
  const lossless=s=>U.parseLosslessJSON(s).value;
  const bsha=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256;
  const includes=(name,s,needles)=>ck(name,needles.every(n=>s.includes(n)));
  const before=(s,a,b)=>s.indexOf(a)>=0&&s.indexOf(b)>s.indexOf(a);
  function func(s,name,indent) {
    const p=" ".repeat(indent||0)+"def "+name+"(";
    const lines=s.split("\n"), start=lines.findIndex(x=>x.startsWith(p));
    if(start<0) throw new Error("Missing Python source function "+name);
    let end=lines.length;
    for(let j=start+1;j<lines.length;j++){
      const line=lines[j];
      if(line.trim()&& !line.trim().startsWith("#") &&
         line.search(/\S/) <= (indent||0) && /^(?:async )?(?:def |class |if __name__)/.test(line.trim())){
        end=j;break;
      }
    }
    return lines.slice(start,end).join("\n");
  }
  const R=I.runtime;
  const S=JSON.parse(R.spec), B=JSON.parse(R.binding), T=JSON.parse(R.scope);
  const oldS=JSON.parse(I.baseline.spec), oldT=JSON.parse(I.baseline.scope);
  const A=lossless(I.actual295.acceptance), C=lossless(I.actual295.canonical),
        F=lossless(I.actual295.imported), N=lossless(I.actual295.intake);
  const P=JSON.parse(I.producer_handoff);
  ck("input is a source-only independent child295 review",I.schema==="p196-child295-independent-source-review-input-v1");
  ck("published original295 review is reused without a new acquisition",
     I.prior_reviews.actual295==="127e463469274d31615bea4c1dd384533c3147b8" &&
     I.prior_reviews.standalone==="5d810dbf75b2315c0a5ae42cec251f37fc04dc8d" &&
     I.prior_reviews.amendment==="61f49d2bdca5a8d5460d6a6516dd3c2f6a85ead2");
  ck("byte utility source identity",identity(I.byte_utility).computed_git_blob==="61094a018a439ca09337395e61977ffd1612c009");
  const pins={
    intake:"82fa08f1f6e5b984287047d80305c5abe35a36f8",
    spec:"22c6721c5ea65044ea0209d532a5d642f1bd983b",
    wrapper:"5f4ec12612145acd48a0f6884319eaedd74336f2",
    collector:"c7b6cca37ffad429b827184c03f9345fbe9ef89f",
    binding:"976936a95a88a8418b8a4ebb9a5b1e453eebcd41",
    scope:"821468971a2d208f998f649fda832922410da6ca",
    standalone:"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"
  };
  for(const [name,pin] of Object.entries(pins)){
    ck("selected complete body "+name,typeof R[name]==="string"&&identity(R[name]).computed_git_blob===pin);
  }
  ck("exact historical standalone controller",identity(I.baseline.standalone).computed_git_blob==="b2144948e8a16ce4a37393a21ea4fc3558b8e50b");
  ck("exact historical standalone scope",identity(I.baseline.scope).computed_git_blob==="e167ee7ee31a54fedd25ba7c03b58eb6ca40ed3f");
  ck("exact initial child295 spec",identity(I.baseline.spec).computed_git_blob==="cddff01722a57b3bace0e5091e36783fbfcdf51a");
  const amended=I.baseline.standalone
    .split("e167ee7ee31a54fedd25ba7c03b58eb6ca40ed3f").join(pins.scope)
    .split("72fd3eaab6da42082c63422c19d8267b60b2c1092bdb223719de221c81e08ae4").join("1ac704a1aa6870089838e1cd2e80803a40148f729a32e2b20bc3aa398202f714");
  ck("standalone code changes are exactly the two pinned identity substitutions",amended===R.standalone);
  for(const name of ["runtime_inventory","observed_axioms","safe_relative","file_record"]){
    ck("inherited standalone function "+name+" remains literal",func(I.baseline.standalone,name)===func(R.standalone,name));
  }
  for(const name of ["process","child_limits","stage","run","protected_unchanged","close_receipt"]){
    ck("inherited protected native/process method "+name+" remains literal",func(I.baseline.standalone,name,4)===func(R.standalone,name,4));
  }
  const selected="P196Research82.Source35OriginalRowIdentification";
  const oldPin="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4", newPin="820f9161294eb2400dc804a1ec668f3666795492";
  const scopeExpected=JSON.parse(I.baseline.scope);
  for(const list of [scopeExpected.targets,scopeExpected.source_nodes]){
    const row=list.find(x=>x.module===selected);
    ck("prior failed-source identity retained in "+(list===scopeExpected.targets?"targets":"source_nodes"),row.git_blob===oldPin);
    row.git_blob=newPin; row.bytes=14425;
    row.sha256="4e7fdb16d456e65fa7eab2318406a6ae7da3099f67d53bba960a0c59dd49679b";
  }
  scopeExpected.shared_source_amendment=T.shared_source_amendment;
  ck("scope changed only the two selected source identities and explicit amendment",eq(scopeExpected,T));
  ck("selected exact amendment is represented consistently",Object.keys(T.shared_source_amendment).every(k=>eq(T.shared_source_amendment[k],S.shared_source_amendment[k])));
  ck("amendment retains both external reviews and our bounded compatibility review",
    S.shared_source_amendment.compatibility_review===I.prior_reviews.amendment &&
    S.shared_source_amendment.external_peer==="e49f6739a836e3e597f8143596a7c5df55f24168" &&
    S.shared_source_amendment.original_failed_capsule==="17a81ddcf2fd225717b0d771574a266c27ffaf8d" &&
    S.shared_source_amendment.mathematical_scope_change===false);
  ck("known failing source is cleared only through the explicit reviewed amendment",
    S.source_activation_blockers.length===0&&eq(S.resolved_source_activation_blockers,oldS.source_activation_blockers));
  const stableSpecKeys=Object.keys(oldS).filter(k=>!["standalone","static_inputs","source_activation_blockers"].includes(k));
  for(const k of stableSpecKeys) ck("original295 authority field unchanged: "+k,eq(S[k],oldS[k]));
  ck("whole original standalone controller/scope records retained",
    same(S.standalone.original_controller,oldS.standalone.controller)&&same(S.standalone.original_scope,oldS.standalone.scope));
  ck("current standalone pin coupling",
    same(identity(R.scope),S.standalone.scope)&&same(identity(R.standalone),S.standalone.controller));
  ck("inactive future bindings remain null",Object.values(S.future).every(x=>x===null));
  ck("inactive execution binding has no invented runtime or execution",
    B.state==="UNBOUND_INACTIVE"&&B.child295_intake.enabled===false&&
    ["source_commit","base_commit","run_id","job_id","attempt","input_root","runtime_root","root_input_review"].every(k=>B[k]===null));
  ck("inactive binding uses only the selected spec and sole295 budget",
    B.child295_intake.authority_spec_git_blob===pins.spec&&B.child295_intake.artifact_id===17936872470&&
    B.child295_intake.original295_request_budget===1&&B.child295_intake.original291_request_budget===0);
  ck("runtime4672 must be provided as an exact authorized existing copy",
    S.runtime_precondition.regular_file_count===4672&&
    S.runtime_precondition.raw_manifest_not_yet_held===true&&
    S.runtime_precondition.root_must_provide_authorized_existing_compatible_runtime===true&&
    S.runtime_precondition.no_runtime_acquisition_by_this_component===true&&
    S.runtime_precondition.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
  ck("fixed six-module mathematical and four-infrastructure scope",
    T.counts.new_targets===6&&T.counts.new_endpoints===8&&T.counts.new_arguments===110&&
    T.counts.reused_accepted_objects===15&&T.counts.infrastructure_modules===4&&
    T.counts.infrastructure_full_interface_statements===39&&T.counts.infrastructure_interface_arguments===199&&
    T.counts.new_compile_stages===6&&T.counts.new_replay_stages===6);
  ck("same exact25-node37-edge source cone",T.source_nodes.length===25&&T.source_nodes.reduce((n,x)=>n+x.imports.filter(m=>T.source_nodes.some(q=>q.module===m)).length,0)===37);
  ck("same eight full endpoint arities total110",T.targets.flatMap(x=>x.full_statements).length===8&&
    T.targets.flatMap(x=>x.full_statements).reduce((n,x)=>n+x.explicit_arguments,0)===110);
  ck("four infrastructure regenerations receive zero new mathematics credit",
    S.standalone.selected_child_supplier_mode==="REGENERATE_FOUR_EXACT_ESTABLISHED_SOURCES"&&
    S.standalone.infrastructure_new_mathematical_credit===0&&T.infrastructure.length===4);
  ck("shared immutable resource contract",
    S.limits.overall_wall_seconds===1800&&S.limits.overall_cpu_seconds===1800&&
    S.limits.intake_wall_seconds===300&&S.limits.virtual_memory_bytes===8*1024**3&&
    S.limits.threads===1&&S.limits.default_stack_unchanged===true&&S.limits.per_audit_wall_seconds===60);
  for(const role of ["canonical","acceptance","imported","intake"]){
    ck("exact original295 raw receipt "+role,same(identity(I.actual295[role]),S.raw_members[role].record));
  }
  ck("exact actual295 identity and unacquired parent",S.parent.source_commit==="1f6499c8a51ac0b19f843897c4ef9e30724e27e6"&&
    S.parent.base_commit==="8c3bdd72ef22870a3a1add6f2ed9f12616b02243"&&S.parent.run_id===52011149153&&
    S.parent.job_id===160813593027&&S.parent.attempt===1&&S.parent.artifact.id===17936872470&&
    S.parent.artifact.bytes===2625312658&&S.parent.artifact.sha256==="bdc3083b3458bd5ed66e501152f42667418b37fe8241d3b84f740eb1d48cf1c8"&&
    S.parent.artifact.current_acquisition_count===0);
  ck("original295 484payload485member scope and whole binding pin",S.parent.payload_files===484&&S.parent.zip_files===485&&
    S.parent.binding.record.computed_git_blob==="6ed4bec5c7058f2bd9fc6b617378147270916901"&&
    S.parent.binding.record.bytes===150457&&S.expected_binding_without_files.copied_files===484);
  ck("current original295 binding visibility remains artifact-only",
    S.parent.binding.raw_visibility==="artifact_only_until_live_intake"&&S.current_ledger.body_visibility==="artifact_only_until_live_intake");
  ck("archive, ledger, compiler schema agree with earlier exact producer handoff",
    S.parent.independent_acceptance===P.independent_actual_index&&
    S.parent.producer_handoff==="e68ba6268015e8d2ecdf7b473338f8b34f835feb");
  ck("four observed295 receipt sources and statuses",
    A.source_commit===S.parent.source_commit&&N.source_commit===S.parent.source_commit&&
    F.source_commit===S.parent.source_commit&&C.source_commit===S.parent.source_commit&&
    A.status==="NINE_FIRST_AND_TEN_FULL_STATEMENTS_ACCEPTED"&&C.status==="passed"&&C.errors.length===0);
  ck("real295 nine-FIRST ten-endpoint143-argument scope",
    A.new_builds===9&&A.first_same_object_replays===9&&A.full_source_audits===10&&
    A.full_imported_examples===10&&A.explicit_arguments===143&&A.old_source_compilations===0&&
    A.old_kernel_replays===0&&A.synthetic_ledger_entries===0);
  ck("all46 actual descriptors are the disjoint old37+new9 union",
    keys(S.old37_module_keys).length===37&&keys(S.actual9_module_keys).length===9&&
    keys(S.all46_module_keys).length===46&&
    keys(S.old37_module_keys).every(k=>!Object.hasOwn(S.actual9_module_keys,k))&&
    eq(S.all46_module_keys,{...S.old37_module_keys,...S.actual9_module_keys})&&
    eq(S.old37_module_keys,A.retained_accepted_keys)&&eq(S.actual9_module_keys,A.accepted_module_keys));
  ck("all322 original product records are exactly259+63",
    keys(A.original_authority.product_records).length===259&&keys(A.fresh_product_records).length===63&&
    keys(A.original_authority.product_records).every(k=>!Object.hasOwn(A.fresh_product_records,k))&&
    eq({...A.original_authority.product_records,...A.fresh_product_records},S.all322_product_records));
  ck("original295 entire322 fingerprint epoch remains lossless",
    eq(A.all322_product_fingerprints,F.all322_product_fingerprints_before)&&
    eq(A.all322_product_fingerprints,F.all322_product_fingerprints_after)&&
    keys(A.all322_product_fingerprints).length===322);
  ck("original retained259 epoch agrees losslessly with the final322 projection",
    keys(N.installed_dependency_fingerprints).length===259&&
    keys(N.installed_dependency_fingerprints).every(k=>eq(N.installed_dependency_fingerprints[k],A.all322_product_fingerprints[k])));
  const products=S.all322_product_records, joins=S.module_product_joins;
  const joined=[];
  for(const row of joins){
    const path=row.module.replaceAll(".","/");
    const expected=["lean/.lake/build/lib/lean/"+path+".olean","lean/.lake/build/lib/lean/"+path+".ilean",
      "lean/.lake/build/lib/lean/"+path+".trace","lean/.lake/build/lib/lean/"+path+".olean.hash",
      "lean/.lake/build/lib/lean/"+path+".ilean.hash","lean/.lake/build/ir/"+path+".c",
      "lean/.lake/build/ir/"+path+".c.hash"];
    ck("seven exact product routes and real key: "+row.module,
      eq(row.products.map(x=>x.path).sort(),expected.sort())&&row.key===S.all46_module_keys[row.module]);
    for(const x of row.products){joined.push(x.path);}
  }
  ck("product ownership is a complete unique46x7 partition",joined.length===322&&new Set(joined).size===322&&eq(joined.sort(),keys(products)));
  for(const [name,rec] of Object.entries(products)){
    const fp=A.all322_product_fingerprints[name];
    ck("current byte/stat product authority: "+name,bsha(rec,fp)&&fp.size===rec.bytes&&
      eq(keys(fp),["bytes","ctime_ns","device","inode","mtime_ns","sha256","size"].sort()));
  }
  for(const [name,rec] of Object.entries(S.all46_source_records)){
    ck("same accepted source authority: "+rec.module,
      C.source_modules_sha256[rec.module]===rec.sha256&&same(rec,N.protected_sources.files[name])&&
      same(rec,S.complete_current_protected_file_records[name]));
  }
  ck("exact compiler and canonical source controls",
    C.toolchain==="leanprover/lean4:v4.19.0"&&C.compiler_version===S.producer.compiler_version&&
    C.verification_script_sha256===S.producer.control_pins["tools/verify.py"]&&
    C.verification_support_sha256["lean_source.py"]===S.producer.control_pins["tools/lean_source.py"]);
  ck("actual full audit source and literal caller metadata remain exact",
    eq(F.inputs,S.exact_full_audits)&&eq(A.complete_source_public_types,S.complete_public_types)&&
    eq(A.public_result_types,S.complete_result_types)&&
    eq(A.explicit_endpoint_argument_counts,S.explicit_argument_counts)&&
    S.exact_endpoints.length===10&&F.full_example_count===10&&F.results.length===9);
  for(let i=0;i<F.results.length;i++){
    const row=F.results[i], declared=S.exact_full_audits[i];
    ck("actual full imported receipt "+i,row.module===declared.module&&row.source_git_blob===declared.git_blob&&
      same(row.source,S.raw_members["audit_"+i+"_source"].record)&&same(row.log,S.raw_members["audit_"+i+"_log"].record)&&
      row.returncode===0&&row.timeout===false&&row.cleanup.parent_reaped===true&&
      row.cleanup.group_absent===true&&row.cleanup.output_pipe_complete===true);
  }
  ck("nonempty printed axiom logs are preserved instead of rejected",F.results.filter(x=>x.log.bytes>0).length===7);
  ck("current ledger is genuine16516 and whole prior15176",S.current_ledger.record.bytes===16516&&
    S.current_ledger.parent_record.bytes===15176&&same(S.current_ledger.record,A.current_ledger)&&
    same(S.current_ledger.parent_record,A.genuine_parent_ledger)&&eq(F.ledger_before,F.ledger_after)&&
    same(F.ledger_before,A.current_ledger));
  ck("whole ledger increment is only nine measured FIRST keys",eq(S.current_ledger.only_increment,S.actual9_module_keys)&&
    S.current_ledger.whole_body_required===true&&S.current_ledger.no_reconstructed_ledger===true);
  ck("Foundation descriptor is distinct from genuine ledger membership",
    S.current_ledger.scoped_descriptor_count===46&&S.current_ledger.scoped_membership_count===45&&
    S.current_ledger.foundation_must_be_absent===true&&A.foundation_key_present_in_current_ledger===false&&
    N.foundation_key_present_in_genuine_ledger===false&&
    S.all46_module_keys[S.current_ledger.foundation]===S.current_ledger.foundation_descriptor_key);
  ck("whole unchanged original291 is nested once",
    S.retained_original291.member==="original/original291.zip"&&
    same(S.retained_original291.record,A.archive)&&S.retained_original291.record.bytes===2513322042&&
    S.expected_binding_without_files.loose_duplicate_inner_archives_preserved===false);
  ck("all15 selected dependencies are genuine previous objects",
    S.standalone_projection.length===15&&new Set(S.standalone_projection.map(x=>x.module)).size===15&&
    eq(S.standalone_projection.map(x=>x.module).sort(),T.accepted_dependencies.map(x=>x.module).sort()));
  for(const row of S.standalone_projection){
    ck("exact standalone dependency projection: "+row.module,
      row.member.endsWith(".olean")&&same(row.record,products[row.member])&&
      row.accepted_key===S.all46_module_keys[row.module]&&Object.hasOwn(S.old37_module_keys,row.module)&&
      S.all46_source_records[row.source_member].module===row.module);
  }
  ck("35 distinct pinned raw roles and nine compiler output roles",
    keys(S.raw_members).length===35&&new Set(Object.values(S.raw_members).map(x=>x.member)).size===35&&
    keys(S.raw_members).filter(x=>x.startsWith("compiler_")).length===9);
  for(const phase of ["before-acquisition","before-installation","after-native"]){
    const obs=A.compiler_observations[phase];
    ck("actual producer compiler observation "+phase,
      same(obs.receipt,S.raw_members["compiler_"+phase+"_receipt"].record)&&
      same(obs.stdout,S.raw_members["compiler_"+phase+"_stdout"].record)&&
      same(obs.stderr,S.raw_members["compiler_"+phase+"_stderr"].record)&&obs.returncode===0&&obs.timeout_seconds===30);
  }
  const intake=R.intake, wrapper=R.wrapper, collector=R.collector, standalone=R.standalone;
  includes("one-request transport is literal and authenticated",intake,[
    "class _NoRedirect", 'self.event("ONE_REQUEST_STARTED", archive_endpoint_request_attempts=1', "urllib.request.build_opener(_NoRedirect())",
    'self.parent["artifact"]["archive_download_url"]',
    "os.O_EXCL", "os.O_NOFOLLOW", 'self.partial', "os.fsync", 'self.archive']);
  includes("strict bound485-member ZIP and complete484 binding closure",intake,[
    'self.zip_index(archive, spec["parent"]["zip_files"])',
    'binding == spec["expected_binding_without_files"]',
    'len(files) == 484', 'set(infos) == set(files) | {name}',
    'for name in sorted(files)', 'same_bytes(files[member], expected)']);
  includes("all322 bytes are authenticated before the selected projection",intake,[
    'expected_fixed.update(spec["all322_product_records"])',
    'self.stream_member(archive, infos[name], expected',
    'key_hashes[row["module"]] = hashlib.sha256(b"leanprover/lean4:v4.19.0")',
    'key_order[row["module"]]', '(".olean", ".trace")']);
  includes("non-inner payload and per-member bounds remain mandatory",intake,[
    'expected["bytes"] <= spec["limits"]["small_member_bytes"]',
    'non_inner_bytes <= spec["limits"]["non_inner_total_bytes"]']);
  includes("historical ledger is read from the authenticated retained291 archive",intake,[
    'def read_historical291', 'zipfile.ZipFile(self.inner, "r")',
    'self.zip_index(archive, 460)', 'self.inner.unlink()']);
  includes("whole current ledger uses literal genuine-parent-plus-nine equality",intake,[
    'not set(old_ledger) & set(s["actual9_module_keys"])',
    'ledger == {**old_ledger, **s["actual9_module_keys"]}',
    'foundation not in old_ledger and foundation not in ledger',
    'all(ledger.get(module) == key for module, key in s["all46_module_keys"].items()',
    'if module != foundation']);
  includes("historical fingerprint epochs are compared as Python integers",intake,[
    'f["all322_product_fingerprints_before"] ==',
    'f["all322_product_fingerprints_after"] == a["all322_product_fingerprints"]',
    'old_epoch == after["all259_product_fingerprints_before"]',
    'type(fp[k]) is int', '"mtime_ns", "ctime_ns"']);
  includes("full types, standard axioms and old-proof absence remain live guards",intake,[
    'a["complete_source_public_types"] == s["complete_public_types"]',
    'a["public_result_types"] == s["complete_result_types"]',
    'c["allowed_axioms"] == ["Classical.choice", "Quot.sound", "propext"]',
    'a["old_source_compilations"] == a["old_kernel_replays"] ==',
    'header + delimiter', 'row["returncode"] == 0 and row["timeout"] is False']);
  includes("live-only authority cannot be reconstructed from a serialized success receipt",intake,[
    "_LIVE_AUTHORITY = object()", '"live_token": _LIVE_AUTHORITY',
    'authority is self.authenticated', 'authority.get("live_token") is _LIVE_AUTHORITY',
    "self.archive_unchanged()"]);
  includes("partial-byte custody is established in the evidence directory",intake,[
    'self.original_dir = gate.evidence / "original"',
    'self.partial = gate.evidence /', 'self.archive = gate.evidence /',
    'self.partial.rename(self.archive)']);
  ck("collector has no network client or native process invocation",
    !/\b(?:urllib|requests|subprocess|Popen)\b/.test(collector));
  ck("wrapper static/runtime/compiler gates precede original request",
    before(func(wrapper,"main"),"retain_static_inputs(", "carrier.prepare_authority(") &&
    before(func(wrapper,"main"),"g.runtime_inventory(","carrier.prepare_authority(")&&
    before(func(wrapper,"main"),'gate.compiler_observation("before-acquisition")',"carrier.prepare_authority("));
  includes("source correction and exact Root binding gate precede native work",wrapper,[
    'spec["source_activation_blockers"] == []',
    'b["state"] == "ROOT_BOUND_FOR_STANDALONE_RUN"', 'b["supplier_mode"] == spec["standalone"]["selected_child_supplier_mode"] ==',
    'os.environ.get("GITHUB_SHA") == b["source_commit"]',
    'b["child295_intake"]']);
  includes("owned input and output roots are explicit",wrapper,[
    'tmp / spec["paths"]["input_directory"]',
    'tmp / spec["paths"]["whole_output_work"]',
    'HERE.is_relative_to(workspace)', 'not inputs.exists()']);
  includes("aggregate resource budget and original process safety are retained",wrapper,[
    "gate.started = started", "resource.RLIMIT_AS",
    "gate.run()", "carrier.require_live(authority)",
    'gate.protected_inputs[str(current_ledger_path)] == current_ledger_record']);
  includes("outer success requires genuine six-object/four-infrastructure result",wrapper,[
    'native["new_module_count"] == native["new_same_object_replays"] == 6',
    'native["new_full_endpoint_count"] == 8',
    'native["new_explicit_caller_arguments"] == 110',
    'native["infrastructure_source_compilations"] == 4',
    '"canonical_ledger_entries_added": 0',
    '"existing46_object_recompilations": 0, "existing46_object_replays": 0']);
  includes("complete current archive and ledger stay protected through final acceptance",wrapper,[
    'current_ledger_record = g.file_record',
    'carrier.archive_record',
    '"current_genuine_ledger_raw_bytes_unchanged": True',
    '"all_nested_originals_retained_inside_whole295": True']);
  includes("both native and acquisition failures close with measured diagnostics",wrapper,[
    "except BaseException as error:", "gate.close_receipt", "carrier.close",
    '"request_count_known":', '"original295_request_attempts":', '"original291_requests": 0']);
  ck("collector reads the measured request observation before archive hashing",
    before(collector,'# Read and preserve the small actual counter', 'for path in candidates:')&&
    before(collector,'count_known = True','rec = record_file(path, maximum)'));
  includes("unknown acquisition count is never fabricated as zero",collector,[
    "count = None", "count_known = False", 'type(measured) is int and measured in (0, 1)',
    '"original295_request_count": count, "request_count_known": count_known']);
  includes("collector records unchanged raw ledger and complete host bodies",collector,[
    '"current-ledger-raw-view"', 'identity(raw) == ledger["record"]',
    '"original295-spec.json"', '"child295_intake.py"', '"standalone/standalone_gate.py"',
    '"standalone/scope.json"']);
  includes("collector preserves archive first without a fallback copy",collector,[
    '0 if relative(p) in (archive_name, partial_name) else 1',
    '"acquired_bytes_were_written_directly_into_output": True',
    '"fallback_archive_copy_attempted": False',
    '"UNVERIFIED_DIAGNOSTIC_BYTES"', '"identity_claimed": False']);
  includes("collector no-acceptance scope and failure-aware full output",collector,[
    '"PARTIAL_DIAGNOSTIC_CUSTODY_INVENTORY"',
    '"native_acceptance_claimed_by_collector": False',
    '"provider_requests_by_collector": 0, "native_processes_by_collector": 0',
    'if not archive_identity_verified or not count_known or count != 1:']);
  ck("collector source pin and wrapper pin agree with selected files",
    collector.includes('SPEC_GIT = "'+pins.spec+'"')&&collector.includes('WRAPPER_GIT = "'+pins.wrapper+'"')&&
    wrapper.includes('SPEC_GIT = "'+pins.spec+'"')&&wrapper.includes('AUTHORITY_GIT = "'+pins.intake+'"'));
  ck("bounded raw export is49152-byte chunks with8MiB/file16MiBtotal",
    S.collection_contract.raw_export_chunk_bytes===49152&&S.collection_contract.raw_export_file_bytes===8*1024**2&&
    S.collection_contract.raw_export_total_bytes===16*1024**2&&S.collection_contract.wall_seconds===300);
  includes("raw export never reconstructs receipt JSON",collector,[
    'raw = read_bytes(work / name, contract["raw_export_file_bytes"])',
    'identity(raw) == rec', 'base64.b64encode(chunk).decode("ascii")',
    '"json_reserialization_of_raw_receipts": False',
    '"full_raw_originals_remain_in_output": True',
    '"EXPLICIT_RAW_EXPORT_BOUND"', '"EXPORT_FAILED_OR_INCOMPLETE"']);
  ck("review makes no controller, Lean, acquisition or object-body execution claim",
    I.review_actions.python_execution===false&&I.review_actions.lean_execution===false&&
    I.review_actions.provider_requests===0&&I.review_actions.original_archive_acquisitions===0&&
    I.review_actions.binary_product_bodies_read===false);

  ck("complete author input bytes",identity(ReviewInput.author_input_text).computed_git_blob==="c0a1712a8efce00169a018c6aba55e169ffc46af"&&
    identity(ReviewInput.author_input_text).bytes===15904887);
  const poolIds={};
  for(const [pin,text] of Object.entries(Pool)){
    poolIds[pin]=identity(text);
    ck("complete supplied source-pool identity "+pin,poolIds[pin].computed_git_blob===pin);
  }
  ck("all96 literal source authorities are present",keys(Pool).length===96);
  let stages=0,positions=0,unchanged=0;
  for(const file of Auth.inverse.files){
    let current=Pool[file.before_ref];
    ck("inverse initial body exists: "+file.filename,typeof current==="string");
    const chain=[];
    for(const stage of file.stages){
      ck("stage begins at its declared whole body: "+file.filename+" / "+stage.label,current===Pool[stage.before_ref]);
      const spans=stage.positions.map(x=>({
        offset:x.offset_utf16,
        old:Object.hasOwn(x,"old")?x.old:Pool[x.old_ref],
        replacement:Object.hasOwn(x,"new")?x.new:Pool[x.new_ref]
      })).sort((a,b)=>a.offset-b.offset);
      ck("literal span layout: "+file.filename+" / "+stage.label,
        spans.every((x,i)=>Number.isSafeInteger(x.offset)&&x.offset>=0&&typeof x.old==="string"&&
          typeof x.replacement==="string"&&current.slice(x.offset,x.offset+x.old.length)===x.old&&
          (i===0||spans[i-1].offset+spans[i-1].old.length<=x.offset)));
      const beforeText=current;
      for(const span of [...spans].reverse())current=current.slice(0,span.offset)+span.replacement+current.slice(span.offset+span.old.length);
      ck("forward whole stage: "+file.filename+" / "+stage.label,current===Pool[stage.after_ref]);
      let delta=0;
      const reverseSpans=spans.map(x=>{const result={offset:x.offset+delta,old:x.replacement,replacement:x.old};delta+=x.replacement.length-x.old.length;return result;});
      let reverse=current;
      for(const span of [...reverseSpans].reverse()){
        if(reverse.slice(span.offset,span.offset+span.old.length)!==span.old)throw new Error("Inverse span mismatch");
        reverse=reverse.slice(0,span.offset)+span.replacement+reverse.slice(span.offset+span.old.length);
      }
      ck("reverse whole stage: "+file.filename+" / "+stage.label,reverse===beforeText);
      chain.push({before:beforeText,after:current,reverseSpans});
      stages++;positions+=spans.length;
    }
    if(file.stages.length===0)unchanged++;
    ck("complete final file and record: "+file.filename,current===Pool[file.after_ref]&&same(poolIds[file.after_ref],file.after));
    let reverse=current;
    for(const stage of [...chain].reverse()){
      if(reverse!==stage.after)throw new Error("Reverse chain boundary");
      for(const span of [...stage.reverseSpans].reverse())reverse=reverse.slice(0,span.offset)+span.replacement+reverse.slice(span.offset+span.old.length);
    }
    ck("complete full-file inverse: "+file.filename,reverse===Pool[file.before_ref]);
  }
  ck("complete inverse is30 files13 stages15 positions22 unchanged copies",
    Auth.inverse.files.length===30&&stages===13&&positions===15&&unchanged===22&&
    Auth.inverse.file_count===30&&Auth.inverse.stage_count===13&&Auth.inverse.literal_position_count===15&&
    Auth.inverse.unchanged_exact_copies===22);
  const filenameToRole={"child295_intake.py":"intake","original295-spec.json":"spec","run_child295.py":"wrapper",
    "collect_child295.py":"collector","run-binding.template.json":"binding","standalone/scope.json":"scope","standalone/standalone_gate.py":"standalone"};
  for(const [filename,role]of Object.entries(filenameToRole)){
    const file=Auth.inverse.files.find(x=>x.filename===filename);
    ck("selected final journal body: "+filename,Auth.selected[filename]===pins[role]&&file.after_ref===pins[role]&&Pool[file.after_ref]===R[role]);
  }
  ck("publication has the exact30 single-destination files",Auth.publication_files.length===30&&
    new Set(Auth.publication_files.map(x=>x.path)).size===30&&
    Auth.publication_files.every(x=>x.path===Auth.publication_directory+"/"+x.filename));
  for(const file of Auth.publication_files){
    const journal=Auth.inverse.files.find(x=>x.filename===file.filename);
    ck("publication exact body: "+file.filename,journal&&journal.after_ref===file.body_ref&&same(poolIds[file.body_ref],file));
  }
  for(const row of S.static_inputs){
    const file=Auth.publication_files.find(x=>x.path===row.repo_path);
    ck("current checkout static input: "+row.input_path,file&&same(row.record,file)&&file.filename==="inputs/"+row.input_path);
  }
  ck("exact static input routes are23 unique inputs",S.static_inputs.length===23&&
    new Set(S.static_inputs.map(x=>x.input_path)).size===23&&
    new Set(S.static_inputs.map(x=>x.repo_path)).size===23);
  const nodes=new Map(T.source_nodes.map(x=>[x.module,x])), order=new Map(T.topological_order.map((x,i)=>[x,i]));
  ck("all25 exact module names have one topological slot",nodes.size===25&&order.size===25&&T.topological_order.every(x=>nodes.has(x)));
  for(const row of T.source_nodes){
    const body=Pool[row.git_blob];
    const actualImports=[...body.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
    ck("actual source import/body identity: "+row.module,
      same(poolIds[row.git_blob],row)&&eq(actualImports,row.imports)&&
      row.imports.filter(x=>nodes.has(x)).every(x=>order.get(x)<order.get(row.module)));
  }
  ck("15 accepted plus4 established plus6 new partition the exact source cone",
    new Set([...T.accepted_dependencies,...T.infrastructure,...T.targets].map(x=>x.module)).size===25&&
    [...T.accepted_dependencies,...T.infrastructure,...T.targets].every(x=>nodes.has(x.module)));
  let newArgs=0,newEndpoints=0,infraArgs=0,infraEndpoints=0;
  for(const row of [...T.targets,...T.infrastructure]){
    const source=Pool[(row.source||row).git_blob], audit=Pool[row.audit.git_blob];
    ck("literal selected source/audit and exact context names: "+row.module,
      same(identity(audit),row.audit)&&row.context_source===row.module.replaceAll(".","/")+".lean"&&
      row.context_object===row.module.replaceAll(".","/")+".olean"&&
      row.context_source.slice(0,row.context_source.lastIndexOf("/"))===row.context_object.slice(0,row.context_object.lastIndexOf("/")));
    for(const statement of row.full_statements){
      const auditHeader=(statement.audit_header||statement.full_header).replace(/^(?:theorem|lemma)\s+\S+/,"example");
      ck("complete public source and imported statement: "+statement.endpoint,
        source.includes(statement.full_header)&&audit.includes(auditHeader)&&Array.isArray(statement.arguments));
      if(T.targets.includes(row)){newArgs+=statement.explicit_arguments;newEndpoints++;}
      else{infraArgs+=statement.arguments.length;infraEndpoints++;}
    }
    ck("audit cannot absorb its following command in a doc comment: "+row.module,!audit.includes("/--"));
  }
  ck("full interface totals remain8/110 and39/199",newEndpoints===8&&newArgs===110&&infraEndpoints===39&&infraArgs===199);
  const finalTarget=T.targets[T.targets.length-1];
  ck("complete final full18 audit remains literal with one separately pinned axiom-print suffix",
    Pool[finalTarget.audit_execution.git_blob]===Pool[finalTarget.audit.git_blob]+finalTarget.audit_print_suffix&&
    finalTarget.audit_print_suffix==="\n#print axioms P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SelectedSixthDeparture.original88_retained_donor_sixth_departure_of_first_bit_zero\n"&&
    !Pool[finalTarget.audit_execution.git_blob].includes("/--"));
  ck("ten exact source and object parents are prepared by the unchanged installer",
    Auth.output_parent_check.all_ten_source_object_parents_equal===true&&Auth.output_parent_check.source_correction_needed===false);
  const currentManifest=JSON.parse(Pool[Auth.raw_actual295.bound_manifest.computed_git_blob]);
  ck("producer bound manifest exact identity",same(poolIds[Auth.raw_actual295.bound_manifest.computed_git_blob],S.raw_members.bound_manifest.record));
  ck("producer bound manifest exact targets/full audits/endpoints",
    eq(currentManifest.targets,S.exact_target_sources)&&eq(currentManifest.imported_audit_inputs,S.exact_full_audits)&&
    eq(currentManifest.endpoints,S.exact_endpoints)&&currentManifest.restorer_source_git_blob===S.producer.CORE.git_blob);
  const productFields=["bytes","sha256","computed_git_blob"];
  ck("source, product and raw member records use exact byte identities",
    Object.values(S.all322_product_records).every(x=>eq(keys(x),[...productFields].sort()))&&
    Object.values(S.raw_members).every(x=>eq(keys(x.record),[...productFields].sort())));
  const retainedKeys=keys(S.old37_module_keys), newKeys=keys(S.actual9_module_keys);
  const projectedNames=new Set(S.standalone_projection.map(x=>x.module));
  ck("standalone projections never treat new295 or four infrastructure as accepted object inputs",
    newKeys.every(x=>!projectedNames.has(x))&&T.infrastructure.every(x=>!projectedNames.has(x.module))&&
    T.targets.every(x=>!projectedNames.has(x.module)));
  ck("all current raw schemas and final preservation receipts remain mandatory in the live reader",
    intake.includes('set(obs) == set(self.spec["actual_current_compiler_fields"])')&&
    intake.includes('observations == acceptance["compiler_observations"] == after["compiler_observations"]')&&
    intake.includes('== after["all322_product_fingerprints_after"]'));
  ck("the final collection bound includes its own binding and unique unverified paths",
    collector.includes('len(set(files) | set(unverified)) + 1 > contract["max_regular_files"]'));
  ck("source-qualified absence of runtime, ledger, product and artifact-body observations remains explicit",
    Auth.execution_qualifications.current295_binding_body_held===false&&
    Auth.execution_qualifications.current295_after_body_held===false&&
    Auth.execution_qualifications.current295_ledger_body_held===false&&
    Auth.execution_qualifications.current295_binary_products_held===false&&
    Auth.execution_qualifications.exact_runtime_manifest_body_held===false&&
    Auth.execution_qualifications.exact_runtime_materialization_bound===false&&
    Auth.execution_qualifications.python_AST_execution===false);
  ck("complete author reproduction inputs are present",typeof ReviewInput.author_verifier_text==="string"&&typeof ReviewInput.author_checks_text==="string");
  {
    ck("author verifier is a complete saved source",identity(ReviewInput.author_verifier_text).computed_git_blob===ReviewInput.author_verifier_pin);
    ck("author checks are a complete saved result",identity(ReviewInput.author_checks_text).computed_git_blob===ReviewInput.author_checks_pin);
    const reproduced=new Function(ReviewInput.author_verifier_text+";return verifyOriginal18Child295Source;")()(Auth);
    ck("author source-data result reproduces byte-exactly once",JSON.stringify(reproduced,null,2)+"\n"===ReviewInput.author_checks_text);
  }

  return {schema:"p196-child295-independent-source-checks-v1",status:"PASS",
    checks:rows.length,results:rows,
    qualifications:{runtime4672_unbound:true,native_ready:false,artifact_bodies_unread:true,
      actual295_receipt_data_reused:true,source_review_only:true,python_execution:false,lean_execution:false}};
}