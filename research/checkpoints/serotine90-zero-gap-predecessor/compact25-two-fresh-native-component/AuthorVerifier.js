function verifyCompact25FreshTwoSource(input) {
  const U = new Function(input.utility.body + ";return P196RawDataBytes;")();
  const identify = s => U.rawIdentity(U.utf8Encode(s, U.LIMITS.logical_record_bytes));
  const pin = r => ({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob ?? r.computed_git_blob});
  const stable = x => Array.isArray(x) ? "[" + x.map(stable).join(",") + "]" :
    x && typeof x === "object" ? "{" + Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",") + "}" : JSON.stringify(x);
  const equal = (a,b) => stable(a) === stable(b);
  const results = [];
  const check = (name, ok, detail) => {results.push({name,pass:Boolean(ok),...(detail===undefined?{}:{detail})});};
  const occurrences = (a,b) => a.split(b).length-1;
  check("complete input schema", input.schema === "p196-compact25-fresh2-complete-author-input-v1");
  check("byte utility identity",identify(input.utility.body).computed_git_blob===input.utility.git_blob);
  const files = Object.fromEntries(input.files.map(x=>[x.path,x]));
  check("exact ten selected files",input.files.length===10&&Object.keys(files).length===10);
  for(const row of input.files){
    check("whole bytes "+row.path,equal(pin(identify(row.body)),pin(row.record)));
    check("safe relative path "+row.path,!row.path.startsWith("/")&&!row.path.includes("\\")&&!row.path.split("/").some(x=>x===""||x==="."||x===".."));
  }
  const spec=JSON.parse(files["scope.json"].body),binding=JSON.parse(files["run-binding.inactive.json"].body);
  const code=files["fresh2.py"].body,engine=files["helpers/standalone_gate.py"].body;
  const producer=JSON.parse(input.donors.producer_spec);
  const root=JSON.parse(input.native_parent.root),peer=JSON.parse(input.native_parent.peer),acceptance=JSON.parse(input.native_parent.acceptance);
  check("scope schema",spec.schema==="p196-compact25-two-fresh-modules-spec-v1");
  check("scope2/2/63/6",spec.targets.length===2&&spec.counts.fresh_modules===2&&spec.counts.new_full_endpoints===2&&spec.counts.explicit_arguments===63&&spec.counts.native_stages===6);
  check("no infrastructure",spec.infrastructure.length===0&&spec.counts.infrastructure_compiles===0);
  check("exact25 to27 objects",spec.counts.retained_parent_objects===25&&spec.counts.final_context_objects===27);
  check("complete60 to64 to66 context",spec.counts.retained_parent_context_files===60&&spec.counts.initial_context_files===64&&spec.counts.final_context_files===66);
  check("two source/two replay/two audit",spec.counts.source_compiles===2&&spec.counts.same_object_replays===2&&spec.counts.full_audit_files===2);
  check("zero old native credit",spec.counts.accepted_dependency_compiles===0&&spec.counts.accepted_dependency_replays===0&&spec.counts.canonical_ledger_entries_added===0);
  check("future spec authority NULL",spec.future_compact_authority===null&&spec.future_current_execution===null);
  check("binding inactive",binding.state==="INACTIVE_SOURCE_ONLY_FUTURE_COMPACT25_UNBOUND");
  for(const name of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"])
    check("current binding NULL "+name,binding[name]===null);
  for(const name of ["source_commit","base_commit","run_id","job_id","attempt","artifact_id","archive_record","selection_record","primary_binding_record","selected_files","archive_files","primary_artifact_id","primary_archive_record","root_custody_review"])
    check("compact binding NULL "+name,binding.compact_parent[name]===null);
  check("component provider zero",binding.provider_requests_by_component===0&&spec.provider_requests_by_component===0);
  check("scope binding pin",equal(binding.scope_record,pin(files["scope.json"].record)));
  check("controller binding pin",equal(binding.controller_record,pin(files["fresh2.py"].record)));
  check("literal scope pin in code",code.includes("SPEC = "+JSON.stringify(binding.scope_record)));
  check("same admitted native317",equal(binding.parent,spec.admitted_parent));
  check("parent source/run/job",spec.admitted_parent.source_commit==="103f220a8b01f6adac22aab770041b0fb2965356"&&spec.admitted_parent.run_id===52043087589&&spec.admitted_parent.job_id===160916187701);
  for(const [key,body] of [["acceptance_record",input.native_parent.acceptance],["root_admission_record",input.native_parent.root],["independent_review_record",input.native_parent.peer]])
    check("exact actual317 raw "+key,equal(pin(identify(body)),pin(spec.admitted_parent[key])));
  check("full60 root and independent maps",equal(spec.parent_context,root.retained_context)&&equal(spec.parent_context,peer.final60_context));
  check("full60 acceptance bytes",equal(spec.parent_context,Object.fromEntries(Object.entries(acceptance.final_context_records).map(([p,r])=>[p,pin(r)]))));
  check("parent25 objects count",Object.keys(spec.parent_context).filter(x=>x.endsWith(".olean")).length===25&&Object.keys(spec.parent_context).length===60);
  const expectedModules=[
    "P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourFifteenBitsZero",
    "P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixFifteenThirteenSixthBitZero"
  ];
  const sourcePins=["33a66f183d07ce8a219b345ea4e3015cdb785efc","9004e7b8edf4694d12c615b54ad865fe5803e371"];
  const auditPins=["1c7db0451fd060fa8ec62f8bc21d113a1d06b0cc","ed4f2dc30090563e935726d511e5d5187fad9187"];
  let args=0;
  for(let i=0;i<2;i++){
    const row=spec.targets[i],a=row.full_statements[0],src=files[row.source.path].body,audit=files[row.audit.path].body;
    const original=JSON.parse(input.source_packets[i===0?"full32":"full31"]);
    check("exact module "+i,row.module===expectedModules[i]);
    check("literal selected source "+i,identify(src).computed_git_blob===sourcePins[i]&&row.git_blob===sourcePins[i]);
    check("literal selected audit "+i,identify(audit).computed_git_blob===auditPins[i]);
    check("original author source/audit "+i,original.target.source.computed_git_blob===sourcePins[i]&&original.target.audit.computed_git_blob===auditPins[i]);
    check("original full caller "+i,equal(a.argument_names,original.target.arguments)&&a.explicit_arguments===original.target.arity);
    check("one full source header "+i,occurrences(src,a.public_header+" := by")===1);
    check("one complete audit header "+i,occurrences(audit,a.full_header+a.header_delimiter)===1);
    check("exact at-call "+i,occurrences(audit,a.full_call)===1&&a.full_call.includes("@"+a.endpoint));
    check("all caller arities "+i,a.argument_names.length===a.explicit_arguments&&a.explicit_arguments===[32,31][i]);
    check("source full header unchanged "+i,a.public_header===original.target.full_header.trimEnd());
    check("namespace and declaration "+i,src.includes("namespace "+row.module+"\n")&&a.endpoint.startsWith(row.module+"."));
    check("source axiom print "+i,src.includes("#print axioms "+a.endpoint.split(".").at(-1)));
    check("audit axiom print "+i,audit.includes("#print axioms "+a.endpoint));
    const imports=Array.from(src.matchAll(/^import (\S+)$/gm),m=>m[1]);
    check("exact source imports "+i,equal(imports,row.imports));
    check("only two accepted direct imports "+i,equal(imports,["P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth","P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"]));
    check("no source replaces admitted module "+i,!(row.context_object in spec.parent_context));
    check("correct physical source/object paths "+i,row.context_source===row.module.replaceAll(".","/")+".lean"&&row.context_object===row.module.replaceAll(".","/")+".olean");
    check("source module is still native pending "+i,row.source_native_acceptance===null);
    args+=a.explicit_arguments;
  }
  check("derived total63 arguments",args===63);
  check("three accepted source dependencies",spec.dependency_closure.length===3);
  for(const node of spec.dependency_closure){
    const source=node.module.replaceAll(".","/")+".lean",object=node.module.replaceAll(".","/")+".olean";
    check("accepted source pin "+node.module,equal(node.source,spec.parent_context[source]));
    check("accepted object pin "+node.module,equal(node.object,spec.parent_context[object]));
    check("accepted object source native metadata "+node.module,spec.parent_contract.source_nodes.some(x=>x.module===node.module&&x.git_blob===node.source.git_blob));
  }
  check("R95 manifest literal",spec.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&spec.runtime.regular_file_count===4672);
  check("R95 Foundation literal",spec.dependency_closure[0].object.sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");
  check("R95 runtime descriptor unchanged",equal(spec.runtime,producer.runtime));
  check("unchanged1800/60/30 limits",spec.limits.overall_wall_seconds===1800&&spec.limits.overall_cpu_seconds===1800&&spec.limits.per_audit_wall_seconds===60&&spec.limits.compiler_version_wall_seconds===30);
  check("unchanged8GiB/thread/default stack",spec.limits.virtual_memory_bytes===8589934592&&spec.limits.threads===1&&spec.limits.default_stack_unchanged===true);
  for(const [field,suffix,donor] of [["ENGINE","helpers/standalone_gate.py",input.donors.engine],["EXPORTER","helpers/export_stage_bytes.py",input.donors.exporter],["RUNTIME_HELPER","helpers/exact_r95.py",input.donors.runtime]]){
    check("unchanged helper body "+field,files[suffix].body===donor);
    check("exact executable helper pin "+field,code.includes(field+" = "+JSON.stringify(pin(files[suffix].record))));
  }
  const inherited=["stage","process","compiler_observation","protected_unchanged","context_snapshot","direct_dependencies","child_limits"];
  for(const name of inherited)check("reuse inherited native function "+name,!new RegExp("^    def "+name+"\\(","m").test(code)&&new RegExp("^    def "+name+"\\(","m").test(engine));
  check("literal native FLAGS",engine.includes('FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]'));
  check("no provider call in new component",!/(?:urllib|requests|urlopen|acquire_runtime|acquire_parent|response_parent|runtime_response)\s*[.(]/.test(code));
  check("only inherited local runtime materialization",code.includes("adapter.extract_runtime(runtime_path)")&&!code.includes("adapter.execute("));
  check("six-stage target-only loop",code.includes('for row in self.scope["targets"]:\n            observations = {}')&&code.includes('for kind in ("compile", "replay", "audit"):'));
  check("explicit NEW_SOURCE stage",code.includes('self.stage(number, kind, row, "NEW_SOURCE")'));
  check("same source/audit axiom map",code.includes('observations["compile"] == observations["audit"]'));
  check("strict native version both phases",code.includes('self.observed_compiler("before-native")')&&code.includes('self.observed_compiler("after-native")'));
  check("final all27/all66/sixPASS",code.includes("len(self.objects) == 27 and len(final) == 66")&&code.includes('len(self.stage_records) == 6 and all(r["status"] == "PASS"'));
  check("same parent object epochs",code.includes("self.objects[m] == old for m, old in self.parent_objects.items()")&&code.includes("final[p] == old for p, old in self.parent_snapshot.items()"));
  check("complete final integrity before success",code.indexOf("self.protected_unchanged(full=True)",code.indexOf("    def run(self):"))<code.indexOf('self.status = "TWO_NEW_MODULES_TWO_FULL_ENDPOINTS63_ACCEPTED"'));
  check("remaining budget immediately before success",code.includes('self.remaining()\n        self.status = "TWO_NEW_MODULES_TWO_FULL_ENDPOINTS63_ACCEPTED"'));
  check("raw failure output in finally",code.includes('finally:\n                    self.export("stage", name)'));
  check("same final file parent guard",code.includes('require(object_parent.is_dir() and not object_parent.is_symlink()'));
  check("genuine ledger remains unchanged",code.includes('"whole_genuine_ledger_unchanged": True')&&code.includes('"canonical_ledger_written": False'));
  check("future unavailable authority blocks first",code.indexOf("check_binding(binding, spec)")<code.indexOf("prepared = CompactInput(spec, binding)"));
  check("whole archive before unzip",code.indexOf('self.stream_file(self.archive, b["archive_record"]["bytes"])')<code.indexOf('with zipfile.ZipFile(self.archive, "r")'));
  check("fixed prefix and all compact members",code.includes("set(members) == set(rows) | {selection_name}")&&code.includes('name.startswith(prefix)'));
  check("all byte/SHA/Git member checks",code.includes('g.require_identity(observed, expected, relative)')&&code.includes('valid_pin(expected, name)'));
  check("no unexpected omissions",code.includes("expected_selection == set(relative_rows)")&&code.includes('pin(primary["files"][relative]) == pin(expected)'));
  check("exact full materialized set",code.includes("exact_paths(self.root) == set(self.records)"));
  check("forbid nested archive/interop selection",code.includes('not relative.startswith(("original/", "child/"))'));
  check("safe regular ZIP types/no encryption",code.includes("not info.flag_bits & 1")&&code.includes("(0, stat.S_IFREG, stat.S_IFDIR)"));
  check("ZIP path and directory collision guards",code.includes("g.safe_relative(name)")&&code.includes("not (set(members) & parents) and directories <= parents"));
  check("no overwrite or symlink copy",code.includes("os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW"));
  check("finite compact cap",spec.preparation_limits.archive_cap_bytes===1610612736&&code.includes('total + len(selection_raw) <= self.limits["archive_cap_bytes"]'));
  check("finite preparation deadline",spec.preparation_limits.wall_seconds===900&&code.includes('time.monotonic() - self.started < self.limits["wall_seconds"]'));
  check("parent317 distinct from compact",code.includes('c["artifact_id"] != binding["parent"]["artifact_id"]')&&code.includes('c["primary_artifact_id"] != c["artifact_id"]'));
  check("observed compact PRIMARY custody required",code.includes('primary["status"] == "COMPLETE_OUTPUT_INVENTORY"')&&code.includes('primary["whole317_verified"] is True'));
  check("original raw source gate and job joins",code.includes('source["base_commit"] == b["base_commit"]')&&code.includes('validation["current_job_id"] == b["job_id"]'));
  check("source producer exact record joins",code.includes('source["source_records"][p["controller_path"]]')&&code.includes('source["source_records"][p["spec_path"]]'));
  check("producer hash correct",identify(input.donors.producer_controller).computed_git_blob===spec.compact_producer.controller_record.git_blob);
  check("producer spec hash correct",identify(input.donors.producer_spec).computed_git_blob===spec.compact_producer.spec_record.git_blob);
  check("compact source status values match producer",input.donors.producer_controller.includes(spec.compact_producer.selection_status)&&input.donors.producer_controller.includes(spec.compact_producer.parent_validation_status));
  check("full primary file roots exact",equal(spec.compact_producer.allowed_selected_roots,producer.compact.selected_roots));
  check("fixed producer prefix exact",spec.compact_producer.output_prefix===producer.paths.output_directory+"/");
  check("fixed selector filename exact",spec.compact_producer.selection_member===producer.paths.compact_selection);
  check("raw parent field paths retained",spec.paths.parent_acceptance==="parent-inputs/parent/continuation-acceptance.json"&&spec.paths.genuine_ledger==="parent-metadata/current295-ledger.original.json");
  check("full genuine ledger pin",equal(spec.parent_contract.genuine_current295_ledger,pin(acceptance.whole_genuine_current295_ledger)));
  check("no canonical ledger keys",code.includes('"canonical_replay_key": None')&&code.includes('"canonical_ledger_entries_added": 0')&&code.includes('"trace_synthesized": False'));
  check("complete raw failure and partial objects",code.includes('"partial_object_presence_is_not_acceptance": True')&&code.includes('"accepted_fresh_modules": self.accepted'));
  check("64 bounded raw export files",spec.exporter_limits.raw_export_max_files===64);
  check("source-only qualifications honest",Object.entries(input.qualifications).filter(([k])=>["python_execution","python_ast_execution","lean_execution","provider_acquisition","refs_changed","math_reproof"].includes(k)).every(([,v])=>v===false));
  const inv=input.inverse;
  check("inverse ten pairs",inv.files.length===10&&inv.counts.whole_pairs===10);
  let unchanged=0,created=0,stages=0;
  for(const row of inv.files){
    const short=row.path.slice(input.directory.length+1),selected=files[short];
    check("inverse selected full body "+short,Boolean(selected)&&row.after===selected.body&&equal(row.after_record,selected.record));
    let forward=row.before??"";
    for(const stage of row.stages){
      check("forward span "+short,forward.slice(stage.start_utf16,stage.start_utf16+stage.before.length)===stage.before);
      forward=forward.slice(0,stage.start_utf16)+stage.after+forward.slice(stage.start_utf16+stage.before.length);stages++;
    }
    check("whole forward "+short,forward===row.after);
    let backward=row.after;
    for(const stage of [...row.stages].reverse()){
      check("inverse span "+short,backward.slice(stage.start_utf16,stage.start_utf16+stage.after.length)===stage.after);
      backward=backward.slice(0,stage.start_utf16)+stage.before+backward.slice(stage.start_utf16+stage.after.length);
    }
    check("whole inverse "+short,backward===(row.before??""));
    if(row.before===null)created++;else{unchanged++;check("unchanged supplied copy "+short,row.before===row.after&&equal(row.before_record,row.after_record));}
  }
  check("derived7copies3creations10stages",unchanged===7&&created===3&&stages===10);
  for(const row of inv.component_derivations){
    check("literal donor identity "+row.name,identify(row.donor_body).computed_git_blob===row.donor_git);
    check("literal donor range "+row.name,row.donor_body.slice(row.donor_start_utf16,row.donor_start_utf16+row.exact_text.length)===row.exact_text);
    check("literal selected range "+row.name,code.slice(row.selected_start_utf16,row.selected_start_utf16+row.exact_text.length)===row.exact_text);
  }
  check("fixed member resolution mode",spec.compact_producer.selection_identity_resolution==="FIXED_MEMBER_OF_AUTHENTICATED_COMPACT_ZIP"&&binding.compact_parent.selection_identity_mode===spec.compact_producer.selection_identity_resolution);
  check("no invented selection prehash",binding.compact_parent.selection_record===null);
  check("optional observed pin remains checked",code.includes('if c["selection_record"] is not None:')&&code.includes('valid_pin(c["selection_record"], "observed selection record")'));
  check("selection exact bounded member size",code.includes('len(raw) == info.file_size')&&code.includes('0 <= info.file_size <= self.limits["small_json_bytes"]'));
  check("explicit selection resolution gate",code.includes('c["selection_identity_mode"] == spec["compact_producer"]["selection_identity_resolution"]'));
  check("primary binding still independently pinned",code.includes('valid_pin(c["primary_binding_record"], "primary binding record")')&&code.includes('g.require_identity(primary_record, b["primary_binding_record"]'));
  check("all selected records still join primary",code.includes('pin(primary["files"][relative]) == pin(expected)')&&code.includes('expected_selection == set(relative_rows)'));
  check("initial author228 history preserved",inv.selection_resolution.initial_author228.checks==="405c67e8f6002a7e6764265d71c49e87344bb51f");
  check("literal copied-validator helper alias",occurrences(code,"checked_pin = valid_pin")===1&&code.indexOf("checked_pin = valid_pin")<code.indexOf("    def validate_parent_receipt"));
  check("local helper retains exact validator body",code.includes('def valid_pin(record, label):')&&code.includes('def sha_record(record, label):'));
  check("all three donor helper calls have explicit alias",occurrences(code,"checked_pin(")===3&&code.includes("checked_pin = valid_pin"));
  check("historical undefined-name body retained",inv.helper_alias_correction.historical_controller==="0f6d2fc7fc9ca845605e8cbe17a414223b6594cc"&&inv.helper_alias_correction.historical_author246.checks==="28b932165d9b3e2e7f66eecdb01d3bd31ba40465");
  check("corrected source and binding are exact final pins",identify(code).computed_git_blob==="b4e2995be267cdf4e78021758f8340a33b4337f2"&&identify(files["run-binding.inactive.json"].body).computed_git_blob==="805dd75bd48ac58ed7d474d9cee80fbf94b71a3d");
  const failed=results.filter(x=>!x.pass);
  return {schema:"p196-compact25-two-fresh-source-checks-v1",status:failed.length?"FAIL_SOURCE_ONLY":"PASS_SOURCE_ONLY",
    scope:{new_modules:2,full_endpoints:2,explicit_arguments:63,native_stages:6,retained_objects:25,final_objects:27},
    check_count:results.length,failed_count:failed.length,checks:results,
    qualifications:{future_compact_authority_unbound:true,python_ast_executed:false,native_executed:false,provider_requests:0,ref_updates:0}};
}
