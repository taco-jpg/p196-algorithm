function verifyFull34PostRemaining5Source(input, U) {
  const checks = [];
  const check = (name, ok) => { if (!ok) throw new Error("SOURCE_CHECK_FAILED: " + name); checks.push({name, status:"PASS"}); };
  const eq = (a,b) => U.equalLosslessValues(a,b);
  const ident = s => U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const record = (raw,r) => eq(ident(raw),{bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const contains = (s,parts) => parts.every(x=>s.includes(x));
  check("complete source-only input schema",input.schema==="p196-full34-post-remaining5-complete-source-input-v1");
  check("known byte utility",record(input.byte_utility.raw,input.byte_utility.record)
        && input.byte_utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  check("no runtime/native/provider/fixture operations",Object.values(input.operations).every(x=>x===0));
  const inv=input.inverse.value;
  check("whole inverse identity",record(JSON.stringify(inv,null,2)+"\n",input.inverse.record));
  check("inverse count29/52/68",eq(inv.counts,{pairs:29,stages:52,positions:68,changed_runtime_derivations:5,
        literal_existing_component_files:18,literal_new_host_copies:3,complete_metadata_creations:3}));
  let stages=0,positions=0;
  for (const p of inv.pairs) {
    check("complete before/after byte identities "+p.path,record(p.before.body,p.before.record)&&record(p.after.body,p.after.record));
    let body=p.before.body;
    for (const t of p.stages) {
      if(!eq(ident(body),t.before)||t.offset_units!=="UTF16_CODE_UNITS") throw Error("bad forward stage "+t.label);
      const ps=[...t.positions].sort((a,b)=>a-b);
      if(new Set(ps).size!==ps.length||ps.some((v,i)=>v<0||(i&&v<ps[i-1]+t.old.length)))throw Error("positions");
      for(const at of [...ps].reverse()) {
        if(body.slice(at,at+t.old.length)!==t.old)throw Error("old span "+t.label);
        body=body.slice(0,at)+t.new+body.slice(at+t.old.length);
      }
      if(!eq(ident(body),t.after))throw Error("after span "+t.label);
      stages++;positions+=ps.length;
    }
    check("forward source inverse "+p.path,body===p.after.body);
    for(const t of [...p.stages].reverse()) {
      if(!eq(ident(body),t.after))throw Error("reverse before");
      const ps=[...t.positions].sort((a,b)=>a-b).map((at,i)=>at+i*(t.new.length-t.old.length));
      for(const at of ps.reverse()) {
        if(body.slice(at,at+t.new.length)!==t.new)throw Error("new span "+t.label);
        body=body.slice(0,at)+t.old+body.slice(at+t.new.length);
      }
      if(!eq(ident(body),t.before))throw Error("reverse after");
    }
    check("reverse source inverse "+p.path,body===p.before.body);
  }
  check("exact all positioned totals",stages===52&&positions===68&&inv.pairs.length===29);
  const data=Object.fromEntries(inv.pairs.map(p=>[p.path,p.after]));
  const d="research/checkpoints/serotine90-zero-gap-predecessor/a0-full34-post-remaining5-host";
  const cd="research/checkpoints/serotine90-zero-gap-predecessor/a0-full34-native-component";
  const text=n=>data[d+"/"+n].body;
  const host=text("a0_full34_host.py"),sel=text("compact_companion.py"),workflow=text("workflow.inactive.yml");
  const s=JSON.parse(text("host-spec.json")),binding=JSON.parse(text("run-activation.json"));
  const contract=JSON.parse(text("Contract.json")),closure=JSON.parse(text("ReadClosure.json"));
  const component=JSON.parse(data[cd+"/scope.json"].body),template=JSON.parse(data[cd+"/run-binding.inactive.json"].body);
  const files=input.files;
  check("exact26 runtime references",Object.keys(files).length===26&&Object.entries(files).every(([p,r])=>data[p]&&record(data[p].body,r)));
  check("literal18 existing component files",inv.pairs.filter(p=>p.kind==="LITERAL_EXISTING_COMPONENT_REFERENCE_NO_PUBLICATION_EDIT").length===18
        && inv.pairs.filter(p=>p.path.startsWith(cd+"/")).every(p=>p.before.body===p.after.body&&p.stages.length===0));
  for(const k of ["baseline_index","producer_component","known_component_index","known_component_peer_index","known_component_peer_review","historical_short_root_plan"])
    check("whole immutable supporting source "+k,record(input[k].raw,input[k].record));
  const base=JSON.parse(input.baseline_index.raw);
  check("exact selected remaining5 baseline",input.baseline_index.record.computed_git_blob==="9d8cca54b004e112e292333a97a39ea141ab5ebb");
  check("literal full34 controller/scope/parent helper",s.component.controller.computed_git_blob==="ca84f90bdde5de381222acac8453315bcfb59194"
       &&s.component.spec.computed_git_blob==="59c84b3332703973dd03c252a837763a04d724b5"
       &&s.component.parent_helper.computed_git_blob==="23dae717b3a191fb3300581373dd86eb1bbe8087"
       &&s.component.binding_template.computed_git_blob==="b6f83064ce2be3a83d30e62a45926e4b3bd17ad2");
  check("complete independent648 component bound without rerun",s.component.independent_index==="84c86715fef84742af8391fb6b5d9bbdadadab63"
       &&s.component.independent_review==="b8eedf5ad06d7662fc1733d0bd2ec31d003c7451"&&s.component.independent_checks===648
       &&JSON.parse(input.known_component_peer_review.raw).status==="PASS_FULL34_SOURCE_ONLY_CURRENT_EXECUTION_UNBOUND");
  check("future parent execution remains NULL",["source_commit","base_commit","run_id","job_id","attempt","regular_files","primary_payload_files",
       "primary_binding_record","root_custody_review","root_custody_review_record","root_native_admission","independent_native_review",
       "observed_host_status","observed_attempt_present","observed_native_attempt_record","observed_attempt_status",
       "observed_acceptance_present","observed_acceptance_record","observed_acceptance_status"].every(k=>s.parent[k]===null)
       &&Object.values(s.parent.artifact).every(v=>v===null));
  check("current activation and execution remain NULL",Object.values(s.future).every(v=>v===null)
       &&["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"].every(k=>binding[k]===null)
       &&binding.state==="INACTIVE_SOURCE_ONLY");
  check("known genuine349 mathematical parent literal",eq(s.accepted_next18,component.accepted_next18_requirement.bound_parent)
       &&eq(s.accepted_next18,template.accepted_next18)
       &&s.accepted_next18.root_admission_record.git_blob==="3d16ce659a013504553e4b594dd2531a136f3ecd"
       &&s.accepted_next18.independent_review_record.git_blob==="af055d51611849b9d1dc484f0ca585973eaf4b85"
       &&s.accepted_next18.object_record.git_blob==="dd99a181792b2bd43eccdb0e85727d3ab48fae43");
  check("strict native scope2/2/34/6",eq(s.component.unchanged_scope,{new_modules:2,full_endpoints:2,explicit_arguments:34,native_stages:6})
       &&component.counts.fresh_modules===2&&component.counts.new_full_endpoints===2&&component.counts.explicit_arguments===34
       &&component.counts.native_stages===6);
  check("strict25/60 plus accepted2 gives27/66 then70/72",s.counts.base_objects===25&&s.counts.base_context_files===60
       &&s.counts.parent_objects===27&&s.counts.parent_context_files===66&&s.counts.initial_context_files===70
       &&s.counts.final_objects===29&&s.counts.final_context_files===72);
  check("1200 group and zero prior; literal1800 recorded limits",eq(s.component.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})
       &&s.component.native_prior_debits.wall_seconds===0&&s.component.native_prior_debits.cpu_seconds===0
       &&eq(s.native_limits,component.limits)&&s.native_limits.overall_wall_seconds===1800&&s.native_limits.overall_cpu_seconds===1800
       &&s.native_limits.virtual_memory_bytes===8589934592&&s.native_limits.one_cpu===true&&s.native_limits.threads===1
       &&s.native_limits.per_audit_wall_seconds===60&&s.native_limits.cleanup_wall_seconds===3);
  check("no extra supplier/native actions",["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits",
       "remaining5_objects_installed","infrastructure_compiles","canonical_ledger_entries_added","historical_archive_requests"].every(k=>s.counts[k]===0));
  check("exact local compact320 authority and no old endpoint",s.compact_parent.artifact.id===17951617177
       &&s.compact_parent.artifact.bytes===622486777&&s.compact_parent.selection_record===null
       &&s.forbidden_artifact_ids.includes(17951617177)&&s.forbidden_artifact_ids.includes(17964920078));
  check("future primary only; no companion assumption",s.parent.archive_role==="FUTURE_REMAINING5_PRIMARY_WITH_EXACT_RETAINED_ACTUAL349"
       &&contract.future_parent.no_companion_assumption===true&&contract.future_parent.producer1024_companion_limit_unchanged===true);
  check("exact logical roots and one retained archive",s.parent.output_prefix==="p196-original18-remaining5-post-next18-evidence/"
       &&s.parent.nested_next18_member==="original/current-next18-primary.zip"
       &&s.parent.parent_snapshot_prefix==="parentNext18/"
       &&s.derived_archive.original_member===s.parent.output_prefix+s.parent.nested_next18_member);
  check("old349 whole archive identity never relabelled",s.accepted_next18.carrier.artifact_id===17964920078
       &&s.accepted_next18.carrier.archive_record.bytes===2178043270
       &&s.accepted_next18.carrier.archive_record.sha256==="dfcafa010b1ac0360c66a40672ee4ccd6bef080c98ec27c9e0ba0d232ca66b48"
       &&contains(host,['{k:nested_record[k] for k in ("bytes","sha256")} == known["carrier"]["archive_record"]',
          'whole_next18_carrier_custody=str(self.out/self.spec["paths"]["derived_next18_archive"])']));
  check("actual inherited request/ZIP implementation unchanged",record(text("helpers/custody_transport.py"),s.transport)
       &&s.transport.computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5");
  check("nullable authority gate precedes all current requests",contains(host,[
       'require_future_parent_ready(spec)\n    workspace, tmp', 'require_future_parent_ready(self.spec)\n        token',
       'self.current_job(token)\n        path = self.acquire(token)\n        self.authenticate_remaining5_primary(path)\n        self.execute_component()',
       'type(p[name]) is str and re.fullmatch("[0-9a-f]{40}",p[name])',
       'art["id"] not in spec["forbidden_artifact_ids"]']));
  check("whole safe ZIP bijection and full ordered rehash",contains(host,[
       'set(members) == {prefix+name for name in files} | {binding_name}',
       'expanded_bytes == sum(info.file_size for info in members.values())',
       'for name in sorted(files,key=lambda x:members[prefix+x].header_offset):',
       'self.stream_member(archive,members[prefix+name],files[name],destination)']));
  check("complete carried349 snapshot projection exact",contains(host,[
       '{name for name in files if name.startswith(retained_prefix)} == set(old_selected)',
       'validation["materialized_original_records"] == original_rows',
       'expected_record(files[member],projected(row["record"]),"actual349 original "+relative)']));
  check("future success/failure preserved with no mathematical credit",contains(host,[
       'observed_host_status','Observed absent remaining5 original is present',
       'A failed remaining5 run cannot be relabelled',
       '"mathematical_credit_used_by_full34":0,"objects_installed_into_full34":0']));
  check("known38 originals are exact35 plus binding plus Root/peer",Object.keys(s.accepted_next18.evidence_members).length===35
       &&s.accepted_next18_input.files===38&&contains(host,[
       'actual == set(records) and len(records) == inp["files"] == 38',
       'for relative,row in known["evidence_members"].items():',
       'new_bytes(root/"authority/carrier-binding.original.json",raw,root,readonly=True)']));
  check("component Root binding keeps accepted349 authority literal",contains(host,[
       'binding["accepted_next18"] == self.spec["accepted_next18"]',
       'binding["compact_parent"] == self.scope["accepted_next18_requirement"]["bound_compact_parent"]',
       'state="ROOT_BOUND_ACCEPTED_NEXT18_PARENT27_FOR_FULL34"',
       'self.component.check_binding(binding,self.scope)']));
  check("unchanged native component invoked once after physical preparation",contains(host,[
       'prepared = self.component.CompactInput(self.scope, binding)',
       'prepared.authenticate().materialize_runtime()',
       'gate = self.component.AZeroFullConsumers(self.scope, self.scope_raw, binding, bound_raw, prepared)',
       'gate.run()','gate.close_receipt(failure)','self.component_closed = True']));
  check("only three effective binding substitutions",contains(host,[
       'binding.update(input_root=str(prepared.root), runtime_root=str(prepared.runtime),',
       'whole_current_carrier_custody=str(prepared.archive))']));

  const parse=Function("return ("+input.python_function_parser+");")();
  const fn=(raw,name)=>{const rows=parse(raw).filter(x=>x.name===name);if(rows.length!==1)throw Error("ambiguous function "+name);return rows[0].body;};
  const beforeHost=inv.pairs.find(p=>p.path===d+"/a0_full34_host.py").before.body;
  const oldCollect=fn(beforeHost,"collect"),oldClose=fn(beforeHost,"close"),oldAuth=fn(beforeHost,"authenticate_post_next18");
  const newAuth=fn(host,"authenticate_remaining5_primary"),newCollect=fn(host,"collect"),newClose=fn(host,"close");
  const dictionaryKeys=body=>new Set([...body.matchAll(/["']([A-Za-z_][A-Za-z0-9_]*)["']\s*:/g)].map(m=>m[1]));
  const reads=(body,name)=>[...new Set([...body.matchAll(new RegExp("\\b"+name+"\\[\\\"([A-Za-z_][A-Za-z0-9_]*)\\\"\\]","g"))].map(m=>m[1]))];
  for(const [label,reader,variable,producer] of [
      ["remaining5 primary binding",newAuth,"binding",oldCollect],
      ["remaining5 host result",newAuth,"result",oldClose],
      ["remaining5 accepted349 validation",newAuth,"validation",oldAuth],
      ["new selector primary binding",sel,"binding",newCollect],
      ["new selector host result",sel,"result",newClose],
      ["new selector parent validation",sel,"validated",newAuth]]) {
    const keys=dictionaryKeys(producer),names=reads(reader,variable);
    const expanded=new Set([...keys,"source_commit","base_commit","run_id","job_id","attempt"]);
    check("literal producer dictionary correspondence "+label,names.length>0&&names.every(k=>expanded.has(k)));
  }
  check("unchanged byte utility and safe-record loaders",fn(host,"verified_module")===fn(beforeHost,"verified_module")
        &&fn(host,"complete_record")===fn(beforeHost,"complete_record"));
  const retirement=fn(host,"retire_derived_next18");
  check("only derived349 copy can be retired after native closure",contains(retirement,[
       'target = self.out/self.spec["paths"]["derived_next18_archive"]',
       'self.remaining5_authenticated and self.nested_record is not None',
       '(self.gate is None or self.component_closed)',
       'expected_record(outer,self.archive_record',
       'expected_record(rec,self.nested_record',
       'before.st_nlink == 1','target.unlink()',
       '"original_payload_deleted":False','"retained_in_primary_output"']));
  check("derived retirement failure retains diagnostic custody",contains(retirement,[
       'RETAINED_DIAGNOSTIC_COPY_NO_DELETION','AUTHENTICATED_DERIVED_COPY_RETIRED_ORIGINAL_STILL_IN_WHOLE_PARENT',
       'except BaseException as error:','self.spec["derived_archive"]["provenance_receipt"]']));
  check("finite archive and materialization caps",s.limits.parent_max_archive_bytes===5368709120
       &&s.limits.parent_expanded_bytes===5368709120&&s.limits.parent_zip_entries===8192
       &&s.limits.materialized_parent_selected_bytes===1610612736&&s.limits.collection_total_bytes===10737418240
       &&s.limits.collection_file_limit===8192&&s.limits.collection_wall_seconds===600
       &&s.limits.download_wall_seconds===900&&s.limits.derived_retirement_wall_seconds===120);
  check("single custody relocation of all three owned trees",contains(newCollect,[
       '("input", "materialized_input_directory", "materialized_input_output")',
       '("child", "child_work_directory", "child_directory")',
       '("accepted27", "accepted_next18_input_directory", "accepted_next18_input_output")',
       'os.rename(path, target)','fallback.append(str(path))',
       '"collector_provider_requests":0,"collector_native_processes":0',
       '"native_acceptance_claimed_by_collector":False']));
  check("all original49 member map retained",input.native_raw_members.length===49
       &&new Set(input.native_raw_members).size===49
       &&eq(input.native_raw_members,contract.original_export.native_success_members)
       &&eq(input.native_stages,contract.native.stages)&&input.native_stages.length===6
       &&input.native_stages.filter(x=>x.kind==="audit").every(x=>x.explicit_audit_arguments===17&&x.full_endpoint_count===1));
  check("whole original49 names match literal native producer",input.native_raw_members.includes("full34-parent27-validation.json")
       &&input.native_raw_members.includes("full34-acceptance.json")&&input.native_raw_members.includes("attempt-result.json")
       &&contains(data[cd+"/a0_full34.py"].body,['"full34-parent27-validation.json"','"full34-acceptance.json"','"attempt-result.json"']));
  const ex=s.host_binding_export,exporter=fn(host,"export_original_component_bindings");
  check("two current bindings separate from49",ex.prefix==="FULL34_HOST_BINDING"
       &&ex.schema==="p196-full34-host-original-component-bindings-export-v1"
       &&eq(ex.members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"])
       &&ex.maximum_files===2&&ex.first_transfer_id===8600000000&&ex.chunk_raw_bytes===12288
       &&ex.chunk_base64_bytes===16384&&ex.per_file_bytes===1048576&&ex.total_original_bytes===2097152
       &&ex.console_bytes===4194304&&ex.wall_seconds===20&&ex.native_raw_members_added===0);
  check("binding export is literal complete bytes with absent originals unsynthesized",contains(exporter,[
       'missing.append(member)','file_record(path, cfg["per_file_bytes"], keep=True, tick=remaining)',
       'require(identity(raw) == record','base64.b64encode(part).decode("ascii")',
       'emit("BEGIN", header)','emit("COMPLETE", {**header, "status": "COMPLETE_ORIGINAL_BYTES"})',
       '"native_acceptance_claimed": False','"missing_originals_synthesized": 0']));
  check("binding exports precede large collection hashes",newCollect.indexOf("export_original_component_bindings(spec, out)")
       <newCollect.indexOf("for directory, dirs, names in os.walk(out"));
  check("optional companion has independent bounded caps",s.companion.optional===true
       &&s.companion.max_files===2048&&s.companion.max_selected_bytes===1610612736
       &&s.companion.maximum_upload_roots===9&&s.companion.maximum_upload_path_bytes===4096
       &&s.companion.overflow_omits_entire_companion===true&&s.companion.include_hidden_files===true
       &&s.companion.copies===0&&s.companion.hardlinks===0);
  check("all selected parent bytes retained or whole companion omitted",contains(sel,[
       '{name for name in files if name.startswith(parent_prefix)} == set(expected_parent)',
       'Omit entire optional companion rather than truncate',
       '"whole349_is_retained_inside_primary_parent_archive":True,"whole349_is_in_this_companion":False',
       'not any(name.startswith(("original/","derived/","input/","accepted27-input/")) for name in selected_names)']));
  check("short literal upload roots with actual filesystem equality",contains(sel,[
       'len(upload_relative) == len(set(upload_relative)) <= spec["companion"]["maximum_upload_roots"] == 9',
       'spec["companion"]["maximum_upload_path_bytes"] == 4096',
       '"no_glob_or_suffix_matching":True,"no_per_file_action_argument_list":True',
       'os.walk(root,followlinks=False)',
       'matched == set(physical) and len(matched) == len(selected)+1']));
  check("no companion mutation of source/native custody",contains(sel,[
       '"provider_requests":0,"native_processes":0','"native_acceptance_claimed_by_selector":False',
       'PRIMARY_UPLOAD_OUTCOME','Complete primary upload must succeed first']));
  check("workflow has fixed pins before intake",contains(workflow,[
       data[d+"/a0_full34_host.py"].record.computed_git_blob,
       data[d+"/host-spec.json"].record.computed_git_blob,
       data[d+"/compact_companion.py"].record.computed_git_blob,
       'a0_full34_host.py preflight','a0_full34_host.py run',
       'persist-credentials: false','contents: read','actions: read',
       'timeout-minutes: 90','cancel-in-progress: false']));
  check("always preserve primary and four fallback upload roots",contains(workflow,[
       'if: always()','a0_full34_host.py collect',
       '${{ runner.temp }}/p196-a0-full34-post-remaining5-evidence',
       '${{ runner.temp }}/p196-a0-full34\n',
       '${{ runner.temp }}/p196-a0-full34-compact25-input',
       '${{ runner.temp }}/p196-a0-full34-parent27-input','include-hidden-files: true']));
  check("optional upload cannot affect native or primary outcome",contains(workflow,[
       "always() && steps.primary.outcome == 'success'",
       "steps.compact.outputs.selected == 'true'",'continue-on-error: true',
       'path: ${{ steps.compact.outputs.paths }}'])
       &&workflow.indexOf("Upload complete primary custody")<workflow.indexOf("Select bounded companion"));
  check("actual hosted syntax preflight before provider but not executed here",contains(host,[
       'ast.parse(own_raw.decode("utf-8"), filename="a0_full34_host.py")',
       'ast.parse(selector_raw.decode("utf-8"), filename="compact_companion.py")'])
       &&input.operations.python_AST_execution===0);
  check("exact closure26 and three sparse patterns",closure.current_required_runtime_paths===26
       &&closure.existing_component_runtime_paths===18&&closure.new_host_runtime_paths===8
       &&eq([...closure.required_runtime_paths].sort(),Object.keys(files).sort())
       &&eq(closure.required_runtime_records,files)&&closure.sparse_patterns.length===3);
  check("all runtime paths covered by literal sparse patterns",Object.keys(files).every(p=>
       closure.sparse_patterns.some(root=>("/"+p).startsWith(root))));
  check("exact two activation paths",eq(closure.exact_activation_paths,[
       ".github/workflows/serotine90-a0-full34-post-remaining5.yml",d+"/run-activation.json"]));
  check("complete source contract identities",eq(contract.current_runtime,files)
       &&contract.existing_component_runtime_files===18&&contract.new_host_runtime_files===8&&contract.total_runtime_files===26
       &&contract.status==="SOURCE_ONLY_CURRENT_PARENT_AND_EXECUTION_UNBOUND");
  for(const [key,file] of [["contract","Contract.json"],["closure","ReadClosure.json"],["notes","Notes.md"]])
    check("metadata original identity "+key,record(text(file),input.metadata[key]));
  check("no prior suite or native/output verifier invocation",Object.values(contract.operations).every(v=>v===0)
       &&contract.original_export.actual_verifier_invocations===0&&contract.original_export.synthetic_success_fixtures===0);
  return {
    schema:"p196-full34-post-remaining5-source-checks-v1",
    status:"PASS_SOURCE_ONLY_FUTURE_PARENT_AND_EXECUTION_UNBOUND",
    checks_count:checks.length,checks,
    selected_runtime:Object.fromEntries(["a0_full34_host.py","host-spec.json","compact_companion.py","workflow.inactive.yml","run-activation.json"]
       .map(n=>[n,data[d+"/"+n].record])),
    inverse:input.inverse.record,counts:inv.counts,
    unchanged_component:{index:"572d937f1f6dda8ff3bd731098baf971a8a963df",peer_index:"84c86715fef84742af8391fb6b5d9bbdadadab63",native_stages:6,full_endpoints:2,explicit_arguments:34},
    native_originals:49,separate_current_bindings:2,runtime_paths:26,
    current_parent_authority:null,current_execution:null,
    operations:input.operations,
    qualifications:["Text/source/data checks only; Python AST preflight is implemented but not executed here.",
      "No original/provider/archive/native/actual-verifier/synthetic-success invocation.",
      "Future remaining5 primary and complete pinned custody review must be bound before any request.",
      "Whole accepted349 archive is carried inside that future primary; no historical endpoint reopen.",
      "The original349 mathematical authority and original epochs remain distinct from new restore fingerprints."]
  };
}
