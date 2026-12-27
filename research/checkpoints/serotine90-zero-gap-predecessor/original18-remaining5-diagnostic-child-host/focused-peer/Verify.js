function verifyRemainingFiveAdapter(combined) {
  const amendment=combined.amendment, input=combined.base_input;
  const U=Function(input.utility+";return P196RawDataBytes;")();
  const checks=[];
  const need=(name,value)=>checks.push({name,pass:Boolean(value)});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const id=s=>U.rawIdentity(U.utf8Encode(s));
  const files=Object.fromEntries(input.inverse.files.map(r=>[r.name,{...r}]));
  for(const row of amendment.complete_pairs) {
    need("amendment complete predecessor "+row.name,files[row.name].after===row.before && same(id(row.before),row.before_identity));
    need("amendment complete successor "+row.name,same(id(row.after),row.after_identity));
    files[row.name].after=row.after; files[row.name].after_identity=row.after_identity;
  }
  const H=files["remaining5_host.py"].after, C=files["continuation_control.py"].after;
  const O=files["continuation_control.py"].before,G=input.donors.standalone;
  const S=JSON.parse(files["host-spec.json"].after), P=JSON.parse(files["continuation-spec.json"].after);
  const Q=JSON.parse(input.donors.scope), B=JSON.parse(files["run-activation.json"].after);
  const W=files["workflow.inactive.yml"].after, R=input.donors.runtime_helper,D=input.donors.diagnostic_controller;
  function fn(s,name) {
    const lines=s.split("\n"),start=lines.findIndex(x=>new RegExp("^\\s*def "+name+"\\(").test(x));
    if(start<0)throw Error("Missing function "+name);
    const indent=lines[start].match(/^\s*/)[0].length;
    let end=start+1;
    while(end<lines.length&&(!lines[end].trim()||lines[end].match(/^\s*/)[0].length>indent))end++;
    return lines.slice(start,end).join("\n").trimEnd();
  }
  const pins={"remaining5_host.py":"183caf4d5f500df5a7ebbebc5f249050b7bb1d57","host-spec.json":"06b5c2c591b164bb0bd3c816308f04f0007eb4e3","continuation_control.py":"cf267aa9eeedf6fc4de3f271e646c4324a266130","workflow.inactive.yml":"e2865639b3a9135ba576b80b445f664e1b016ff4","run-activation.json":"7da47a6a5e5ad264ddd161550b467f93a40bfa59","continuation-spec.json":"38e28ad03aec5b47642ab1ced6e25f57e46457bf","export_stage_bytes.py":"690777b2d99c3ea6284581dbe5f4f1c423d58e91"};
  for(const [name,pin] of Object.entries(pins))need("selected complete body "+name,id(files[name].after).computed_git_blob===pin);
  let stages=0;
  for(const row of input.inverse.files) {
    let text=row.before===null?"":row.before;
    for(const step of row.stages) {
      if(step.before!==null&&!same(id(text),step.before))throw Error("forward identity "+row.name);
      if(text.slice(step.offset_utf16,step.offset_utf16+step.old_text.length)!==step.old_text)throw Error("forward span "+row.name);
      text=text.slice(0,step.offset_utf16)+step.new_text+text.slice(step.offset_utf16+step.old_text.length);
      if(!same(id(text),step.after))throw Error("forward result "+row.name);
      stages++;
    }
    need("complete forward "+row.name,text===row.after);
    for(const step of [...row.stages].reverse()) {
      if(text.slice(step.offset_utf16,step.offset_utf16+step.new_text.length)!==step.new_text)throw Error("inverse span "+row.name);
      text=text.slice(0,step.offset_utf16)+step.old_text+text.slice(step.offset_utf16+step.new_text.length);
    }
    need("complete inverse "+row.name,text===(row.before===null?"":row.before));
  }
  need("seven pairs and24 positioned stages",input.inverse.files.length===7&&stages===24);

  for(const [name,pin] of Object.entries({standalone:"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",scope:"821468971a2d208f998f649fda832922410da6ca",runtime_helper:"9508f5a49a780be7e3a6f3bc698c6cf46ebae62c",diagnostic_controller:"70f5e0b2796d6cabaefbd4f1403ab0d5fe9c8d09"}))need("frozen donor "+name,id(input.donors[name]).computed_git_blob===pin);
  need("parent remains unknown",["source_commit","base_commit","run_id","job_id","attempt","payload_files","regular_files","root_diagnostic_review"].every(k=>S.parent[k]===null));
  need("parent artifact stays NULL",Object.values(S.parent.artifact).every(x=>x===null));
  need("parent raw receipt pins stay NULL",["bytes","sha256","computed_git_blob"].every(t=>S.parent.binding[t]===null)&&["transport_result","raw_export_index"].every(k=>S.parent[k].record===null));
  need("85e decision and effective scope stay NULL",S.source_decision===null&&S.effective_scope===null);
  need("inactive activation",B.state==="INACTIVE_SOURCE_ONLY"&&["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"].every(k=>B[k]===null));
  need("bound guard before current environment",fn(H,"source_preflight").indexOf("require_bound(spec)")<fn(H,"source_preflight").indexOf("current_environment(spec)"));
  need("exact inactive state",S.state==="INACTIVE_AWAITING_ACTUAL_DIAGNOSTIC_CARRIER_AND_REVIEWED_STAGE12_SOURCE");
  need("reviewed decision bound to diagnostic",H.includes('choice["diagnostic_review"] == p["root_diagnostic_review"]'));
  need("historical302 object unchanged",same(S.original302,P.original302));
  need("native limits literal",same(S.native_limits,Q.limits));
  need("historical native limits carried",Object.keys(Q.limits).every(k=>P.limits[k]===Q.limits[k]));
  need("native budgets unchanged",Q.limits.overall_wall_seconds===1800&&Q.limits.overall_cpu_seconds===1800&&Q.limits.per_audit_wall_seconds===60&&Q.limits.compiler_version_wall_seconds===30&&Q.limits.virtual_memory_bytes===8589934592&&Q.limits.one_cpu===true&&Q.limits.threads===1&&Q.limits.default_stack_unchanged===true);
  need("pin closure",S.frozen.continuation.computed_git_blob===pins["continuation_control.py"]&&H.includes('SPEC_GIT = "'+pins["host-spec.json"]+'"')&&B.spec_git_blob===pins["host-spec.json"]&&B.controller_git_blob===pins["remaining5_host.py"]&&B.workflow_git_blob===pins["workflow.inactive.yml"]);
  need("workflow pin closure",W.includes(pins["remaining5_host.py"])&&W.includes(pins["host-spec.json"]));
  need("fixed five modules",Q.targets.slice(1).length===5);
  need("six endpoints/86 arguments",Q.targets.slice(1).reduce((n,r)=>n+r.full_statements.length,0)===6&&Q.targets.slice(1).reduce((n,r)=>n+r.full_statements.reduce((a,e)=>a+e.explicit_arguments,0),0)===86);
  need("fixed retained20/final25",S.counts.retained_objects===20&&S.counts.final_objects===25);
  need("stage12 through26",S.counts.first_stage===12&&S.counts.last_stage===26&&S.counts.native_stages===15&&C.includes("number = 11")&&C.includes("number == 26 and len(self.stage_records) == 15"));

  const oldNative=fn(O,"run"),newNative=fn(C,"run");
  const expectedNative=oldNative.replace('"whole_original302_archive": self.carrier_record,','"whole_current_diagnostic_carrier": self.carrier_record,\n                "historical_original302_archive": spec["original302"]["artifact"],');
  need("native run changed only carrier description",newNative===expectedNative);
  for(const name of ["require","git_identity","load_exact","load_spec","byte_view","check_time","read","__init__","_export","process","stage","compiler_observation","close_receipt"])need("literal inherited continuation function "+name,fn(O,name)===fn(C,name));
  need("historical eleven-stage validation suffix literal",fn(O,"validate_materialized_original").slice(fn(O,"validate_materialized_original").indexOf("    attempt, _, _ = read"))===fn(C,"validate_materialized_original").slice(fn(C,"validate_materialized_original").indexOf("    attempt, _, _ = read")));
  const v=fn(C,"validate_materialized_original");
  need("virtual exact two-name set",v.includes('virtual = {p["retained_runtime_zip"], p["retained_original295_zip"]}')&&v.includes("set(archive_records) == virtual"));
  need("202 physical plus2 virtual",S.original302.payload_files===203&&S.original302.regular_files_including_binding===204&&v.includes('expected_members = (set(host["files"]) | {p["host_binding"]["member"]}) - virtual')&&v.includes('len(actual_members) + 2 == p["regular_files_including_binding"]'));
  need("virtual actual Git schema projected",v.includes("g.require_identity(byte_view(rec), expected, member)")&&v.includes('g.require_identity(byte_view(archive_records[p["retained_original295_zip"]]),'));
  need("virtual records excluded from physical protected map",v.includes('if member in virtual:\n            rec = archive_records[member]\n            g.require_identity(byte_view(rec), expected, member)\n        else:\n            path = g.regular_path(root, member)\n            rec = g.file_record(path, maximum)\n            g.require_identity(rec, expected, member)\n            protected[str(path)] = rec'));
  need("complete payload byte accounting",v.includes('total += rec["bytes"]')&&v.includes('total <= spec["limits"]["parent_total_file_bytes"]')&&v.includes('nonarchive <= spec["limits"]["parent_nonarchive_bytes"]'));
  need("whole genuine295 ledger retained",v.includes('protected[str(g.regular_path(root, ledger["member"]))]')&&S.original302.current295_ledger.record.bytes===16516);
  need("outer/current distinct from302",C.includes('custody["artifact_id"] == parent["artifact"]["id"]')&&C.includes('b["continuation302"]["historical_original302_artifact_id"]')&&C.includes('spec["original302"]["artifact"]["id"]'));
  need("whole carrier remains physical",G.includes('self.carrier_path = regular_path(carrier_root, custody["relative_path"])')&&G.includes('file_record(self.carrier_path, old["bytes"]) == old'));
  need("final protected file check retained",C.includes("self.protected_unchanged(full=True)")&&G.includes("for name, old in self.protected_inputs.items():"));
  need("original source/objects materialized only after byte authentication",H.indexOf("self.authenticate_parent_and_original(archive)",H.indexOf("    def run(self):"))<H.indexOf("self.materialize_inputs()",H.indexOf("    def run(self):")));

  const inputPaths=[...Q.exact_input_texts.map(x=>x.path),Q.current291.ledger_input,...Q.source_nodes.map(x=>x.input_path),...[...Q.infrastructure,...Q.targets].map(x=>x.audit_input),...Q.accepted_dependencies.map(x=>x.object_input)];
  need("58 exact ordinary input paths",inputPaths.length===58&&new Set(inputPaths).size===58&&inputPaths.every(p=>!p.endsWith(".zip")));
  need("runtime requires4672 files",S.runtime.regular_file_count===4672&&R.includes("regular == rt[\"regular_file_count\"] == 4672"));
  need("runtime adapter provides extraction attributes",["adapter.spec =","adapter.runtime, adapter.scope, adapter.g =","adapter.archive_record =","adapter.out =","adapter.counts =","adapter.remaining =","adapter.event ="].every(x=>fn(H,"materialize_runtime").includes(x)));
  need("runtime extraction calls no network method",fn(H,"materialize_runtime").includes("adapter.extract_runtime(self.original_runtime_zip)")&&!/\.acquire_runtime\(|\.runtime_response\(/.test(H));
  need("runtime receipt records zero new runtime requests",H.includes('adapter.counts = {"runtime_archive_endpoint_request_attempts": 0}')&&R.includes('self.counts["runtime_archive_endpoint_request_attempts"]'));
  need("outer download uses only bound newparent",fn(H,"response_parent").includes('self.spec["parent"]["artifact"]["id"]'));
  need("old provider IDs blocked",S.forbidden_new_artifact_ids.includes(S.original302.artifact.id)&&S.forbidden_new_artifact_ids.includes(S.runtime.artifact_id));
  need("parent whole identity checked",H.includes('total == art["bytes"] and digest.hexdigest() == art["sha256"]')&&H.includes('self.archive_record["sha256"] == art["sha256"]'));
  need("all outer members authenticated",H.includes('self.parent_files[name] = self.stream_member(outer, info, expected, destination)')&&H.includes('set(members) == set(binding["files"]) | {p["binding"]["member"]}'));
  need("all original302 members authenticated",H.includes('self.original_files[name] = rec')&&H.includes("len(self.original_files) == 204"));
  need("nested302 view stays in outer",H.includes('with outer.open(members[p["original302_member"]], "r") as original_stream:')&&H.includes('with zipfile.ZipFile(view, "r") as inner:'));
  need("nested295 bytes stay virtual",fn(H,"authenticate_original_members").includes('"Wrong specified bytes/SHA256 of whole original295")\n                    destination = None'));
  need("runtime ZIP sole extracted archive",fn(H,"authenticate_original_members").includes("destination = self.original_runtime_zip"));

  need("live virtual map and token gate",C.includes("self.remaining, archive_records)")&&C.includes('authority["token"] is LIVE'));
  need("failed object is excluded",C.includes('"partial_failed_object_admitted": False')&&C.includes('require(set(attempt["present_output_objects"]) == set(p["retained_output_objects"])'));
  need("only remaining-five native rows",C.includes('classification == "NEW_SOURCE" and row["module"] in {')&&C.includes('self.scope["targets"][1:]'));
  need("exact two-record source overlay",H.includes('selected == expected, "Effective scope is not the exact two-record source overlay"')&&H.includes('target = expected["targets"][1]'));
  need("imports/audits/full types retained",H.includes('imports == target["imports"]')&&C.includes('row["audit"] == chosen["audit"]')&&C.includes('row["full_statements"] == chosen["full_statements"]'));
  need("accepted prefix never rerun",S.counts.current_retained_prefix_compiles===0&&S.counts.current_retained_prefix_replays===0&&S.counts.current_retained_prefix_audit_runs===0);
  need("no canonical ledger synthesis",S.counts.ledger_entries_added===0&&C.includes('"canonical_ledger_entries_added": 0')&&G.includes('"Synthetic Lake/ledger file appeared"'));
  need("complete same-object final epoch",C.includes('all(self.objects[m] == rec for m, rec in self.retained_objects.items())')&&C.includes('len(self.objects) == 25'));
  need("owned process inherited",fn(C,"process").includes("return super().process(name, command, stage_limit)")&&G.includes("os.killpg")&&G.includes("residual_group_after_leader_exit"));
  need("final native budget checked",C.includes('self.remaining()\n            self.status = "FIVE_REMAINING_MODULES_SIX_FULL_ENDPOINTS_ACCEPTED_WITH_RETAINED302_PREFIX"'));
  need("raw streams and failure child retained",H.includes("gate.raw_exporter.collect_existing()")&&H.includes("os.rename(child, target)")&&W.includes("p196-original18-standalone"));

  need("counts read before multi-GB collection",fn(H,"collect").indexOf("events = sorted")<fn(H,"collect").indexOf("for directory, dirs, names in os.walk"));
  need("collector does not claim native acceptance",H.includes('"native_acceptance_claimed_by_collector": False'));
  need("isolated noncancelling workflow",W.includes("cancel-in-progress: false")&&W.includes("timeout-minutes: 60"));
  need("only two activation paths",H.includes("Activation must change exactly two paths")&&S.workflow.activation_paths===2);
  need("direct continuation native entry disabled",fn(C,"main").includes("direct native entry is disabled"));
  const producerBinding=fn(D,"collect"),producerResult=fn(D,"close");
  const bindingKeys=["schema","status","source_commit","run_id","attempt","custody_errors","unverified_diagnostic_files","file_count","files","current_request_counts_known","current_request_counts","prior_connector_requests","combined302_requests","whole_original302_member","whole_original302_verified","unverified_partial_member","original_acquisitions_by_collector","native_processes","native_acceptance","original_r95_295_291_requests","every_original_member_remains_in_complete_original_zip"];
  need("diagnostic binding consumed fields exist in exact producer",bindingKeys.every(k=>producerBinding.includes('"'+k+'"')));
  need("diagnostic result consumed fields exist",["schema","status","source_commit","base_commit","run_id","job_id","attempt","native_processes","native_acceptance","current_request_counts","all_originals_remain_in_output","whole_original_record"].every(k=>producerResult.includes('"'+k+'"')));
  const sample=id(H), projected={bytes:sample.bytes,sha256:sample.sha256,git_blob:sample.computed_git_blob};
  const strict=(actual,expected)=>actual.bytes===expected.bytes&&actual.sha256===expected.sha256&&actual.git_blob===(expected.git_blob||expected.computed_git_blob);
  need("old computed-Git actual schema fails strict Git comparison",!strict(sample,sample));
  need("projected actual schema preserves all three identities",strict(projected,sample));
  const cr=files["continuation_control.py"],last=cr.stages.slice(-2);
  let before=C;
  for(const s of [...last].reverse())before=before.slice(0,s.offset_utf16)+s.old_text+before.slice(s.offset_utf16+s.new_text.length);
  need("only two correction spans from selected failed adapter",id(before).computed_git_blob==="358133760fd4155fb9cef68fb8d2c39472755eb3"&&last.every(s=>s.new_text.includes("byte_view(")));

  let amended=amendment.complete_pairs.find(r=>r.name==="remaining5_host.py").before;
  for(const step of amendment.host_positioned_stages) {
    if(!same(id(amended),step.before)||amended.slice(step.offset_utf16,step.offset_utf16+step.old_text.length)!==step.old_text)throw Error("amendment forward");
    amended=amended.slice(0,step.offset_utf16)+step.new_text+amended.slice(step.offset_utf16+step.old_text.length);
    if(!same(id(amended),step.after))throw Error("amendment identity");
  }
  need("seven exact host amendment stages",amendment.host_positioned_stages.length===7&&amended===H);
  for(const step of [...amendment.host_positioned_stages].reverse())amended=amended.slice(0,step.offset_utf16)+step.old_text+amended.slice(step.offset_utf16+step.new_text.length);
  need("whole host amendment inverse",amended===amendment.complete_pairs.find(r=>r.name==="remaining5_host.py").before);
  const priorSpec=JSON.parse(amendment.complete_pairs.find(r=>r.name==="host-spec.json").before);
  priorSpec.parent.transport_result={member:"receipts/transport-result.json",identity_resolution:"PINNED_PARENT_BINDING",record:null};
  priorSpec.parent.raw_export_index={member:"raw-export-index.json",identity_resolution:"PINNED_PARENT_BINDING",record:null};
  need("spec changes only two leaf representations",same(priorSpec,S));
  const wp=amendment.complete_pairs.find(r=>r.name==="workflow.inactive.yml"),bp=amendment.complete_pairs.find(r=>r.name==="run-activation.json");
  const oldHost=amendment.complete_pairs.find(r=>r.name==="remaining5_host.py").before_identity.computed_git_blob;
  const oldSpec=amendment.complete_pairs.find(r=>r.name==="host-spec.json").before_identity.computed_git_blob;
  need("workflow amendment only pins",wp.after===wp.before.replaceAll(oldHost,pins["remaining5_host.py"]).replaceAll(oldSpec,pins["host-spec.json"]));
  need("binding amendment only pins",bp.after===bp.before.replaceAll(oldHost,pins["remaining5_host.py"]).replaceAll(oldSpec,pins["host-spec.json"]).replaceAll(wp.before_identity.computed_git_blob,pins["workflow.inactive.yml"]));
  need("static295 pin deliberately has only two fields",same(Object.keys(S.original302.original295_zip),["bytes","sha256"]));
  need("static295 actual guard uses exactly known fields",H.includes('require(expected["bytes"] == p["original295_zip"]["bytes"]\n                            and expected["sha256"] == p["original295_zip"]["sha256"]')&&!H.includes('expected_record(projected(expected), projected(p["original295_zip"])'));
  need("all3 binding comparison remains literal",fn(H,"expected_record")===fn(amendment.complete_pairs.find(r=>r.name==="remaining5_host.py").before,"expected_record")&&fn(H,"stream_member")===fn(amendment.complete_pairs.find(r=>r.name==="remaining5_host.py").before,"stream_member"));
  const sourceRecord=id(H),twoField={bytes:sourceRecord.bytes,sha256:sourceRecord.sha256};
  const two=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256;
  need("two-field schema witness accepts supplied fields",two(sourceRecord,twoField));
  need("two-field schema witness rejects wrong bytes",!two({...sourceRecord,bytes:sourceRecord.bytes+1},twoField));
  need("two-field schema witness rejects wrong SHA",!two({...sourceRecord,sha256:"0".repeat(64)},twoField));
  need("full3 schema witness still rejects wrong Git",!strict({...projected,git_blob:"0".repeat(40)},sample));

  const rb=fn(H,"require_bound"), admission=fn(H,"authenticate_parent_and_original");
  need("two exact fixed leaf routes only",rb.includes('("transport_result", "receipts/transport-result.json")')&&rb.includes('("raw_export_index", "raw-export-index.json")')&&rb.includes('set(leaf) == {"member", "identity_resolution", "record"}'));
  need("whole binding must be independently pinned",rb.includes('pin_shape(p["binding"])')&&admission.includes('self.read_member(outer, members[p["binding"]["member"]], p["binding"])'));
  need("observed leaf pin remains checked",rb.includes('pin_shape(leaf["record"])')&&admission.includes('expected_record(projected(expected), projected(leaf["record"]), name)'));
  need("binding-derived leaf cannot invent record",rb.includes('require(leaf["record"] is None')&&admission.includes('leaf["identity_resolution"] == "PINNED_PARENT_BINDING"\n                                and leaf["record"] is None'));
  need("complete member set checked before leaf resolution",admission.indexOf('set(members) == set(binding["files"])')<admission.indexOf('self.resolved_parent_receipt_records[name] = projected(expected)'));
  need("binding-derived leaf requires a complete identity and small bound",admission.includes('pin_shape(expected)')&&admission.includes('expected["bytes"] <= lim["small_json_bytes"]'));
  need("every selected leaf is streamed against its actual binding",admission.includes('self.parent_files[name] = self.stream_member(outer, info, expected, destination)')&&admission.includes('set(self.resolved_parent_receipt_records) == set(selected_metadata)'));
  need("resolved full identity records retained",admission.includes('"resolved_parent_receipt_records": self.resolved_parent_receipt_records'));
  need("raw export identity joined to authenticated NDJSON",admission.includes('expected_record(export_index["console_ndjson_record"],\n                            projected(binding["files"]["raw-export.ndjson"]), "raw diagnostic NDJSON")'));
  need("producer paths agree",JSON.parse(input.donors.diagnostic_spec).paths.export_file==="raw-export.ndjson"&&JSON.parse(input.donors.diagnostic_spec).paths.export_index===S.parent.raw_export_index.member);
  need("raw export remains non-native transport",admission.includes('export_index["semantic_joins_performed"] is False')&&admission.includes('export_index["native_acceptance"] is False')&&admission.includes('export_index["raw_json_reserialized"] is False'));
  need("final amendment remains unbound",amendment.actual_parent===null&&amendment.selected85e_source===null&&amendment.provider_requests===0&&amendment.native_execution===false);

  return {schema:"p196-remaining5-adapter-focused-peer-checks-v2",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,checks,scope:{files:7,stages,amendment_pairs:4,amendment_host_stages:7,physical_original_members:202,virtual_archives:2,fresh_modules:5,full_endpoints:6,explicit_arguments:86,native_stages:15,retained_objects:20,final_objects:25},native_executed:false,provider_requests:0,source_or_ref_mutations:0,full_future_binding_review_pending:true};
}
