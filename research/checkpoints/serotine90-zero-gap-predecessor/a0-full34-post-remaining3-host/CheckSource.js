"use strict";
/*
Focused source/data/inverse gate for the full34 outer adapter over the literal
remaining3 producer. This does not execute Python, native tools, a provider,
an actual-output verifier, or a synthetic archive/success fixture.
*/
function verifyFull34RemainingThreeHostSource(input, U) {
  const checks = [];
  const need = (ok, label) => { if (!ok) throw new Error(label); checks.push({label, status:"PASS"}); };
  const same = (a,b) => U.equalLosslessValues(a,b);
  const ident = raw => U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes));
  const auth = (entry,label) => {
    need(entry && typeof entry.raw === "string" && same(ident(entry.raw),entry.record),label+" complete byte identity");
    return entry.raw;
  };
  const parse = Function("return ("+input.function_parser+");")();
  const functionOf = (raw,name) => {
    const found = parse(raw).filter(x=>x.name===name);
    if (found.length !== 1) throw new Error("Not one text-delimited function: "+name);
    return found[0].body;
  };
  const has = (raw,values,label) => need(values.every(x=>raw.includes(x)),label);
  const before = (raw,a,b,label) => need(raw.indexOf(a)>=0 && raw.indexOf(b)>raw.indexOf(a),label);
  const directory = input.directory;
  const files = input.runtime_files;
  need(input.schema==="p196-full34-post-remaining3-focused-source-input-v1","focused source input schema");
  need(Object.keys(files).length===26,"exact26 complete runtime bodies");
  for (const [path,entry] of Object.entries(files)) {
    need(!path.startsWith("/") && !path.split("/").some(x=>!x||x==="."||x===".."),"safe runtime path "+path);
    auth(entry,path);
  }
  const f = name => files[directory+"/"+name];
  const host = f("a0_full34_host.py").raw;
  const spec = JSON.parse(f("host-spec.json").raw);
  const selector = f("compact_companion.py").raw;
  const workflow = f("workflow.inactive.yml").raw;
  const binding = JSON.parse(f("run-activation.json").raw);
  const native = spec.component.directory;
  const scope = JSON.parse(files[native+"/scope.json"].raw);
  const component = files[native+"/a0_full34.py"].raw;
  const helper = files[native+"/helpers/accepted_next18_parent.py"].raw;
  const inverse = JSON.parse(auth(input.inverse,"complete eight-pair inverse"));
  const contract = JSON.parse(auth(input.metadata.contract,"complete contract"));
  const closure = JSON.parse(auth(input.metadata.closure,"complete runtime closure"));
  auth(input.metadata.notes,"complete notes");
  for (const [name,entry] of Object.entries(input.producer)) auth(entry,"literal producer "+name);
  for (const [name,entry] of Object.entries(input.reused_records)) auth(entry,"reused immutable record "+name);
  auth(input.byte_utility,"shared byte utility");
  const producer = input.producer.host.raw;
  const producerSpec = JSON.parse(input.producer.spec.raw);
  const producerScope = JSON.parse(input.producer.native_scope.raw);
  const oldNative = input.literal_native_before;
  need(Object.keys(oldNative).length===18,"eighteen baseline native files");
  for (const [path,entry] of Object.entries(oldNative)) {
    auth(entry,"literal native baseline "+path);
    need(files[path] && files[path].raw===entry.raw && same(files[path].record,entry.record),
      "unchanged complete native source/helper/input "+path);
  }
  need(Object.keys(files).filter(p=>p.startsWith(native+"/")).length===18,"no added native module/helper path");
  need(inverse.pairs.length===8 && same(inverse.counts,{pairs:8,derived_files:5,literal_copies:3,stages:34,positions:135}),
    "whole inverse eight pairs/34 stages/135 positions");
  let totalStages=0,totalPositions=0,copies=0;
  const oldBodies={};
  for (const pair of inverse.pairs) {
    const old=auth(pair.before,"inverse before "+pair.path);
    const after=auth(pair.after,"inverse after "+pair.path);
    oldBodies[pair.path]=old;
    need(files[pair.path] && files[pair.path].raw===after,"inverse selected body "+pair.path);
    let body=old;
    for(const stage of pair.stages) {
      const positions=stage.positions;
      need(stage.offset_units==="UTF16_CODE_UNITS" && positions.length>0 &&
        positions.every((p,i)=>Number.isInteger(p)&&p>=0&&(i===0||p>positions[i-1])),
        "positioned edit ordering "+stage.label);
      need(same(ident(body),stage.before),"edit before identity "+stage.label);
      let next=body;
      for(let i=positions.length-1;i>=0;i--) {
        const p=positions[i];
        if(body.slice(p,p+stage.old.length)!==stage.old) throw new Error("Old span differs: "+stage.label);
        next=next.slice(0,p)+stage.new+next.slice(p+stage.old.length);
      }
      need(same(ident(next),stage.after),"edit after identity "+stage.label);
      body=next; totalStages++; totalPositions+=positions.length;
    }
    need(body===after,"whole forward derivation "+pair.path);
    for(let s=pair.stages.length-1;s>=0;s--) {
      const stage=pair.stages[s];
      if(!same(ident(body),stage.after)) throw new Error("Reverse after differs");
      const positions=stage.positions.map((p,i)=>p+i*(stage.new.length-stage.old.length));
      let old=body;
      for(let i=positions.length-1;i>=0;i--) {
        const p=positions[i];
        if(body.slice(p,p+stage.new.length)!==stage.new) throw new Error("New span differs: "+stage.label);
        old=old.slice(0,p)+stage.old+old.slice(p+stage.new.length);
      }
      if(!same(ident(old),stage.before)) throw new Error("Reverse before differs");
      body=old;
    }
    need(body===pair.before.raw,"whole inverse restoration "+pair.path);
    if(pair.stages.length===0) { copies++; need(old===after,"literal whole copied input "+pair.path); }
  }
  need(totalStages===34&&totalPositions===135&&copies===3,"computed complete inverse counts");
  const oldHost=oldBodies[directory+"/a0_full34_host.py"];
  for(const name of ["verified_module","complete_record","actual_component_binding","export_original_component_bindings"])
    need(functionOf(host,name)===functionOf(oldHost,name),"unchanged inherited function "+name);
  need(spec.component.controller.computed_git_blob==="ca84f90bdde5de381222acac8453315bcfb59194" &&
    spec.component.spec.computed_git_blob==="59c84b3332703973dd03c252a837763a04d724b5" &&
    spec.component.parent_helper.computed_git_blob==="23dae717b3a191fb3300581373dd86eb1bbe8087",
    "literal full34 component and accepted-parent helper pins");
  need(spec.component.index==="572d937f1f6dda8ff3bd731098baf971a8a963df" &&
    spec.component.independent_index==="84c86715fef84742af8391fb6b5d9bbdadadab63",
    "existing native source review648 reused");
  need(spec.reuse.old_host_independent_index==="cdd2d6691ea66879b547859bc77e677b751aa2d1" &&
    input.reused_records.actual_verifier_peer_index.record.computed_git_blob==="62949a4fba82043eda21d5f229dd0d0b7f718c3b" &&
    contract.reuse.actual_verifier_source==="1e7866cc90777211e2b192cf1bb18a13e2f89d92",
    "route-qualified old172 and actual verifier171 remain explicit");
  need(same(spec.component.unchanged_scope,{new_modules:2,full_endpoints:2,explicit_arguments:34,native_stages:6}),
    "unchanged two/full17+17/34/six scope");
  need(spec.counts.parent_objects===27&&spec.counts.parent_context_files===66&&
    spec.counts.initial_context_files===70&&spec.counts.final_objects===29&&spec.counts.final_context_files===72,
    "exact27/66 to27/70 to29/72");
  need(["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits",
    "infrastructure_compiles","canonical_ledger_entries_added","remaining3_objects_installed","retained352_objects_installed"]
    .every(k=>spec.counts[k]===0),"zero accepted native reruns/extra object installs/ledger credit");
  need(scope.targets.length===2 &&
    scope.targets.map(x=>x.module).join("|")==="P196.Direct196Overflow.AZeroMinimumWidthResidue|P196.Direct196Overflow.AZeroMinimumWidthPalindromic",
    "only the two literal consumer targets");
  need(same(spec.native_limits,scope.limits)&&same(spec.preparation_limits,scope.preparation_limits)&&
    same(spec.component.native_group_caps,scope.native_group_caps)&&same(spec.component.native_prior_debits,scope.native_prior_debits),
    "all inherited native/preparation limits literal");
  need(same(spec.component.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&
    spec.component.native_prior_debits.wall_seconds===0&&spec.component.native_prior_debits.cpu_seconds===0&&
    spec.native_limits.virtual_memory_bytes===8589934592&&spec.native_limits.overall_wall_seconds===1800&&
    spec.native_limits.overall_cpu_seconds===1800&&spec.native_limits.per_audit_wall_seconds===60&&
    spec.native_limits.cleanup_wall_seconds===3&&spec.native_limits.threads===1&&spec.native_limits.default_stack_unchanged,
    "finite1200 group/zero prior/8GiB/audit60/cleanup3/j1/default stack");
  need(spec.parent.source_commit===null&&spec.parent.base_commit===null&&spec.parent.run_id===null&&
    spec.parent.job_id===null&&spec.parent.attempt===null&&Object.values(spec.parent.artifact).every(x=>x===null),
    "future external parent execution and artifact unbound");
  need(["regular_files","primary_payload_files","primary_binding_record","root_custody_review",
    "root_custody_review_record","root_native_admission","independent_native_review","observed_host_status",
    "observed_attempt_present","observed_native_attempt_record","observed_attempt_status",
    "observed_acceptance_present","observed_acceptance_record","observed_acceptance_status"].every(k=>spec.parent[k]===null),
    "future counts/custody/outcome/original-presence unbound");
  need(Object.values(spec.future).every(x=>x===null)&&
    same(spec.skeleton,{adapter_logic_complete:true,actual_parent_authority_bound:false,activation_allowed:false}),
    "complete source logic without future execution authority");
  need(binding.state==="INACTIVE_SOURCE_ONLY"&&binding.parent_artifact_id===null&&binding.base_commit===null&&
    binding.root_host_review===null&&binding.fresh_carrier_clearance===null,"inactive two-path gate remains NULL");
  need(binding.controller_git_blob===f("a0_full34_host.py").record.computed_git_blob&&
    binding.spec_git_blob===f("host-spec.json").record.computed_git_blob&&
    binding.workflow_git_blob===f("workflow.inactive.yml").record.computed_git_blob&&
    binding.selector_git_blob===f("compact_companion.py").record.computed_git_blob,"all runtime pin propagation");
  has(host,['SPEC_GIT = "'+f("host-spec.json").record.computed_git_blob+'"'],"exact host-spec binding");
  has(selector,[JSON.stringify(f("a0_full34_host.py").record.computed_git_blob)],"selector exact host binding");
  need(spec.source_files.length===21&&new Set(spec.source_files.map(x=>x.path)).size===21,
    "exact unique21 fixed preflight references");
  for(const row of spec.source_files) {
    need(files[row.path] && ["bytes","computed_git_blob","sha256"].every(k=>files[row.path].record[k]===row[k]),
      "complete fixed preflight body "+row.path);
  }
  need(closure.runtime_file_count===26&&closure.future_runtime_source_record_count===26&&
    closure.future_required_paths.length===2&&closure.future_required_paths.every(x=>x.record===null),
    "future26 source-record closure with authority and active workflow unbound");
  need(same(closure.runtime_files.map(r=>r.path).sort(),Object.keys(files).sort()),
    "complete closure has exactly selected runtime paths");
  for(const row of closure.runtime_files) need(same(row,{path:row.path,...files[row.path].record}),"closure record "+row.path);
  need(spec.producer_reference.host.computed_git_blob===input.producer.host.record.computed_git_blob&&
    spec.producer_reference.spec.computed_git_blob===input.producer.spec.record.computed_git_blob&&
    spec.producer_reference.inactive_workflow.computed_git_blob===input.producer.workflow.record.computed_git_blob,
    "literal remaining3 producer host/spec/workflow");
  need(input.producer.host.record.computed_git_blob==="10d55ad4a6961cbcbe0646502c0c8a0d7ad85ef7"&&
    input.producer.spec.record.computed_git_blob==="e0c10ee8dc97df1f5ebffbbf8b98369a697d6cba"&&
    input.producer.workflow.record.computed_git_blob==="f8523b6343f5ca0bc253f330115292eaa87ea5bc",
    "selected reviewed remaining3 producer immutable identities");
  need(same(spec.producer_reference.source_files,producerSpec.source_files)&&spec.producer_reference.source_files.length===107,
    "literal107 producer fixed references");
  const producerRecords=Object.fromEntries(spec.producer_reference.source_files.map(r=>[r.path,
    {bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256}]));
  for(const [key,field] of [["controller_path","host"],["spec_path","spec"],["inactive_path","inactive_workflow"]])
    producerRecords[spec.producer_reference.workflow[key]]=spec.producer_reference[field];
  need(Object.keys(producerRecords).length===110&&spec.producer_reference.workflow.companion_path===null,
    "exact110 remaining3 current-source closure without companion");
  need(same(spec.parent.producer_scope,{new_modules:3,full_endpoints:5,explicit_arguments:60,native_stages:9})&&
    same(spec.producer_reference.native_prior_debits,producerSpec.component.native_prior_debits)&&
    ["wall_seconds","cpu_seconds"].every(k=>spec.producer_reference.native_prior_debits[k]===producerScope.retry_budget.aggregate_debit[k]),
    "producer3/5/60/9 and prior-debit fields remain literal observations");
  const prodRaw=spec.producer_reference.raw_output_contract;
  need(prodRaw.success_native_originals===70&&prodRaw.success_native_members.length===70&&
    new Set(prodRaw.success_native_members).size===70&&prodRaw.separate_current_binding_originals===2,
    "future successful producer exact70+2 original member contract");
  need(same(prodRaw.binding_export,producerSpec.host_binding_export),"producer two-binding schema literal");
  need(spec.parent_native_contract.success_status==="THREE_REMAINING_MODULES_FIVE_FULL_ENDPOINTS60_ACCEPTED"&&
    spec.parent_native_contract.failure_status==="FAILED_NO_FULL_THREE_MODULE_ACCEPTANCE"&&
    spec.parent_native_contract.role==="OBSERVE_AND_PRESERVE_ONLY"&&
    spec.parent_native_contract.remaining3_native_inputs_installed===0,"parent native status is custody-only");
  const requireParent=functionOf(host,"require_future_parent_ready");
  has(requireParent,['actual_parent_authority_bound','type(p[present]) is bool','Absent original has invented identity',
    'Reported remaining3 success requires its genuine complete original receipts','art["id"] not in spec["forbidden_artifact_ids"]'],
    "fail-closed parent readiness and explicit observed presence");
  const preflight=functionOf(host,"source_preflight");
  before(preflight,"require_future_parent_ready(spec)","h.current_environment(spec)","parent readiness before environment/source gate");
  has(preflight,['ast.parse(own_raw.decode("utf-8")','ast.parse(selector_raw.decode("utf-8")',
    'Active workflow differs from its reviewed inactive body','Activation must change exactly two paths',
    'changed == {w["active_path"]: "A", w["activation_path"]: "M"}',
    'Dirty source checkout','Reviewed source changed after the clean base',
    'component = verified_module','validate_full34_input_contract(spec, component_spec)'],
    "hosted syntax/import/exact two-path/base/source gates retained");
  const run=functionOf(host,"run");
  before(run,"require_future_parent_ready(self.spec)","self.current_job(token)","future authority before fresh current job");
  before(run,"self.current_job(token)","self.acquire(token)","current job before sole archive request");
  before(run,"self.acquire(token)","self.authenticate_remaining3_primary(path)","complete current archive before local authentication");
  before(run,"self.authenticate_remaining3_primary(path)","self.execute_component()","full authentication before native component");
  const inv=functionOf(host,"bound_inventory");
  has(inv,['self.zip_members(archive','route["regular_files"] == route["primary_payload_files"] + 1',
    'safe_relative(name)','complete_record(record','set(members) == {prefix + name for name in files} | {binding_name}',
    'total == sum(info.file_size for info in members.values())','total <= maximum_bytes',
    'members[prefix + name].file_size == record["bytes"]'],
    "safe exact binding/member bijection and complete expansion bounds");
  const route=functionOf(host,"authenticate_retained352_and349");
  has(route,['with outer.open(outer_members[member], "r") as stream352:','require(stream352.seekable()',
    'with zipfile.ZipFile(stream352, "r") as archive352:',
    'destination = (self.out/self.spec["paths"]["derived_next18_archive"]',
    'if name == original349_name else None)',
    'self.stream_member(archive352, members[old["output_prefix"]+name], files[name], destination)',
    'with zipfile.ZipFile(target349, "r") as archive349:',
    'self.stream_member(archive349, members349[route349["output_prefix"]+name], files349[name])'],
    "virtual352 and single exact regular349 destination with full streaming");
  need((route.match(/self\.stream_member\(archive352/g)||[]).length===1&&
    (route.match(/self\.stream_member\(archive349/g)||[]).length===1&&
    !route.includes("extractall("),"one hash loop per nested payload table and no recursive extraction");
  has(route,['key=lambda x:members[old["output_prefix"]+x].header_offset',
    'key=lambda x:members349[route349["output_prefix"]+x].header_offset',
    '== set(projected352)','== set(original_snapshot)',
    'expected_record(outer_files[name], record','expected_record(files[name], record',
    '"whole352_materializations":0,"temporary349_regular_files":1'],
    "header-offset traversal and exact complete two-layer snapshot joins");
  need(spec.retained352.artifact.id===17966102054&&spec.retained352.artifact.bytes===3706539217&&
    spec.retained352.primary_binding_record.computed_git_blob==="ee341afe2511e92c8abcb82f26f2a23bd08e360f"&&
    spec.retained352.regular_files===1261&&spec.retained352.primary_payload_files===1260,
    "literal original352 whole carrier/binding/counts");
  need(spec.accepted_next18.carrier.artifact_id===17964920078&&
    spec.accepted_next18.carrier.archive_record.bytes===2178043270&&
    spec.accepted_next18_input.original_primary_regular_files===952&&
    spec.accepted_next18_input.original_primary_payload_files===951,
    "literal accepted349 whole carrier and952/951 inventory");
  need(spec.parent.output_prefix==="p196-original18-remaining3-retained352-evidence/"&&
    spec.parent.nested_current352_member==="original/current352-primary.zip"&&
    spec.retained352_input.nested_next18_member==="original/current-next18-primary.zip"&&
    spec.parent.parent_snapshot_prefix==="parent352/"&&spec.retained352_input.original_parent_snapshot_prefix==="parentNext18/",
    "exact logical roots and nested member route without suffix guesses");
  need([17966102054,17964920078,17951617177].every(id=>spec.forbidden_artifact_ids.includes(id)),
    "all three old endpoints explicitly forbidden");
  const authenticate=functionOf(host,"authenticate_remaining3_primary");
  has(authenticate,['self.bound_inventory(','binding["custody_errors"] == []','binding["unverified_diagnostic_files"] == {}',
    'binding["fallback_upload_paths"] == []','binding["optional_companion_selected"] is False',
    'self.stream_member(archive,members[prefix+name],files[name],destination)',
    'self.authenticate_retained352_and349(','source["source_records"] == producer_records',
    'observed_current352_validation','materialized_original_records"] == selected352',
    'complete_original349_snapshot_records"] == selected349','len(validation["original352_records"]) == 54',
    'The failed historical352 batch may not be relabelled'],
    "complete outer byte authority and literal producer/history joins");
  const constructorPairs=[
    ["binding",functionOf(producer,"collect")],
    ["result",functionOf(producer,"close")],
    ["validation",functionOf(producer,"authenticate_current352_primary")],
    ["source",functionOf(producer,"source_preflight")]
  ];
  for(const [name,constructor] of constructorPairs) {
    const re=new RegExp("\\b"+name+"\\[\"([^\"]+)\"\\]","g");
    const keys=[...new Set([...authenticate.matchAll(re)].map(m=>m[1]))].sort();
    need(keys.length>0&&keys.every(k=>constructor.includes(JSON.stringify(k)) || (name==="source" && new RegExp("\\b"+k+"\\s*=").test(constructor))),
      "literal "+name+" dictionary reads match producer constructor keys ("+keys.length+")");
  }
  has(authenticate,['if not present:','expected is None and name not in files',
    'complete_record(expected,pointer)','Root-bound current original pointer',
    'len(required) == len(set(required)) == 72','A failed remaining3 run cannot be relabelled',
    '"mathematical_credit_used_by_full34":0,"objects_installed_into_full34":0'],
    "success70+2 and genuine failure/absence are distinct without admission transfer");
  const materialize=functionOf(host,"materialize_parent27");
  has(materialize,['self.remaining3_authenticated and self.nested_record is not None',
    'for relative,row in known["evidence_members"].items()','new_bytes(root/safe_relative(relative),raw,root,readonly=True)',
    'actual == set(records) and len(records) == inp["files"] == 38',
    '"remaining3_objects_selected":0'],
    "exact38 accepted349 originals selected outside unrelated current native context");
  need(same(scope.accepted_next18_requirement.bound_parent,spec.accepted_next18)&&
    spec.accepted_next18.status==="ROOT_AND_INDEPENDENT_ADMITTED_A0_NEXT18"&&
    spec.accepted_next18.root_admission_record.git_blob==="3d16ce659a013504553e4b594dd2531a136f3ecd"&&
    spec.accepted_next18.independent_review_record.git_blob==="af055d51611849b9d1dc484f0ca585973eaf4b85",
    "exact already-admitted349 authority, not remaining3 objects");
  has(helper,['Path(gate.binding["whole_next18_carrier_custody"])',
    'archive = g.regular_path','g.file_record(archive, b["carrier"]["archive_record"]["bytes"])',
    'gate.protected_inputs[str(archive)] = record'],
    "unchanged helper requires and protects one physical349 archive");
  const execute=functionOf(host,"execute_component");
  has(execute,['prepared.authenticate().materialize_runtime()','gate.run()','gate.close_receipt(failure)',
    'self.component_closed = True','gate.protected_inputs[str(binding_path)]'],
    "unchanged native delegation and close-before-retirement boundary");
  const retire=functionOf(host,"retire_derived_next18");
  has(retire,['self.remaining3_authenticated and self.nested_record is not None',
    '(self.gate is None or self.component_closed)','expected_record(outer,self.archive_record',
    'expected_record(rec,self.nested_record','before.st_nlink == 1','target.unlink()',
    '"RETAINED_DIAGNOSTIC_COPY_NO_DELETION"','result["retained_in_primary_output"]'],
    "single protected349 retirement with double identity check and diagnostic retention");
  before(retire,'expected_record(outer,self.archive_record','target.unlink()',"whole current custody rehashed before349 unlink");
  before(retire,'expected_record(rec,self.nested_record','target.unlink()',"temporary349 rehashed before unlink");
  need((retire.match(/target\.unlink\(\)/g)||[]).length===1&&
    spec.derived_archive.whole352_materializations===0&&spec.derived_archive.extract_once===true&&
    spec.derived_archive.retire_only_after_complete_byte_authentication_and_component_close===true,
    "one authorized temporary archive lifetime without a zero-copy claim");
  need(spec.limits.parent_max_archive_bytes===10737418240&&spec.limits.parent_expanded_bytes===10737418240&&
    spec.limits.collection_total_bytes===17179869184&&
    spec.limits.nested352_expanded_bytes===5368709120&&spec.limits.nested349_expanded_bytes===5368709120&&
    spec.limits.materialized_parent_selected_bytes===1610612736&&spec.limits.parent_zip_entries===8192,
    "explicit10GiB input/16GiB collection/5GiB nested/1.5GiB selected finite bounds");
  need(producerSpec.limits.collection_total_bytes===10737418240,
    "future input10GiB derives from literal remaining3 collector envelope");
  need(spec.limits.prepare_wall_seconds===1800&&spec.limits.download_wall_seconds===900&&
    spec.limits.collection_wall_seconds===600&&spec.limits.derived_retirement_wall_seconds===120,
    "finite preparation/download/collection/retirement time bounds");
  need(spec.host_binding_export.prefix==="FULL34_HOST_BINDING"&&
    spec.host_binding_export.first_transfer_id===8600000000&&
    spec.host_binding_export.maximum_files===2&&spec.host_binding_export.native_raw_members_added===0&&
    spec.output_raw_contract.success_native_files===49&&spec.output_raw_contract.separate_original_host_binding_files===2,
    "unchanged49 native plus2 separate original-binding framing");
  need(input.native_raw_members.length===49&&new Set(input.native_raw_members).size===49&&
    input.native_stages.length===6&&input.native_stages.filter(x=>x.kind==="audit").every(x=>x.explicit_audit_arguments===17),
    "literal existing full34 six-stage49-original map");
  const collector=functionOf(host,"collect");
  has(collector,['"whole_remaining3_member"','"whole_remaining3_verified"','"observed_derived_retirement"',
    '"observed_full34_acceptance"','"native_acceptance_claimed_by_collector":False',
    'export_original_component_bindings','"custody_errors"'],
    "collector preserves whole parent/current originals without new native credit");
  has(workflow,['cancel-in-progress: false','contents: read','actions: read','persist-credentials: false',
    'timeout-minutes: 90','python '+directory+'/a0_full34_host.py preflight',
    'python '+directory+'/a0_full34_host.py run','python '+directory+'/a0_full34_host.py collect',
    'if: always()','include-hidden-files: true','compression-level: 0','ulimit -v 8388608'],
    "finite read-only host workflow and always-upload custody");
  before(workflow,"Verify immutable component and host before any intake","Authenticate one future remaining3 primary",
    "workflow exact-source preflight before intake step");
  need((workflow.match(/continue-on-error: true/g)||[]).length===2&&
    workflow.includes("steps.primary.outcome == 'success'"),"optional selection/upload isolated after complete primary");
  for(const [name,entry] of [["a0_full34_host.py",f("a0_full34_host.py")],["host-spec.json",f("host-spec.json")],
    ["compact_companion.py",f("compact_companion.py")]])
    has(workflow,[directory+"/"+name,entry.record.computed_git_blob],"workflow exact selected pin "+name);
  has(selector,['MAX_SELECTED_BYTES = 1610612736','MAX_FILES = 2048','MAX_WALL_SECONDS = 240',
    'len(upload_relative) == len(set(upload_relative)) <= spec["companion"]["maximum_upload_roots"] == 9',
    'spec["companion"]["maximum_upload_path_bytes"] == 4096',
    'matched == set(physical) and len(matched) == len(selected)+1',
    'Omit entire optional companion rather than truncate','whole349_is_in_this_companion":False'],
    "bounded optional full-prefix companion with exact expansion and truthful349 exclusion");
  need(spec.companion.max_files===2048&&spec.companion.max_selected_bytes===1610612736&&
    spec.companion.maximum_upload_roots===9&&spec.companion.maximum_upload_path_bytes===4096&&
    spec.companion.overflow_omits_entire_companion&&contract.optional_companion.actual_future_selection===null,
    "no future companion assumption and no truncation/cap expansion");
  need(same(contract.complete_inverse,input.inverse.record)&&same(contract.inverse_counts,inverse.counts)&&
    contract.producer.literal_current_producer_source_records===110&&contract.current_primary.artifact===null&&
    contract.exports.native_originals===49&&contract.exports.separate_binding_originals===2,
    "complete selected contract and inverse closure");
  need(Object.values(input.operations).every(x=>x===0)&&Object.values(contract.operations).every(x=>x===0)&&
    spec.reuse.old_source_suites_rerun===0&&spec.reuse.accepted_native_reruns===0,
    "no provider/original/native/ref/actual-fixture/old-suite execution");
  return {schema:"p196-full34-post-remaining3-focused-source-checks-v1",
    status:"PASS_SOURCE_ONLY_FUTURE_PARENT_AND_CURRENT_EXECUTION_UNBOUND",
    checks:checks.length,failures:0,results:checks,
    selected_host:f("a0_full34_host.py").record,selected_spec:f("host-spec.json").record,
    selected_selector:f("compact_companion.py").record,selected_workflow:f("workflow.inactive.yml").record,
    selected_binding:f("run-activation.json").record,complete_inverse:input.inverse.record,
    scope:spec.component.unchanged_scope,contexts:[{objects:27,files:66},{objects:27,files:70},{objects:29,files:72}],
    runtime_files:26,inverse_counts:inverse.counts,producer_source_records:110,
    source_qualification:"Executable JavaScript source/data/inverse checks. No Python AST/import, native, actual-output verifier, or synthetic success/archive fixture was executed; hosted syntax/import preflight remains mandatory before provider intake.",
    route_qualification:"Retain one future whole remaining3 primary; view352 locally without a regular archive copy; derive exactly one protected temporary349 file required by unchanged helper23dae; retire only after native close and whole-current/derived identity checks.",
    reused_old_suites_rerun:0,operations:input.operations};
}
