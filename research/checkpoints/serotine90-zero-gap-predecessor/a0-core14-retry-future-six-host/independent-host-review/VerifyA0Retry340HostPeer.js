function verifyA0Retry340HostPeer(input, U) {
  const checks=[];
  const check=(id,ok,detail)=>{if(!ok)throw Error(id+": "+detail);checks.push({id,status:"PASS",detail});};
  const identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const eq=(a,b)=>U.equalLosslessValues(a,b);
  const record=(body,expected,label)=>check(label,eq(identity(body),pin(expected)),"Whole literal body has the pinned byte/SHA256/Git identity.");
  const encoded=o=>JSON.stringify(o,null,2)+"\n";
  check("input",input.schema==="p196-a0-retry-actual340-independent-host-input-v1","Only exact saved source and original authority records; no execution fixture.");
  record(encoded(input.author_full),input.author_full_record,"complete-author-input");
  record(encoded(input.author_index),input.author_index_record,"initial-author-index");
  check("fixed-author-inputs",input.author_full_record.computed_git_blob==="34f13f0d32398e03e72249ee8ddf7b248bcac4b4"&&
    input.author_index_record.computed_git_blob==="6c9c58f0d3f72c80c2db8b12973a9382ef832486","The complete reviewed baseline is immutable.");
  record(encoded(input.correction_author_full),input.correction_author_record,"complete-correction-input");
  record(encoded(input.corrected_author_index),input.corrected_author_index_record,"corrected-author-index");
  check("fixed-correction",input.correction_author_record.computed_git_blob==="b093a7b69e88818c481692f72492c1dbfd89f9ce"&&
    input.corrected_author_index_record.computed_git_blob==="5316b706820412c68f2bf1912fc95a9c3f9e6023"&&
    input.correction_reproduction.exact===true&&input.correction_reproduction.runs===1&&
    input.correction_reproduction.checks===24&&input.correction_reproduction.record.computed_git_blob==="07cc0828533831ee7ebf6728e0aafe6be77b698f",
    "The narrow source-only24 correction was reproduced once and its complete index is fixed.");
  const A=input.author_full;
  const originals=new Map(A.generic_input.inverse.files.map(f=>[f.path,f]));
  const baseline=new Map(A.generic_input.inverse.files.map(f=>[f.path,f.after]));
  for(const f of A.actual340_binding_input.delta.files) {
    check("composed-generic-base-"+baseline.size+"-"+f.path.split("/").pop(),
      baseline.get(f.path).body===f.before.body,"The actual340 selection starts at the exact generic selected file.");
    baseline.set(f.path,f.after);
  }
  check("author-reproductions",input.author_reproduction.generic.exact===true&&input.author_reproduction.generic.checks===111&&
    input.author_reproduction.binding.exact===true&&input.author_reproduction.binding.checks===58&&
    eq(input.author_reproduction.generic.record,identity(A.generic_checks.raw))&&
    eq(input.author_reproduction.binding.record,identity(A.actual340_binding_checks.raw)),
    "The current peer already reproduced generic111 and bound58 exactly once; this verifier does not rerun either suite.");
  const corrected=new Map(baseline);
  const correction=input.correction_author_full.inverse;
  check("correction-scope",correction.files.length===4,"Only host, selector, workflow and inactive activation change for the one primary-binding key.");
  for(const f of correction.files) {
    check("correction-before-"+f.path.split("/").pop(),corrected.get(f.path).body===f.before.body&&
      eq(identity(f.before.body),pin(f.before.record))&&eq(identity(f.after.body),pin(f.after.record)),
      "Full unchanged predecessor and selected successor bodies are authenticated.");
    let value=f.before.body;
    for(const st of f.stages) {
      if(st.offset_units!=="UTF16_CODE_UNITS"||!st.old||!Array.isArray(st.positions)||!eq(identity(value),pin(st.before)))throw Error("correction stage before");
      const positions=[];let start=0,at;
      while((at=value.indexOf(st.old,start))>=0){positions.push(at);start=at+st.old.length;}
      if(!eq(positions,st.positions))throw Error("correction occurrence closure");
      for(const at of positions.slice().reverse())value=value.slice(0,at)+st.new+value.slice(at+st.old.length);
      if(!eq(identity(value),pin(st.after)))throw Error("correction stage after");
    }
    check("correction-forward-"+f.path.split("/").pop(),value===f.after.body,"Every positioned stage reproduces the complete selected body.");
    for(const st of f.stages.slice().reverse()) {
      const positions=st.positions.map((p,j)=>p+j*(st.new.length-st.old.length));
      for(const at of positions.slice().reverse()) {
        if(value.slice(at,at+st.new.length)!==st.new)throw Error("correction reverse span");
        value=value.slice(0,at)+st.old+value.slice(at+st.new.length);
      }
    }
    check("correction-reverse-"+f.path.split("/").pop(),value===f.before.body,"The complete historical source is recovered exactly.");
    corrected.set(f.path,f.after);
  }
  const files=[...corrected].map(([path,x])=>({path,body:x.body,record:pin(x.record)}));
  const one=suffix=>{const f=files.filter(f=>f.path.endsWith(suffix));if(f.length!==1)throw Error("unique "+suffix);return f[0];};
  const h=one("/a0_retry_host.py"),s=one("/host-spec.json"),q=one("/compact_companion.py"),
        w=one("/workflow.inactive.yml"),a=one("/run-activation.json");
  const H=h.body,Q=q.body,W=w.body,S=JSON.parse(s.body),ACT=JSON.parse(a.body);
  const component=one("/a0_core14.py"),scope=JSON.parse(one("/scope.json").body),
        inactive=JSON.parse(one("/run-binding.inactive.json").body);
  check("fixed-final-selection",identity(H).computed_git_blob==="b18e8dbb9b49479e12e6165393c67039c4d95887"&&
    identity(s.body).computed_git_blob==="7c60319f73cd3ba9e51d1e5d734a7ecc8d805cdd"&&
    identity(Q).computed_git_blob==="7a18f352f1bc246f1ec9443e60ec3afbaa783847"&&
    identity(W).computed_git_blob==="ea96cada6c0b56801da0489d03a1fd933f442978"&&
    identity(a.body).computed_git_blob==="beaf828a5f777bee13b8aedeb810f9ced4dafa47",
    "All final selected source/control identities are exact.");
  const oldH=baseline.get(h.path).body,oldQ=baseline.get(q.path).body;
  const bad='binding["A0_objects_installed_into_six"]',good='binding["A0_native_objects_installed_into_six"]';
  check("one-semantic-key",oldH.split(bad).length===2&&H===oldH.replace(bad,good),
    "Exactly one consumer key changes; the actual primary collector field includes native.");
  check("spec-unchanged",s.body===baseline.get(s.path).body,"Actual340 authority and all A0 controls are unchanged.");
  check("selector-pin-only",Q===oldQ.replace("HOST = "+JSON.stringify(identity(oldH)),"HOST = "+JSON.stringify(identity(H))),
    "Selector semantics remain literal; only the selected host identity propagates.");
  const P=A.generic_input.producer,PH=P.parent_host.raw,PS=JSON.parse(P.parent_spec.raw),
        PQ=P.parent_selector.raw,PC=P.parent_component.raw,PSC=JSON.parse(P.parent_scope.raw);
  const auth=H.slice(H.indexOf("    def authenticate_future_six("),H.indexOf("    def actual_component_binding("));
  const keys=text=>new Set([...text.matchAll(/"([A-Za-z_]\w*)"\s*:/g)].map(x=>x[1]));
  const reads=(text,name)=>[...new Set([...text.matchAll(new RegExp("\\b"+name+'\\["([A-Za-z_]\\w*)"\\]',"g"))].map(x=>x[1]))];
  const constructors={
    binding:PH.slice(PH.indexOf("def collect(")),
    result:PH.slice(PH.indexOf("    def close("),PH.indexOf("\ndef collect(")),
    manifest:PQ.slice(PQ.indexOf("    manifest = {"),PQ.indexOf("    raw = h.json_bytes(manifest)")),
    validation:PH.slice(PH.indexOf('"schema": "p196-six-retry-future-a0-compact-authentication-v1"'),PH.indexOf("    def export_parent_records(")),
    attempt:PC.slice(PC.indexOf("    def close_receipt(")),
    acceptance:PC.slice(PC.indexOf("    def run("),PC.indexOf("    def close_receipt("))
  };
  for(const[n,body]of Object.entries(constructors))
    check("actual-constructor-"+n,reads(auth,n).every(k=>keys(body).has(k)),
      "Every literal read names a field emitted by the exact frozen producer constructor; no guessed alias.");
  check("collector-distinct-from-result",constructors.binding.includes('"A0_native_objects_installed_into_six": 0')&&
    !constructors.binding.includes('"A0_objects_installed_into_six":')&&
    constructors.result.includes('"A0_objects_installed_into_six": 0')&&
    constructors.manifest.includes('"A0_objects_installed_into_six": 0'),
    "The corrected collector key is deliberately distinct from the genuine result/manifest keys.");
  const oldW=baseline.get(w.path).body,oldA=JSON.parse(baseline.get(a.path).body);
  check("workflow-only-pins",W===oldW.replaceAll(identity(oldH).computed_git_blob,identity(H).computed_git_blob)
    .replaceAll(identity(oldQ).computed_git_blob,identity(Q).computed_git_blob),
    "Only the corrected host/selector pins change in the complete workflow.");
  const wantedActivation={...oldA,controller_git_blob:identity(H).computed_git_blob,selector_git_blob:identity(Q).computed_git_blob,
    workflow_git_blob:identity(W).computed_git_blob};
  check("activation-only-pins",eq(ACT,wantedActivation),"Only dependent pins change; no current execution authority is added.");
  check("fourteen-files",files.length===14&&A.selected_runtime.length===14,"Complete fourteen-file runtime closure is retained.");
  for(const f of files)check("selected-"+f.path.split("/").pop(),eq(identity(f.body),f.record),"Every final runtime body is complete and hash-pinned.");
  check("unchanged-ten",files.filter(f=>!correction.files.some(x=>x.path===f.path)).every(f=>f.body===baseline.get(f.path).body),
    "All other runtime bodies, including exact spec and eight component files, remain literal.");
  check("selected-component",identity(component.body).computed_git_blob==="78029eaa92cb8ab22e7c04bf6cf1169d8594c60f"&&
    one("/scope.json").record.computed_git_blob==="8e1f7e5f25ccd42d6a7b836a36db3ab7e6819b94"&&
    one("/run-binding.inactive.json").record.computed_git_blob==="0ba3763dbfa8a46de455ca1cf765dcee6a49374b",
    "Only the final e505 A0 component is delegated; no native-controller change.");
  check("selected-math",one("/sources/P196/Direct196Overflow/AZeroMinimumWidthResidueCore.lean").record.computed_git_blob==="a6c205af60fc347466da55164a85034f67159923"&&
    one("/audits/AZeroMinimumWidthResidueCore.full.lean").record.computed_git_blob==="b2426cdd2b1a19b5b5e5e4d77b6fb6c97c1b0f8e",
    "Both repaired source and unchanged full7/full7 audit are exact.");
  check("scope14",eq(S.component.unchanged_scope,{new_modules:1,full_endpoints:2,explicit_arguments:14,native_stages:3})&&
    scope.counts.initial_context_files===62&&scope.counts.final_context_objects===26&&scope.counts.final_context_files===63,
    "One module, two full7 endpoints and three native stages only.");
  check("base-context",eq(PSC.parent_context,scope.parent_context)&&eq(PSC.runtime,scope.runtime)&&
    eq(PSC.admitted_parent,scope.admitted_parent)&&Object.keys(scope.parent_context).length===60&&
    Object.keys(scope.parent_context).filter(x=>x.endsWith(".olean")).length===25,
    "Producer and A0 share the exact admitted25/60 and R95 authority.");
  check("strict-selection",eq(S.strict_input_selection.base_context_paths,Object.keys(scope.parent_context).sort())&&
    S.strict_input_selection.six_objects_installed===0&&S.strict_input_selection.extra_supplier_objects_installed===0&&
    S.strict_input_selection.failed336_objects_installed===0&&
    H.includes('gate = self.component.AZeroCore(')&&H.includes('prepared = self.component.CompactInput(self.scope, binding)'),
    "All native inputs come only from compact320 through the frozen A0 restorer.");
  check("no-sixth-in-A0",!S.strict_input_selection.base_modules.some(x=>x.endsWith("ZeroGapOriginal88SelectedSixthOne"))&&
    H.includes('self.authenticate_future_six(path)')&&H.includes('self.execute_component()'),
    "The completed SixthOne object is not installed or rerun in the A0 context.");
  check("A0-budget",eq(scope.retry_budget,S.component.prior_budget)&&
    eq(scope.retry_budget.aggregate_debit,{wall_seconds:11,cpu_seconds:11})&&
    eq(scope.retry_budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&
    scope.retry_budget.aggregate_cpu_exact_measurement===null&&scope.limits.overall_wall_seconds===1800&&
    scope.limits.overall_cpu_seconds===1800&&eq(scope.limits,S.native_limits),
    "Prior A0 conservative11/11 remains within one1200 cumulative group; original1800 limits and other controls remain literal.");
  check("six-budget-history",auth.includes('parent_scope["retry_budget"] == producer["component"]["prior_budget"]')&&
    auth.includes('{"wall_seconds": 76, "cpu_seconds": 76}')&&
    S.component.prior_budget.aggregate_debit.wall_seconds!==76,
    "Six340 history and the original329 debit are preserved outside the independent A0 budget.");
  const R=JSON.parse(A.actual340_binding_input.genuine.review.raw);
  const CP=S.parent_binding_evidence.current_prefix_admission;
  check("physical-parent",["source_commit","base_commit","run_id","job_id","attempt"].every(k=>S.parent[k]===R[k])&&
    S.parent.artifact.id===17961220286&&S.parent.artifact.bytes===699252220&&
    S.parent.artifact.sha256==="46e2f0c974f0b8447433bbe615a44e763bd5f8ceed87f7d37ff9dc1deceb683d",
    "Only the exact Root-reserved actual340 companion is bound for a future request.");
  check("parent-manifest",S.parent.manifest_record.computed_git_blob==="f586b67251ef948718c8ff3305405717714c474f"&&
    S.parent.primary_binding_record.computed_git_blob==="95205b6724b969edea56065615ba4886129cc58b"&&
    S.parent.selected_existing_files===274&&S.parent.regular_files===275&&
    S.parent.total_uncompressed_bytes===699158446&&S.parent.primary_payload_files===624,
    "Exact artifact-only manifest and primary binding plus selected/total counts are preserved.");
  check("parent-failure",S.parent.observed_host_status==="FAILED_NO_FULL_SIX_MODULE_ACCEPTANCE"&&
    S.parent.observed_attempt_present===true&&S.parent.observed_acceptance_present===false&&
    S.parent.observed_acceptance_record===null&&S.parent.observed_acceptance_status===null&&
    auth.includes('require(observation == expected_observation')&&auth.includes('Failed six evidence cannot be relabelled as success'),
    "Whole-six failure remains failure; absent full acceptance is not synthesized.");
  check("original-null-after",R.failure.stage_result_process===null&&R.failure.context_after===null&&
    R.failure.stage==="04-compile"&&R.failure.stages_after_failure===0,
    "The original failed-stage outer process/after-context limitation remains exact.");
  check("completed-prefix-admission",CP.status==="ROOT_SCOPED_ONE_MODULE_FULL18_NATIVE_ACCEPTANCE"&&
    CP.module.endsWith("ZeroGapOriginal88SelectedSixthOne")&&CP.explicit_arguments===18&&
    CP.object.computed_git_blob==="a0f9489199e3d01d86f79616db1fadb7b2676c3b"&&
    CP.object.bytes===7346752&&CP.source.computed_git_blob==="a63f57e5fe6cc91504f798c7355f8694eda0cbcc"&&
    CP.audit.computed_git_blob==="f10b110e03dd714ed923dbb10030ff052b52de32"&&
    eq(CP.successful_stages,["01-compile","02-replay","03-audit"])&&
    CP.outer_batch_accepted===false&&CP.installed_into_A0===0&&CP.rerun_in_A0===false,
    "Later genuine Root/peer admission applies only to the exact full18 prefix and does not change batch failure.");
  const pfx=S.paths.parent_snapshot+"/"+S.parent.output_prefix;
  check("prefix-custody-selection",eq(S.companion.preserved_parent_current_prefixes,
    ["source/","metadata/","receipts/","child/context/","child/evidence/"].map(x=>pfx+x))&&
    Q.includes('or name in parent_metadata or name.startswith(tuple(parent_current))')&&
    Q.includes('"parent_current_evidence_records": {name: files[name] for name in selected_names'),
    "All five direct-parent current prefixes, including source/audit/object/three-stage originals, survive the bounded companion.");
  check("host-bindings-outside31",eq(S.output_raw_contract.host_bindings_outside_native31,
    ["receipts/current-component-binding.json","receipts/materialized-component-binding.json"])&&
    H.includes('new_bytes(self.out / "receipts/materialized-component-binding.json"')&&
    H.includes('path = self.out / "receipts/current-component-binding.json"')&&
    Q.includes('"receipts/"'),
    "Both genuine component bindings remain separate from unchanged native31 and are retained in primary and companion.");
  record(input.actual31_verifier.body,input.actual31_verifier.record,"actual31-verifier-body");
  check("actual31-binding-premises",input.actual31_verifier.record.computed_git_blob==="70a49655cd73cb4afc3c0193911a2b9ab07b141b"&&
    input.actual31_verifier.body.includes('obj(e.root_component_binding) && obj(e.effective_component_binding)')&&
    input.actual31_verifier.body.includes('["input_root","runtime_root","whole_current_carrier_custody"]'),
    "The held actual31 verifier requires both genuine bindings and their three-field materialization; no future records are fabricated.");
  check("native31-adapter",S.component.actual31_index==="54d732ea34ddd64beae12316af74db7a56998b09"&&
    S.output_raw_contract.success_files===31&&S.output_raw_contract.output_verifier==="70a49655cd73cb4afc3c0193911a2b9ab07b141b",
    "The existing actual31 verifier must receive genuine external host/binding authority; it is not executed here.");
  check("complete-zip",auth.includes('set(members) == set(rows) | {p["manifest_member"]}')&&
    auth.includes('set(rows) == {prefix + name for name in selected} | {binding_name}')&&
    auth.includes('self.stream_member(archive, members[name], rows[name], destination)'),
    "Every selected member is streamed and matched to the complete pinned binding; no missing or additional member.");
  check("no-old-intake",S.forbidden_artifact_ids.includes(17951617177)&&S.forbidden_artifact_ids.includes(17959615141)&&
    !S.forbidden_artifact_ids.includes(S.parent.artifact.id)&&S.counts.historical_archive_requests===0&&
    auth.includes('destination = (self.out / self.spec["paths"]["compact_archive"] if name == compact_name'),
    "Compact320 is extracted locally; closed prior carriers are not requested.");
  check("source46",PS.source_files.length===42&&auth.includes('len(producer_rows) == 46')&&
    auth.includes('source["source_records"] == producer_rows')&&
    auth.includes('expected_record(rows[name], record, "exact producer source "'),
    "The exact forty-six producer source snapshots are joined before native preparation.");
  check("materialized-three-fields",auth.includes('== expected_materialized')&&
    auth.includes('whole_current_carrier_custody=str(location)')&&
    H.includes('binding.update(input_root=str(prepared.root), runtime_root=str(prepared.runtime),'),
    "Both historical and current root/effective bindings use only their explicit physical path substitutions.");
  check("root-gate",ACT.state==="INACTIVE_SOURCE_ONLY"&&
    ["base_commit","root_host_review","fresh_carrier_clearance"].every(k=>ACT[k]===null)&&
    ["source_commit","base_commit","run_id","job_id","attempt","artifact_id","binding_record","root_host_review","fresh_carrier_clearance"].every(k=>S.future[k]===null)&&
    H.indexOf("require_future_parent_ready(spec)",H.indexOf("def source_preflight("))<H.indexOf("source = h.current_environment(spec)"),
    "Current execution and Root activation authority remain unbound; no provider use can precede source/activation gates.");
  check("final-pin-propagation",ACT.controller_git_blob===identity(H).computed_git_blob&&ACT.spec_git_blob===identity(s.body).computed_git_blob&&
    ACT.selector_git_blob===identity(Q).computed_git_blob&&ACT.workflow_git_blob===identity(W).computed_git_blob&&
    W.includes(identity(H).computed_git_blob)&&W.includes(identity(Q).computed_git_blob),
    "All four final dependent control pins close exactly.");
  check("primary-failure-custody",W.includes("if: always()")&&W.includes("include-hidden-files: true")&&
    H.includes('fallback.append(str(path))')&&H.includes('"unverified_diagnostic_files": unverified')&&
    H.includes('"native_acceptance_claimed_by_collector": False'),
    "Complete primary and partial originals are preserved independently of the native outcome.");
  check("bounded-nonrecursive-companion",S.companion.maximum_bytes===1610612736&&S.companion.maximum_files===1024&&
    S.companion.selection_wall_seconds===240&&Q.includes('total + len(raw) <= MAX_SELECTED_BYTES')&&
    Q.includes('spec["paths"]["archive"] not in selected_names')&&
    Q.includes('3600 - job_elapsed >= MAX_WALL_SECONDS + 300 + 60'),
    "The optional companion is all-or-omitted under unchanged1.5GiB/1024/240-second bounds and current job margin.");
  check("no-execution",Object.values(input.operations).every(v=>v===0),"No provider/original/native/ref operation or old component/prefix suite.");
  return {schema:"p196-a0-retry-actual340-independent-host-checks-v1",status:"PASS_CORRECTED_SOURCE_ONLY_CURRENT_EXECUTION_UNBOUND",
    checks_passed:checks.length,checks,selected:{host:identity(H),spec:identity(s.body),selector:identity(Q),workflow:identity(W),activation:identity(a.body)},
    concrete_finding_resolved:input.finding,author_reproduction:input.author_reproduction,
    native_verification:null,actual_archive_intake:null,
    contribution:"Independent complete new host/selector/interface read. Reviewer authored the earlier A0/Six host lineage; unchanged component and prior producer proofs are reused, not independently re-proved.",
    qualification:"The exact actual340 companion and its manifest/binding remain unacquired here. Source readiness is conditional on Root's future activation and genuine whole-byte authentication. Completed SixthOne remains separate retained evidence, never an A0 native input."};
}
