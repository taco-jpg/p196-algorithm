function verifyPending237(files,H) {
  const checks=[];
  const check=(id,ok,detail)=>{checks.push({id,pass:!!ok,detail});};
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const fp=(path)=>H.fingerprint(files[path]);
  const J=(path)=>JSON.parse(files[path]);
  const delta=J("STATIC_CONTROLLER_DELTA.json");
  const target=J("TARGET_SPECIFICATION.json");
  const readiness=J("SOURCE_IMPORT_CLOSURE.json");
  const manifest=J("KNOWN_ACCEPTED_PROVIDER_RECORDS.json");
  const identities=J("KNOWN_HISTORICAL_IDENTITIES_54.json");
  const authority=J("ACTIVATION.TEMPLATE.PENDING.json");
  const baseline=J("baseline/BASELINE_ACTUAL_STATUS.json");
  const oldClosure=J("baseline/CLOSED_ACCEPTED_OBJECT_MANIFEST.json");
  const oldIds=J("baseline/ACCEPTED_OBJECT_IDENTITIES_52.json");
  const peer=J("source_peer/ROOT_SOURCE_REVIEW.json");
  const pending=J("supplier236/ACTUAL_ADMISSION_REQUIRED.json");
  const oldRunner=files["baseline/HOSTED_RUNNER.py"], draft=files["draft/HOSTED_RUNNER.py.txt"];
  const oldWorkflow=files["baseline/HOSTED_WORKFLOW.yml.txt"], workflow=files["draft/HOSTED_WORKFLOW.yml.txt"];
  function transform(raw,groups,inverse) {
    for(const group of inverse?[...groups].reverse():groups) {
      for(const edit of inverse?[...(group.edits||[group])].reverse():(group.edits||[group])) {
        const before=inverse?edit.after:edit.before, after=inverse?edit.before:edit.after;
        check((inverse?"inverse:":"forward:")+group.label,raw.split(before).length-1===edit.occurrences,"Exact full-span occurrence count");
        raw=raw.split(before).join(after);
      }
    }
    return raw;
  }
  check("runner_forward",transform(oldRunner,delta.runner_groups,false)===draft,"Only15 current static groups");
  check("runner_inverse",transform(draft,delta.runner_groups,true)===oldRunner,"Complete exact executed baseline restored");
  check("workflow_forward",transform(oldWorkflow,delta.workflow_groups,false)===workflow,"Only5 current static groups");
  check("workflow_inverse",transform(workflow,delta.workflow_groups,true)===oldWorkflow,"Complete exact executed baseline restored");
  check("runner_pin",eq(fp("draft/HOSTED_RUNNER.py.txt"),delta.draft_runner),"Current exact non-operative draft");
  check("workflow_pin",eq(fp("draft/HOSTED_WORKFLOW.yml.txt"),delta.draft_workflow),"Current exact non-operative draft");
  check("baseline_runner_pin",eq(fp("baseline/HOSTED_RUNNER.py"),baseline.runner),"Whole source read at actual nativehead");
  check("baseline_workflow_pin",eq(fp("baseline/HOSTED_WORKFLOW.yml.txt"),baseline.workflow_pin),"Whole source read at actual nativehead");
  check("baseline_admission_pin",eq(fp("baseline/BASELINE_ACTUAL_ADMISSION.json"),baseline.actual_admission),"Actual Root admission");
  check("baseline_receipt_opaque",eq(fp("baseline/BASELINE_ACTUAL_PUBLIC_RECEIPT.json"),baseline.actual_public_receipt),"Raw text fingerprint only, not parsed");
  check("baseline_cost_pin",eq(fp("baseline/BASELINE_ACTUAL_UNIQUE_COST.json"),baseline.actual_unique_cost),"Retained counted-once cost");
  check("baseline_actual_run",baseline.native.run_id===52563775729&&baseline.native.head==="9ce7d92205c844885c972856154afaee3840afda","Actually admitted234repair01");
  check("baseline_genuine_control",eq(fp("baseline/CURRENT_CONTROL_REVIEW.json"),baseline.genuine_current_control_peer),"Prior1562/16 not rerun");
  check("source_exact",eq(fp("source/"+target.module+".lean.txt"),readiness.source),"Current unchanged source237");
  check("audit_exact",eq(fp("source/"+target.module+"Audit.lean.txt"),readiness.audit),"Current unchanged full literal audit");
  check("current_source_peer_pin",eq(fp("source_peer/ROOT_SOURCE_REVIEW.json"),readiness.Root_actual_source_peer),"Genuine Root108/22 retained");
  check("current_source_peer_outcome",peer.status==="PASS_SOURCE_ONLY_NATIVE_REQUIRED"&&peer.comparisons===108&&peer.failed===0,"Source-only authority, not native");
  check("public_full_literal_arity",eq(peer.public_arities,[17])&&eq(peer.full_literal_arities,[17])&&target.literal_declarations===1,"Original17/full17");
  const imports=s=>s.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).replace(/^P196\.Research\./,""));
  const commands=s=>s.split("\n").filter(l=>/^#(?:check|print axioms)\s/.test(l));
  const source=files["source/"+target.module+".lean.txt"],audit=files["source/"+target.module+"Audit.lean.txt"];
  check("source_imports",eq(imports(source),target.source_imports)&&eq(target.source_imports,readiness.direct_imports),"Exact three direct source imports");
  check("source_commands",eq(commands(source),target.source_commands)&&target.source_commands.length===2,"One check plus one axiom report");
  check("audit_imports",eq(imports(audit),[target.module]),"Full literal audit imports sole target");
  check("audit_commands",eq(commands(audit),target.audit_commands)&&target.audit_commands.length===2,"One check plus one axiom report");
  const targetLine=draft.split("\n").find(l=>l.startsWith("TARGETS = "));
  check("target_embedding",eq(JSON.parse(targetLine.slice(10)),[target]),"Exact target JSON-subset metadata");
  check("python_target_no_null_boolean",!/(?:^|[,:[])\s*(?:null|true|false)(?=\s*[,}\]])/.test(targetLine.slice(10)),"No JSON-only tokens in Python target expression");
  const selected=JSON.parse(draft.split("\n").find(l=>l.startsWith("SELECTED_PROVIDERS = ")).slice(21));
  check("selected_topology",eq(selected,readiness.required_topological_order)&&selected.length===39&&new Set(selected).size===39,"Derived39, not assumed");
  const seen=new Set(),active=new Set(),order=[];
  function visit(name){if(name==="Std")return;if(active.has(name))throw Error("Cycle");if(seen.has(name))return;const deps=readiness.accepted_imports[name];if(!deps)throw Error("Missing import "+name);active.add(name);for(const d of deps)visit(d);active.delete(name);seen.add(name);order.push(name);}
  for(const name of target.source_imports)visit(name);
  check("minimal_full_graph",eq([...seen].sort(),[...selected].sort())&&Object.keys(readiness.accepted_imports).length===39&&selected.every((name,index)=>readiness.accepted_imports[name].every(dep=>dep==="Std"||selected.indexOf(dep)<index)),"Exact reachable provider set and valid retained topological order");
  check("baseline36_rows_unchanged",eq(manifest.objects.slice(0,36),oldClosure.objects),"One whole-prefix comparison; no restoration");
  check("baseline52_identity_rows_unchanged",eq(identities.objects.slice(0,52),oldIds.objects),"One whole-prefix comparison");
  check("known38_pending1",manifest.complete===false&&manifest.objects.length===38&&manifest.unresolved.length===1&&manifest.required_provider_count===39,"No complete closure claim");
  check("known54_pending55",identities.complete===false&&identities.objects.length===54&&readiness.required_historical_identity_count_after_one_actual_new_provider===55,"Missing236 identity remains absent");
  check("known_parts",manifest.objects.reduce((n,r)=>n+r.parts.length,0)===84&&manifest.known_encoded_parts===84,"Only known84 encoded parts");
  const knownNames=new Set(manifest.objects.map(r=>r.module));
  check("known38_exact",knownNames.size===38&&selected.filter(n=>!knownNames.has(n)).join()==="OneEightLow111ThirteenSevenContraction","Only236repair01 is unresolved");
  check("known_raw_bytes",identities.objects.filter(r=>knownNames.has(r.module)).reduce((n,r)=>n+r.bytes,0)===86009000,"Known bytes only; final bytes unknown");
  for(const [scope,module] of [["234","OneEightLow111FiveThirteenNineSuccessor"],["235","OneEightLow111ThirteenEightSuccessor"]]) {
    const admission=J("supplier"+scope+"/ROOT_COMPONENT_ADMISSION.json");
    const transport=J("supplier"+scope+"/OBJECT_TRANSPORT.json");
    const row=manifest.objects.find(r=>r.module===module);
    const identity=identities.objects.find(r=>r.module===module);
    check("supplier"+scope+":actual_admitted",admission.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&admission.module===module,"No replay by preparer");
    check("supplier"+scope+":source",fp("supplier"+scope+"/source.lean.txt").git_blob_sha1===admission.exact_source,"Exact source from native admission");
    check("supplier"+scope+":audit",fp("supplier"+scope+"/audit.lean.txt").git_blob_sha1===admission.exact_audit,"Exact audit from native admission");
    check("supplier"+scope+":direct_import",eq(imports(files["supplier"+scope+"/source.lean.txt"]),["OneEightLow111SmallSurvivorSuccessor"]),"Exact required dependency");
    check("supplier"+scope+":admission_pin",eq(fp("supplier"+scope+"/ROOT_COMPONENT_ADMISSION.json"),Object.fromEntries(Object.entries(row.admission.root_admission).filter(([k])=>["bytes","sha256","git_blob_sha1","mode"].includes(k)))),"Whole admission bytes");
    check("supplier"+scope+":opaque_receipt_pin",eq(fp("supplier"+scope+"/LEAN_VERIFICATION.redacted.json"),Object.fromEntries(Object.entries(row.admission.actual_receipt).filter(([k])=>["bytes","sha256","git_blob_sha1","mode"].includes(k)))),"No native receipt JSON parse");
    check("supplier"+scope+":transport_pin",eq(fp("supplier"+scope+"/OBJECT_TRANSPORT.json"),Object.fromEntries(Object.entries(row.admission.transport).filter(([k])=>["bytes","sha256","git_blob_sha1","mode"].includes(k)))),"Whole transport metadata");
    check("supplier"+scope+":original_parts",row.parts.length===6&&eq(row.parts.map(({commit,...p})=>p),transport.parts),"Six original exact encoded parts");
    check("supplier"+scope+":object_pin",row.expected_object.bytes===identity.bytes&&row.expected_object.sha256===identity.sha256&&row.expected_object.git_blob_sha1===identity.git_blob_sha1,"Exact original object identities");
  }
  check("pending236_exact_source",eq(fp("supplier236/CURRENT_SOURCE_UNADMITTED.lean.txt"),pending.expected_current_source),"Exact repaired236 source still pending native");
  check("pending236_exact_audit",eq(fp("supplier236/FULL_AUDIT_UNADMITTED.lean.txt"),pending.expected_full_audit),"Whole unchanged236 audit");
  check("pending236_import",eq(imports(files["supplier236/CURRENT_SOURCE_UNADMITTED.lean.txt"]),pending.imports),"Only accepted228 imported");
  check("pending236_no_object",pending.object===null&&pending.receipt===null&&pending.Root_admission===null&&pending.object_transport===null,"No invented supplier bytes");
  check("pending236_failed_output_rejected",pending.failed236_object_allowed===false&&pending.provider_rebuild_or_replay_allowed===false,"Old failed object is excluded");
  check("pending_registry_not_written",!files["ACCEPTED_OBJECT_IDENTITIES_55.json"]&&!files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"],"No falsely complete final files");
  check("pending_draft_only",!files["HOSTED_RUNNER.py"]&&!files["HOSTED_WORKFLOW.yml"]&&!files["ACTIVATION.json"],"Only non-operative text drafts");
  check("six_future_count_joins",[
    "len(recorded) == 55 and len({row[\"module\"] for row in recorded}) == 55",
    "len(SELECTED_PROVIDERS) == 39 and len(set(SELECTED_PROVIDERS)) == 39",
    "len(carriers) == 39 and len({row[\"module\"] for row in carriers}) == 39",
    "len(self.provider_paths) == 39",
    "len(self.report[\"restored_accepted_objects\"]) == 39",
    "\"mode\": \"EXACT_ACCEPTED_OBJECT_BYTES_ONLY\", \"accepted_modules\": 39"
  ].every(s=>draft.includes(s)),"All recorded/selected/carrier/restored/finalized/authority joins");
  check("draft_old_custody_constants",oldRunner.split("\n").filter(l=>/^PHYSICAL_CUSTODY(?:_GIT)? = /.test(l)).every(l=>draft.split("\n").includes(l)),"Deliberately unresolved; final pins must be replaced after actual236");
  check("template_disabled",authority.enabled===false&&authority.task===null&&authority.approved_task_id===null&&authority.activation_id===null,"No fresh authority invented");
  check("template_final_pins_null",["approved_runner_sha256","approved_workflow_sha256","physical_custody_sha256","closed_manifest_pin","current_control_review_pin"].every(k=>authority[k]===null),"Draft hashes are not approved final pins");
  check("current797_exact",draft.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&authority.required_actual_actor.agentNumber===797,"No impersonation516");
  check("operative_ledger_null",authority.prior_accounting.all_column50_known_lower_bound_seconds===null&&authority.prior_accounting.prior_consumed_seconds===null&&authority.prior_accounting.all_column50_seconds===null,"Fresh Root live ledger required");
  check("unknown70705_retained",authority.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&authority.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED","No false exact total");
  const span=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b,s.indexOf(a)));
  check("query_parser_unchanged",span(oldRunner,"def parse_queries(","class Run:")===span(draft,"def parse_queries(","class Run:"),"Entire parser unchanged");
  check("public_helper_unchanged",span(oldRunner,"def emit_public_admitted_evidence(","def main():")===span(draft,"def emit_public_admitted_evidence(","def main():"),"Full optional helper and signal paths unchanged");
  check("failure_hook_unchanged",span(oldRunner,"def emit_leaf_failure_excerpt(","def emit_public_admitted_evidence(")===span(draft,"def emit_leaf_failure_excerpt(","def emit_public_admitted_evidence("),"Failure evidence path unchanged");
  check("resource_constants_unchanged",span(oldRunner,"LIMITS = ","class VerificationError")===span(draft,"LIMITS = ","class VerificationError"),"8GiB/CPU600/wall600/budget750/reserve30 unchanged");
  check("workflow_outer_gates",workflow.includes("timeout-minutes: 14")&&workflow.includes("timeout-minutes: 13")&&workflow.includes("permissions: {}"),"Same isolated hosted limits and permissions");
  check("no_broadening",target.module==="OneEightLow111ThirteenCompleteSuccessor"&&authority.maximum_new_targets===1&&authority.provider_restoration.provider_compile_count===0&&authority.provider_restoration.provider_replay_count===0,"Only new237 target");
  const failed=checks.filter(c=>!c.pass);
  return {schema:"p196-sole237-pending-author-data-observations-v1",status:failed.length?"FAIL":"PASS_PENDING_NOT_EXECUTION_READY",checks,comparisons:checks.length,failed:failed.length,qualifications:["Author DATA observations only, not genuine independent control review.","No native or provider commands executed.","Native receipts fingerprinted as exact opaque text; never parsed/reserialized.","Final236 supplier and all final operative control pins remain unresolved."]};
}
