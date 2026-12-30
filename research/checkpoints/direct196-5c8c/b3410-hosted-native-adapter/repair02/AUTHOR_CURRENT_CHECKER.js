function runCurrentB3410Repair02Checks(I, H) {
  const out=[];
  const check=(id,pass,evidence)=>out.push({id,pass:!!pass,evidence});
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const count=(s,t)=>s.split(t).length-1;
  const apply=(text,edits,inverse)=>{
    for(const e of inverse?[...edits].reverse():edits){
      const from=inverse?e.after:e.before,to=inverse?e.before:e.after;
      if(count(text,from)!==e.occurrences)throw new Error("Nonexact edit: "+e.label);
      text=text.split(from).join(to);
    }
    return text;
  };
  const r=I.current_runner,w=I.current_workflow,br=I.baseline_runner,bw=I.baseline_workflow;
  const d=JSON.parse(I.executable_delta),m=JSON.parse(I.fixed_map),T=JSON.parse(I.current_template),B=JSON.parse(I.baseline_template);
  const C=JSON.parse(I.capture),P=JSON.parse(I.closed_manifest),R=JSON.parse(I.failure_receipt),L=JSON.parse(I.root_ledger);
  const helper=r.slice(r.indexOf("    def restore_m203_object_text("),r.indexOf("    def restore_one("));
  check("delta.three_runner_groups",d.runner_edits.length===3,d.runner_edits.map(e=>e.label));
  check("delta.one_workflow_group_two_occurrences",d.workflow_edits.length===1&&d.workflow_edits[0].occurrences===2,d.workflow_edits.map(e=>e.occurrences));
  check("delta.runner_forward",apply(br,d.runner_edits,false)===r,H.fingerprint(r));
  check("delta.runner_inverse",apply(r,d.runner_edits,true)===br,H.fingerprint(br));
  check("delta.workflow_forward",apply(bw,d.workflow_edits,false)===w,H.fingerprint(w));
  check("delta.workflow_inverse",apply(w,d.workflow_edits,true)===bw,H.fingerprint(bw));
  check("delta.four_whole_identity_bindings",
    equal(H.fingerprint(br),d.baseline_runner)&&equal(H.fingerprint(r),d.current_runner)&&
    equal(H.fingerprint(bw),d.baseline_workflow)&&equal(H.fingerprint(w),d.current_workflow),"Exact full byte/SHA/Git tuples");
  for(const p of I.protected_blocks){
    check("unchanged."+p.name,count(br,p.body)===1&&count(r,p.body)===1&&equal(H.fingerprint(p.body),p.pin),p.pin);
  }
  check("unchanged.ordinary_source_branch",count(br,I.ordinary_branch)===1&&count(r,I.ordinary_branch)===1,H.fingerprint(I.ordinary_branch));
  check("unchanged.imports",equal(br.split("\n").filter(x=>/^(import |from )/.test(x)),r.split("\n").filter(x=>/^(import |from )/.test(x))),"No new import or package");
  check("unchanged.manifest",equal(H.fingerprint(I.closed_manifest),d.selected_manifest_unchanged),H.fingerprint(I.closed_manifest));
  check("dispatch.only_five_object_rows",equal(P.rows.filter(x=>x.object_transport.kind==="ordinary_git_file").map(x=>x.module).sort(),Object.keys(m).sort()),Object.keys(m));
  check("dispatch.all129_provider_rows_retained",P.rows.length===129&&P.provider_count===129&&r.includes('elif mode == "ordinary_git_file" and kind == "object":\n            raw = self.restore_m203_object_text(row)'),"The unchanged129 rows select exactly five object dispatches");
  check("dispatch.source_routes_retained",P.rows.filter(x=>x.source_transport.kind==="ordinary_git_file").length===5&&r.indexOf('elif mode == "ordinary_git_file" and kind == "object":')<r.indexOf(I.ordinary_branch),"All five ordinary source routes retain the baseline branch");
  check("helper.fixed_map_literal",r.includes("M203_FIXED_OBJECT_TEXT = "+JSON.stringify(m,null,2)+"\n"),H.fingerprint(I.fixed_map));
  check("helper.capture_literal",r.includes('M203_CANONICAL_CAPTURE_PIN = '+JSON.stringify({bytes:27195,sha256:"89a074cd084a37311947c9e918d30b68b67ac3ab9ba7065900e60cee187bec26",git_blob:"8442252b547ead84c3148f3a487521e4964f904e"})),H.fingerprint(I.capture));
  check("helper.five_only_guard",helper.includes('len(M203_FIXED_OBJECT_TEXT) == 5 and row["module"] in M203_FIXED_OBJECT_TEXT'),"Unknown ordinary-object modules fail, without fallback");
  check("helper.original_route_join",helper.includes('route["repository"] == fixed["original_repository"] == REPOSITORY')&&helper.includes('route["ref"] == fixed["original_ref"] and route["path"] == fixed["original_path"]'),"Same original repository/ref/path");
  check("helper.original_identity_join",helper.includes('core_pin(route["raw_pin"]) == core_pin(pin) == fixed["raw_pin"]'),"Transport, selected row, and fixed raw tuple agree");
  check("helper.fixed_current_head",count(helper,'self.fetch_source(os.environ["GITHUB_SHA"], part["path"], destination,')===1&&!helper.includes("http"),"Existing raw-source fetcher, current immutable execution head");
  check("helper.part_order_path",helper.includes('part["order"] == index and part["path"] == expected_path')&&helper.includes('"/carriers/m203/" + pin["git_blob"]'),"Fixed module-specific1-based part order");
  check("helper.part_bounds",helper.includes('type(part["bytes"]) is int and 0 < part["bytes"] <= 262144')&&helper.includes('part["bytes"] % 4 == 0'),"Exact finite positive Base64-aligned parts");
  check("helper.whole_extent",helper.includes('1 <= len(parts) <= 9')&&helper.includes('encoded_pin["bytes"] == 4 * ((pin["bytes"] + 2) // 3)')&&helper.includes('total <= encoded_pin["bytes"]'),"At most9 parts/object and exact canonical extent");
  check("helper.three_identity_levels",count(helper,"bind_identity(")===3&&helper.includes('bind_identity(text, part,')&&helper.includes('bind_identity(encoded, encoded_pin,')&&helper.includes('bind_identity(raw, pin,'),"Part, joined text, and original object triple identities");
  check("helper.join_before_decode",helper.indexOf('encoded = b"".join(chunks)')<helper.indexOf("base64.b64decode(")&&helper.indexOf("bind_identity(encoded, encoded_pin,")<helper.indexOf("base64.b64decode("),"Decode the whole canonical string after whole identity binding");
  check("helper.strict_canonical_base64",helper.includes("base64.b64decode(encoded, validate=True)")&&helper.includes("base64.b64encode(raw) == encoded"),"Strict alphabet/padding plus exact canonical pad-bit representation");
  check("helper.before_each_lease_reserve",helper.includes('for index, part in enumerate(parts, 1):\n            self.check_lease()\n            require(self.remaining() > FINAL_RESERVE_NS + 5 * 10**9,'),"Lease and remaining wall reserve before each request");
  check("helper.after_decode_lease_reserve",helper.includes('self.check_lease()\n        require(self.remaining() > FINAL_RESERVE_NS,'),"Original final reserve remains after restoration");
  check("helper.no_execution_token_or_api",!/(subprocess|Popen|check_call|execv|Authorization|GITHUB_TOKEN|api\.github|urlopen|sleep\()/.test(helper),"No process/API/token/retry mechanism added");
  check("helper.report_identity_scope",helper.includes('"provider_executed": False')&&helper.includes('"current_head": os.environ["GITHUB_SHA"]')&&helper.includes('"original_raw_pin": core_pin(pin)'),"Preserved original object identity and current transport provenance");
  check("helper.single_new_method",count(r,"    def restore_m203_object_text(")===1&&count(r,"    def restore_one(")===1&&r.includes("class Run:"),"One Run method and one object-only dispatch");
  check("map.fixed_26_part_extent",Object.values(m).reduce((a,x)=>a+x.parts.length,0)===26&&Object.values(m).reduce((a,x)=>a+x.canonical_text_pin.bytes,0)===6091548&&Object.values(m).reduce((a,x)=>a+x.raw_pin.bytes,0)===4568656,"26parts /6091548encoded /4568656raw");
  const allowedPythonLiteral=x=>x===null?false:Array.isArray(x)?x.every(allowedPythonLiteral):typeof x==="object"?Object.values(x).every(allowedPythonLiteral):typeof x==="string"||typeof x==="number";
  check("map.python_literal_types",allowedPythonLiteral(m),"Inserted JSON map contains only Python-compatible strings/numbers/objects/lists");
  check("workflow.runner_bootstrap_capacity",H.fingerprint(r).bytes<200000&&w.includes('source=fetch(packet+"/HOSTED_RUNNER.py",200000)'),H.fingerprint(r).bytes);
  check("workflow.only_two_current_hashes",count(w,H.fingerprint(r).sha256)===2&&count(w,H.fingerprint(br).sha256)===0,"Exact download and activation SHA joins");
  check("workflow.resources_permissions_paths",w.includes("timeout-minutes: 14")&&w.includes("timeout-minutes: 13")&&w.includes("permissions:\n  actions: read")&&w.includes("branches:\n      - main")&&w.includes("b3410-hosted-native-adapter/ACTIVATION.json"),"Unchanged workflow body apart from dependent hashes");
  const md=JSON.parse(I.template_delta);
  const transform=(from,inverse)=>{
    const x=JSON.parse(JSON.stringify(from));
    for(const o of inverse?[...md.operations].reverse():md.operations){
      const present=inverse?o.before_present:o.after_present,value=inverse?o.before:o.after;
      if(present)x[o.key]=value;else delete x[o.key];
    }
    return Object.fromEntries((inverse?md.baseline_key_order:md.current_key_order).map(k=>[k,x[k]]));
  };
  check("template.exact_six_top_fields",equal(md.operations.map(x=>x.key),["status","approved_runner_sha256","approved_workflow_sha256","current_repair","historical_repair01_preparation","current_accounting_observation"]),md.operations.map(x=>x.key));
  check("template.whole_forward",equal(transform(B,false),T),H.fingerprint(I.current_template));
  check("template.whole_inverse",equal(transform(T,true),B),H.fingerprint(I.baseline_template));
  check("template.current_executable_hashes",T.approved_runner_sha256===H.fingerprint(r).sha256&&T.approved_workflow_sha256===H.fingerprint(w).sha256,"Exact current runner/workflow");
  check("template.disabled_fresh_null",T.enabled===false&&["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"].every(k=>T[k]===null),"No task, peer, preparation, or activation authority");
  check("template.actor_null",T.required_actor.owner==="bowen"&&T.required_actor.agentNumber===797&&["task","fence","expiresAt"].every(k=>T.required_actor[k]===null),"Future Root797 actor only");
  check("template.dedup_false",T.deduplication.selected_target_scope_checked===false&&T.deduplication.no_other_selected_target_launch_active===false&&T.deduplication.no_observed_selected_target_acceptance===false,"Fresh dedup checks are not invented");
  check("template.historical_preparation_exact",equal(T.historical_repair01_preparation,B.current_repair),"Old pending failure observation preserved as historical");
  check("template.historical_accounting_exact",equal(T.prior_accounting,B.prior_accounting),"Original baseline accounting snapshot retained; fresh ledger is Root-owned");
  check("template.source_provider_gate_resource_identity",["target_order","maximum_new_targets","physical_custody_sha256","standard_pins_sha256","closed_manifest_pin","current_source_review_pin","limits","runner_budget_seconds","provider_restoration","required_leaf_actions"].every(k=>equal(T[k],B[k])),"Exact old target/source/129 providers/four gates/resources");
  check("template.baseline_actual_join",T.current_repair.baseline.head===R.github.GITHUB_SHA&&String(T.current_repair.baseline.run)===R.github.GITHUB_RUN_ID&&String(T.current_repair.baseline.attempt)===R.github.GITHUB_RUN_ATTEMPT,"Actually executed failed repair01, not an unentered candidate");
  check("template.receipt_pin",T.current_repair.complete_original_receipt.git_blob_sha1===H.fingerprint(I.failure_receipt).git_blob_sha1&&T.current_repair.complete_original_receipt.sha256===H.fingerprint(I.failure_receipt).sha256,H.fingerprint(I.failure_receipt));
  check("failure.exact_charge",R.current_runner_charge_seconds==="52.806174369"&&R.current_runner_charge_ns===52806174369&&T.current_repair.recovered_whole_runner_seconds===R.current_runner_charge_seconds,"Whole wrapper once; no separate leaf charge");
  check("failure.zero_stages_and_processes",R.stages.length===0&&Object.keys(T.current_repair.original_process_counts).length===6&&Object.values(T.current_repair.original_process_counts).every(x=>x===0),"No tooling/native/provider process entered");
  check("failure.null_runtime_integrity",R.runtime_inputs_unchanged===null&&T.current_repair.runtime_inputs_unchanged===null,"Unknown runtime integrity is not fabricated as true");
  const failed=R.downloads.find(x=>x.status==="INCOMPLETE"&&x.url.endsWith("/Actual196OuterOneGlobal.olean"));
  const succeeded=R.downloads.find(x=>x.status==="COMPLETE"&&x.url.endsWith("/OuterOneThreeColumnImage.olean"));
  check("failure.one_exact_404",failed&&failed.open_attempts[0].http_status===404&&T.current_repair.failed_original_url===failed.url,"Only Actual196OuterOneGlobal raw object404 was observed");
  check("failure.earlier_object_success",succeeded&&succeeded.bytes===590160&&T.current_repair.earlier_successful_original_object_url===succeeded.url,"Earlier OuterOneThreeColumnImage object fetch succeeded");
  check("failure.root_once_ledger",L.unique_b3410_repair01_original_transport_failure_recovery.counted_once===true&&L.unique_b3410_repair01_original_transport_failure_recovery.charge_seconds===R.current_runner_charge_seconds&&L.unique_b3410_repair01_original_transport_failure_recovery.receipt.git_blob_sha1===H.fingerprint(I.failure_receipt).git_blob_sha1,"Bound existing Root reconciliation; no new accounting action");
  check("accounting.exact_observation_strings",T.current_accounting_observation.root_known_lower_bound_seconds==="13038.72149301299265691986"&&T.current_accounting_observation.selected_b3410_known_lower_bound_seconds==="1266.754267375","Global and selected lower bounds remain separately scoped strings");
  check("accounting.fresh_null_unknown_history",T.current_accounting_observation.operative_fresh_root_ledger===null&&T.current_accounting_observation.exact_total_seconds===null&&T.current_accounting_observation.unknown_historical_remainder==="UNQUANTIFIED","No exact total or fresh ledger inferred");
  check("accounting.whole_root_ledger_binding",equal(T.current_accounting_observation.ledger,H.fingerprint(I.root_ledger)),H.fingerprint(I.root_ledger));
  check("capture.root_whole_parts_qualification",T.current_repair.capture.root_reports_all_parts_whole_read===true&&T.current_repair.capture.local_part_downloads===0&&T.current_repair.capture.publication==="447a9df66b27fa59669102304723e9c2a130b323","Root performed26 actual text reads; author retains declared33 manifest joins without replay");
  check("capture.manifest_bound",equal(T.current_repair.capture.manifest,H.fingerprint(I.capture))&&C.fixed_modules===5&&C.text_parts===26,H.fingerprint(I.capture));
  const ids=out.map(x=>x.id);
  return {schema:"p196-b3410-repair02-current-author-static-comparisons-v1",count:out.length,unique_ids:new Set(ids).size===ids.length,all_pass:out.every(x=>x.pass),checks:out,qualification:"Current pure JavaScript DATA/static comparisons only. No Python syntax/compiler run, native/provider execution, original binary fetch, historical suite, or actual part download. Independent review remains required."};
}