function verifyCurrent220Controls(F,C,D,R,H) {
  const rows=[], J=JSON.parse, S=JSON.stringify;
  const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
  const eq=(a,b)=>S(norm(a))===S(norm(b));
  const ck=(id,ok,evidence={})=>{rows.push({id,status:ok?"PASS":"FAIL",evidence});return ok;};
  const pin=s=>H.fingerprint(s), pEq=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
  const paths=Object.keys(F), manifest=new Map(C.manifest.map(x=>[x.path,x]));
  ck("complete_candidate_46_paths",paths.length===46&&manifest.size===46&&eq(paths.slice().sort(),[...manifest.keys()].sort()));
  let total=0;
  for(const p of paths){const got=pin(F[p]);total+=got.bytes;ck("candidate_body:"+p,pEq(got,manifest.get(p))&&manifest.get(p).mode==="100644",got);}
  ck("carrier_descriptor_totals",C.file_count===46&&D.file_count===46&&C.total_member_bytes===total&&D.total_member_bytes===total,{files:46,bytes:total});
  ck("descriptor_complete_manifest",eq(D.files,C.manifest));
  ck("readback_candidate_carrier",R.carrier.git_blob_sha1==="5482269c0eeda1e95a58f5ba2b9681154b08fd91"&&R.leaf_count===46&&R.all_46_raw_text_leaves_equal===true&&R.whole_carrier_equal===true&&R.all_embedded_strings_equal===true,{qualification:"Historical author readback flags authenticated; independent current whole carrier and every embedded body bound above."});
  const runner=F["HOSTED_RUNNER.py"], base=F["reference/baseline217/HOSTED_RUNNER.py"], wf=F["HOSTED_WORKFLOW.yml.txt"], bwf=F["reference/baseline217/HOSTED_WORKFLOW.yml.txt"];
  const delta=J(F["EXACT_CONTROLLER_DELTA.json"]), input=J(F["INPUT_BINDINGS.json"]), activation=J(F["ACTIVATION.TEMPLATE.json"]), graph=J(F["SOURCE_IMPORT_CLOSURE.json"]), closure=J(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]), ident=J(F["ACCEPTED_OBJECT_IDENTITIES_49.json"]), original=J(F["reference/ORIGINAL_CLOSED48_MANIFEST.json"]);
  const baseGraph=J(F["reference/baseline217/SOURCE_IMPORT_CLOSURE.json"]), baseClosure=J(F["reference/baseline217/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]), baseInput=J(F["reference/baseline217/INPUT_BINDINGS.json"]);
  const knownBase={bytes:74035,sha256:"5029212f70585e76dcccb4c90e634007ff17bd39722ee2eebb6a6e57f760ae4b",git_blob_sha1:"0183a250825c494d9be74d21a52d8a411414c664"};
  ck("actual217_runner_pin",pEq(pin(base),knownBase));
  ck("actual217_workflow_pin",pin(bwf).git_blob_sha1==="569133c8d7d902f7336b0aa401571c11ae5b343d");
  ck("actual217_root_review_pin",pin(F["reference/baseline217/ROOT_CURRENT_CONTROL_REVIEW.json"]).git_blob_sha1==="a63a91e7a18ccda27b9e500ccd7be3aeadf257a2");
  ck("actual217_admission_pin",pin(F["reference/baseline217/ROOT_COMPONENT_ADMISSION.json"]).git_blob_sha1==="05bcd5c80cbe9135c26667b89bdfec5ab3026bf0");
  function substitute(text,ops,reverse,label){
    let out=text, iter=reverse?[...ops].reverse():ops;
    for(let i=0;i<iter.length;i++){const o=iter[i], a=reverse?o.after:o.before,b=reverse?o.before:o.after, count=out.split(a).length-1;
      ck(label+":"+(reverse?"inverse:":"forward:")+(o.label||o.id||i),count===o.occurrences&&a.length>0,{occurrences:count,expected:o.occurrences});
      if(count!==o.occurrences||!a.length)throw Error("Exact span mismatch "+label);
      out=out.split(a).join(b);
    }return out;
  }
  ck("13_runner_groups",delta.runner_groups.length===13);
  ck("5_workflow_groups",delta.workflow_groups.length===5);
  ck("whole_runner_forward",substitute(base,delta.runner_groups,false,"runner")===runner);
  ck("whole_runner_inverse",substitute(runner,delta.runner_groups,true,"runner")===base);
  ck("whole_workflow_forward",substitute(bwf,delta.workflow_groups,false,"workflow")===wf);
  ck("whole_workflow_inverse",substitute(wf,delta.workflow_groups,true,"workflow")===bwf);
  function reorder(v,t){
    if(Array.isArray(v)){if(!Array.isArray(t)||v.length!==t.length)throw Error("Order template array mismatch");return v.map((x,i)=>reorder(x,t[i]));}
    if(v&&typeof v==="object"){if(!t||Array.isArray(t)||typeof t!=="object"||!eq(Object.keys(v).sort(),Object.keys(t).sort()))throw Error("Order template key mismatch");return Object.fromEntries(Object.keys(t).map(k=>[k,reorder(v[k],t[k]) ]));}
    return v;
  }
  function applyJSON(doc,ops,reverse,label){
    const out=J(S(doc)), iter=reverse?[...ops].reverse():ops;
    for(let i=0;i<iter.length;i++){const o=iter[i],ks=o.path.slice(1).split("/").map(k=>k.replace(/~1/g,"/").replace(/~0/g,"~"));let obj=out;for(const k of ks.slice(0,-1)){if(!obj||!(k in obj))throw Error("Missing parent "+o.path);obj=obj[k];}
      const k=ks.at(-1),kind=reverse?(o.op==="add"?"remove":o.op==="remove"?"add":o.op):o.op;
      const before=reverse?o.after:o.before,after=reverse?o.before:o.after,has=Object.prototype.hasOwnProperty.call(obj,k);
      const good=kind==="add"?(Array.isArray(obj)?Number(k)>=0&&Number(k)<=obj.length:!has):has&&eq(obj[k],before);
      ck(label+":"+(reverse?"inverse":"forward")+":"+i,good,{op:kind,path:o.path});if(!good)throw Error("JSON preimage mismatch "+label+" "+o.path);
      if(Array.isArray(obj)){const n=Number(k);if(kind==="add")obj.splice(n,0,after);else if(kind==="remove")obj.splice(n,1);else obj[n]=after;}
      else if(kind==="remove")delete obj[k];else obj[k]=after;
    }return out;
  }
  const metaCounts={"SOURCE_IMPORT_CLOSURE.json":18,"CLOSED_ACCEPTED_OBJECT_MANIFEST.json":9,"ACTIVATION.TEMPLATE.json":34,"INPUT_BINDINGS.json":110,"PRESERVED_HISTORY.json":14};
  for(const [p,n]of Object.entries(metaCounts)){
    const v=delta.metadata[p],oldText=F["reference/baseline217/"+p],nowText=F[p],old=J(oldText),now=J(nowText);
    ck("metadata_pins:"+p,pEq(pin(oldText),v.before)&&pEq(pin(nowText),v.after)&&v.operations.length===n&&v.operation_count===n);
    const fw=applyJSON(old,v.operations,false,p),rv=applyJSON(now,v.operations,true,p);
    ck("metadata_forward_exact:"+p,eq(fw,now)&&S(reorder(fw,now),null,2)+"\n"===nowText);
    ck("metadata_inverse_exact:"+p,eq(rv,old)&&S(reorder(rv,old),null,2)+"\n"===oldText);
  }
  function constantList(name){
    const match=runner.match(new RegExp("^"+name+" = (\\[[\\s\\S]*?\\n\\])","m"));if(!match)throw Error("Missing "+name);
    return J(match[1]);
  }
  const selected=constantList("SELECTED_PROVIDERS"),targets=constantList("TARGETS"),spec=targets[0];
  ck("sole_literal_target",targets.length===1&&spec.module==="OneEightLow111FifteenTenExclusion",{module:spec.module});
  const targetText=runner.match(/^TARGETS = (\[[\s\S]*?\n\])/m)[1], outside=targetText.replace(/"(?:\\.|[^"\\])*"/g,'""');
  ck("Python_TARGETS_safe_JSON_subset",!/\b(null|true|false)\b/.test(outside)&&!/[A-Za-z_]/.test(outside),{native_parser_executed:false});
  ck("selected_order_metadata",eq(selected,graph.topological_order)&&eq(selected,input.provider_selection.selected46)&&eq(selected,input.provider_selection.original46)&&eq(selected,closure.objects.map(x=>x.module)));
  ck("current_target_three_metadata_joins",eq(targets,input.ordered_targets)&&eq(activation.target_order,[spec.module])&&eq(closure.target_order,[spec.module]));
  const countNeedles=[
    ["recorded49",'require(len(recorded) == 49 and len({row["module"] for row in recorded}) == 49,'],
    ["selected46",'require(len(SELECTED_PROVIDERS) == 46 and len(set(SELECTED_PROVIDERS)) == 46 and'],
    ["carrier46",'require(len(carriers) == 46 and len({row["module"] for row in carriers}) == 46 and'],
    ["restored46",'require(len(self.provider_paths) == 46, "Selected accepted providers did not all restore")'],
    ["finalized46",'len(self.report["restored_accepted_objects"]) == 46)'],
    ["authority46",'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 46,']
  ];
  const counts=J(F["COUNT_JOIN_EVIDENCE.json"]),lineArray=runner.split("\n");
  for(const [id,text]of countNeedles)ck("live_count_guard:"+id,runner.split(text).length-1===1,{text});
  ck("all_six_pinned_guard_lines",counts.actual_source_lines.length===6&&counts.actual_source_lines.every(x=>lineArray[x.line_number-1]===x.text));
  ck("no_stale47_live_literal",!/\b47\b/.test(runner));
  ck("sole_finalize_count",runner.includes('return len(admitted) == 1')&&runner.includes('"PASS_FIFTEEN_TEN_EXCLUSION_CORE" if len(admitted) == 1')&&activation.maximum_new_targets===1);
  ck("historical49_unchanged",ident.objects.length===49&&new Set(ident.objects.map(x=>x.module)).size===49&&pin(F["ACCEPTED_OBJECT_IDENTITIES_49.json"]).git_blob_sha1==="53ea0733217b4f14eb1891692942cdbbd6f160c0");
  ck("closure46_complete",closure.complete===true&&closure.activation_enabled===false&&eq(closure.unresolved,[])&&closure.objects.length===46&&new Set(selected).size===46);
  const originals=new Map(original.objects.map(x=>[x.module,x])),identMap=new Map(ident.objects.map(x=>[x.module,x])),baseRows=new Map(baseClosure.objects.map(x=>[x.module,x]));
  let raw=0,parts=0;
  for(const row of closure.objects){
    const name=row.module,o=identMap.get(name);
    ck("original_exact_carrier:"+name,eq(row,originals.get(name))&&eq(row,baseRows.get(name)));
    ck("identity_join:"+name,!!o&&o.binding_match===true&&o.symlink===false&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>row.expected_object[k]===o[k]));
    ck("graph_exact_prior_edges:"+name,eq(graph.accepted_imports[name],baseGraph.accepted_imports[name])&&eq(graph.accepted_imports[name],closure.accepted_imports[name]));
    raw+=row.expected_object.bytes;parts+=row.parts.length;
  }
  ck("parts_and_bytes",raw===89813456&&parts===92&&graph.total_object_bytes===raw&&input.provider_selection.encoded_part_count===parts,{raw,parts});
  ck("207_and_unreachable48_excluded",!selected.includes("OneEightLow111FifteenNineRepeatLower")&&!selected.includes("ComplementaryFutureNineStep")&&!selected.includes("ThreeTwelveCarryBalanceReturn"));
  ck("exact_original48_snapshot",original.objects.length===48&&pin(F["reference/ORIGINAL_CLOSED48_MANIFEST.json"]).git_blob_sha1==="b29a48b31914e292fbb5eea52fd848098a4b1dbc"&&pin(F["reference/ORIGINAL_PHYSICAL_CUSTODY48.json"]).git_blob_sha1==="c5b8579150306ca4d547b25301b6bd55f4cfa9dd");
  const visited=new Set(),ext=[],edges=[],positions=new Map(selected.map((x,i)=>[x,i]));
  function visit(n){if(n==="Std")return;if(visited.has(n))return;if(!Object.prototype.hasOwnProperty.call(graph.accepted_imports,n))throw Error("Missing provider "+n);visited.add(n);for(const m of graph.accepted_imports[n]){if(m==="Std")ext.push([n,m]);else{edges.push([n,m]);visit(m);}}}
  graph.direct_imports.forEach(visit);
  ck("exact_minimal46_reachability",visited.size===46&&eq([...visited].sort(),selected.slice().sort()));
  ck("exact_graph_keys",eq(Object.keys(graph.accepted_imports).sort(),selected.slice().sort())&&eq(graph.direct_imports,["HeadTenTransientReflectedCarries"]));
  ck("topology_all62_edges",edges.length===62&&edges.every(([a,b])=>positions.get(b)<positions.get(a)),{project_edges:edges.length});
  ck("only_external_Std",eq(ext,[["P196.Foundations.LychrelDigitSums","Std"]])&&eq(ext,graph.external_edges));
  const src=F["source/"+spec.module+".lean.txt"],audit=F["source/"+spec.module+"Audit.lean.txt"],peer=J(F["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]);
  ck("source_original_pin",pEq(pin(src),{bytes:spec.source_pin[0],sha256:spec.source_pin[1],git_blob_sha1:spec.source_git_sha1})&&spec.source_git_sha1==="84b574e79d09d958bdc715fc0daf71cb069405b0");
  ck("full_audit_original_pin",pEq(pin(audit),{bytes:spec.audit_pin[0],sha256:spec.audit_pin[1],git_blob_sha1:spec.audit_git_sha1})&&spec.audit_git_sha1==="2a8bc1614932a37ec9f1e1b2024a8cef4a9dc3b1");
  ck("genuine_source_peer_unchanged",pin(F["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1==="514570c5ca657e74a7874df7b448533279f71f2a"&&peer.coverage.current_independent_comparisons===69&&peer.coverage.manual_assessments===12&&peer.status==="PASS_SOURCE_ONLY_NATIVE_VERIFICATION_REQUIRED");
  ck("full18_reused_literal_scope",eq(peer.coverage.public_arities,[18,26])&&eq(peer.coverage.literal_arities,[18,26])&&pEq(peer.source_bindings[spec.module+".lean"],pin(src))&&pEq(peer.source_bindings[spec.module+"Audit.lean"],pin(audit))&&spec.literal_declarations===1&&input.source_scope.wrapper26_selected===false,{new_source_review_executed:false});
  const commands=t=>t.split("\n").filter(l=>/^#(?:check|print axioms)\s/.test(l));
  const imports=t=>t.split("\n").filter(l=>/^import\s/.test(l)).map(l=>l.replace(/^import\s+/,"").trim());
  ck("exact_source_query_stream",eq(commands(src),spec.source_commands));
  ck("exact_full_audit_query_stream",eq(commands(audit),spec.audit_commands));
  ck("exact_source_import",eq(imports(src),["HeadTenTransientReflectedCarries"])&&eq(spec.source_imports,imports(src))&&eq(imports(audit),[spec.module])&&eq(spec.audit_imports,imports(audit)));
  const exp=[["check","P196.Research."+spec.module+".same_matched_six_fifteen_current_ten_impossible"],["axioms","P196.Research."+spec.module+".same_matched_six_fifteen_current_ten_impossible"],["check","P196.Research."+spec.module+"LiteralAudit.literal_same_matched_six_fifteen_current_ten_impossible"],["axioms","P196.Research."+spec.module+"LiteralAudit.literal_same_matched_six_fifteen_current_ten_impossible"]];
  ck("four_exact_qualified_queries",eq([...spec.source_queries,...spec.audit_queries],exp)&&eq(D.target.all_ordered_queries,exp)&&D.target.source_query_count===2&&D.target.audit_query_count===2);
  const pinsMap={runner:"HOSTED_RUNNER.py",workflow:"HOSTED_WORKFLOW.yml.txt",activation_template:"ACTIVATION.TEMPLATE.json",source:"source/"+spec.module+".lean.txt",full_literal_audit:"source/"+spec.module+"Audit.lean.txt",independent_source_peer:"reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json",source_handoff:"reference/source_peer/SOURCE_HANDOFF.json",source_readback:"reference/source_peer/SOURCE_READBACK.json",source_peer_descriptor:"reference/source_peer/PEER_DESCRIPTOR.json",source_peer_readback:"reference/source_peer/PEER_WHOLE_READBACK.json",identity49:"ACCEPTED_OBJECT_IDENTITIES_49.json",closed46:"CLOSED_ACCEPTED_OBJECT_MANIFEST.json",closure_graph:"SOURCE_IMPORT_CLOSURE.json",standard_library:"STANDARD_LIBRARY_PINS.json",preserved_history:"PRESERVED_HISTORY.json"};
  for(const[k,p]of Object.entries(pinsMap))ck("input_body_pin:"+k,pEq(input.pins[k],pin(F[p])));
  function section(s,a,b){const i=s.indexOf(a);if(i<0)throw Error("Section start missing "+a);const j=b?s.indexOf(b,i+a.length):s.length;if(j<0)throw Error("Section end missing "+b);return s.slice(i,j);}
  for(const[a,b,label]of [
    ["def parse_queries(","class Run:","query_parser"],
    ["    def stage(","    def fetch_source(","bounded_subprocess_engine"],
    ["    def fetch_source(","    def restore_providers(","exact_source_fetch"],
    ["    def execute(","    def finalize(","three_native_stages"],
    ["def emit_leaf_failure_excerpt(","def emit_public_admitted_evidence(","failure_hook"],
    ["def emit_public_admitted_evidence(","def main():","public_evidence_helper"]
  ]){const x=section(runner,a,b),y=section(base,a,b);ck("protected_exact:"+label,x===y,{bytes:pin(x).bytes});}
  ck("helper_exact_approved_blob",pin(F["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df"&&runner.includes(F["PUBLIC_EVIDENCE_EXPORT.py"]));
  ck("failure_hook_exact_approved_blob",pin(F["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]).git_blob_sha1==="accb9c193392ce15d807f16fe6f70cf7e31e1fa7"&&runner.includes(F["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]));
  ck("main_control_delta_only_label",section(runner,"def main():",null).replace("Pinned historical49 identities; fixed original46 selection","Pinned original identities plus207 custody")===section(base,"def main():",null));
  const limits={memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1};
  ck("all_resource_metadata_exact",eq(input.resources,limits)&&eq(activation.limits,limits)&&eq(D.resources,limits)&&eq(baseInput.resources,limits)&&input.runner_budget_seconds===750&&input.final_reserve_seconds===30&&input.job_minutes===14);
  ck("runtime_and_Std_unchanged",eq(input.runtime,baseInput.runtime)&&pin(F["STANDARD_LIBRARY_PINS.json"]).git_blob_sha1==="126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6");
  ck("activation_really_disabled",activation.enabled===false&&activation.activation_id===null&&activation.approved_preparation_commit===null&&activation.approved_task_id===null&&activation.task===null&&activation.current_control_review_pin===null);
  ck("dedup_and_ledger_unset",activation.deduplication.selected_target_scope_checked===false&&activation.deduplication.no_other_selected_target_launch_active===false&&activation.deduplication.no_observed_selected_target_acceptance===false&&activation.prior_accounting.all_column50_known_lower_bound_seconds===null&&activation.prior_accounting.prior_consumed_seconds===null&&activation.prior_accounting.all_column50_seconds===null);
  ck("no_activation_body",!paths.some(p=>p==="ACTIVATION.json"||p.endsWith("/ACTIVATION.json")));
  ck("current_review_grant_unset",Object.values(input.authority).every(x=>x===null)&&Object.values(D.authority).every(x=>x===null));
  ck("fresh_claim_guard_exact",runner.includes('bool(task["taskId"].strip())')&&runner.includes('bool(activation["approved_task_id"].strip())')&&runner.includes('task["agentNumber"] == 516')&&runner.includes('task["status"] == "active"')&&runner.includes('int(time.time() * 1000) < task["expiresAt"]'));
  ck("no_provider_compile_replay_grant",eq(activation.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:46,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
  ck("current_workflow_runner_pin_twice",wf.split(pin(runner).sha256).length-1===2&&activation.approved_runner_sha256===pin(runner).sha256&&activation.approved_workflow_sha256===pin(wf).sha256);
  ck("current_closure_and_identity_pin",eq(activation.closed_manifest_pin,[pin(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,pin(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256])&&activation.physical_custody_sha256===pin(F["ACCEPTED_OBJECT_IDENTITIES_49.json"]).sha256);
  ck("dedicated_push_route_and_full_artifact",wf.includes("      - "+D.proposed_root+"/ACTIVATION.json")&&wf.includes("      - p196-custody/f86-v163-recovery")&&wf.includes("permissions: {}")&&wf.includes("cancel-in-progress: false")&&wf.includes("if: always()")&&wf.includes("if-no-files-found: error")&&wf.includes("compression-level: 0")&&wf.includes("retention-days: 90"));
  const history=J(F["PRESERVED_HISTORY.json"]),oldHistory=J(F["reference/baseline217/PRESERVED_HISTORY.json"]);
  ck("old_history_events_exact_prefix",history.events.length===oldHistory.events.length+4&&eq(history.events.slice(0,oldHistory.events.length),oldHistory.events));
  const decimal=s=>{const[a,b=""]=s.split(".");return BigInt(a)*10n**18n+BigInt((b+"0".repeat(18)).slice(0,18));};
  for(const e of history.events.slice(-4))ck("new_closed_charge:"+e.kind,decimal(e.prior_known_lower_bound_seconds)+decimal(e.actual_added_seconds)===decimal(e.new_known_lower_bound_seconds)&&e.already_counted_once===true);
  ck("frozen_4964_qualified",history.latest_observation.known_lower_bound_seconds==="4964.8650550499926"&&input.accounting.latest_observed_known_lower_bound==="4964.8650550499926"&&D.accounting.prepared_snapshot_known_lower_bound==="4964.8650550499926");
  const late=D.accounting.latest_Root_observation;
  ck("late218_charge_exact_separate",late.scope==="218"&&late.admission_commit==="c3af2ca240acbe4912e2a28457d25f0ea38ab329"&&late.actual_added_seconds==="54.266697159"&&decimal(late.prior_known_lower_bound_seconds)+decimal(late.actual_added_seconds)===decimal(late.new_known_lower_bound_seconds)&&late.new_known_lower_bound_seconds==="5019.1317522089926"&&late.fresh_activation_ledger===null);
  ck("permanent_unknown_no_total_claim",input.accounting.exact_total===null&&D.accounting.exact_total===null&&history.latest_observation.exact_total_seconds===null&&activation.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&activation.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED"&&input.accounting.extra_helper_elapsed_zero_claimed===false);
  const auth=J(F["AUTHOR_CONTROL_OBSERVATIONS.json"]);
  ck("author73_authenticated_not_run",auth.current_pass===73&&auth.current_fail===0&&auth.checks.length===73&&auth.checks.every(x=>x.status==="PASS"));
  ck("preserved_prefreeze_observations",!!F["history/PREFREEZE_DATA_INPUT_RECIPE.json"]&&!!F["PREFREEZE_RECIPE_PIN_CORRECTION.json"]&&D.descriptor_only_metadata_correction.changed_controller_carrier_or_leaf_bodies===false);
  ck("source_and_native_unexecuted_by_preparer",Object.values(input.execution).every(v=>v===0)&&D.execution.native===0&&D.execution.controller===0&&D.execution.provider_compile===0&&D.execution.provider_replay===0);
  return {schema:"p196-audit-independent-sole220-current-control-checks-v1",checks:rows,pass:rows.filter(x=>x.status==="PASS").length,fail:rows.filter(x=>x.status==="FAIL").length,actual_source_review_runs:0,author73_runs:0,old_control_suite_runs:0,native_runs:0,controller_runs:0,provider_runs:0,executor_probes:0,summary:{selected46:46,identity49:49,parts92:92,raw_object_bytes:raw,queries:exp,runner_groups:13,workflow_groups:5,metadata_operations:metaCounts}};
}
