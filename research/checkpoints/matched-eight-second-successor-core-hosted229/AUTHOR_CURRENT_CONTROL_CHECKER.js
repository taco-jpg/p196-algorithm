function verify229CurrentControls(F,B,E,C,H,U) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error("Current229 author check: "+name);},fp=x=>H.fingerprint(x),pinEq=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 const runner=F["HOSTED_RUNNER.py"],workflow=F["HOSTED_WORKFLOW.yml.txt"],delta=JSON.parse(F["EXACT_CONTROLLER_DELTA.json"]),input=JSON.parse(F["INPUT_BINDINGS.json"]),template=JSON.parse(F["ACTIVATION.TEMPLATE.json"]),manifest=JSON.parse(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),ids=JSON.parse(F["ACCEPTED_OBJECT_IDENTITIES_52.json"]),graph=JSON.parse(F["SOURCE_IMPORT_CLOSURE.json"]),counts=JSON.parse(F["COUNT_JOIN_EVIDENCE.json"]),target=E.target;
 ck("exact sole target matches Python literal",eq(JSON.parse(runner.match(/\nTARGETS = ([\s\S]*?)\nSTANDARD_PINS =/)[1]),[target]));
 ck("input ordered target matches actual runner",eq(input.ordered_targets,[target]));
 ck("standalone target specification matches actual runner",eq(JSON.parse(F["TARGET_SPEC.json"]),[target]));
 function pyCompatible(x){return typeof x==="string"||typeof x==="number"||(Array.isArray(x)&&x.every(pyCompatible))||(x!==null&&typeof x==="object"&&Object.values(x).every(pyCompatible));}
 ck("Python target literal has no JSON-only null/boolean values",pyCompatible(target));
 for(const [label,ops,before,after]of [["runner",delta.runner_operations,B["HOSTED_RUNNER.py"],runner],["workflow",delta.workflow_operations,B["HOSTED_WORKFLOW.yml.txt"],workflow]]){
  let text=before;
  for(const o of ops){ck(label+" exact preimage "+o.label,text.split(o.before).length-1===o.count);text=text.split(o.before).join(o.after);}
  ck(label+" complete forward equality",text===after);
  for(const o of [...ops].reverse()){ck(label+" exact inverse preimage "+o.label,text.split(o.after).length-1===o.count);text=text.split(o.after).join(o.before);}
  ck(label+" complete inverse equality",text===before);
 }
 ck("exact runner16 workflow10 groups",delta.runner_operations.length===16&&delta.workflow_operations.length===10);
 for(const d of delta.metadata){
  const before=F[d.before_path],after=F[d.after_path];
  ck("metadata before whole pin "+d.before_path,pinEq(fp(before),d.before));
  ck("metadata after whole pin "+d.after_path,pinEq(fp(after),d.after));
  ck("metadata full forward "+d.after_path,U.applyJsonDelta(before,d,false)===after);
  ck("metadata full inverse "+d.after_path,U.applyJsonDelta(after,d,true)===before);
 }
 ck("source is exact previously peered b664",fp(E.source).git_blob_sha1==="b664f6b1a672e72ef30d3006073ea21ae00988dd");
 ck("audit is exact previously peered74b",fp(E.audit).git_blob_sha1==="74b091ab184ed581766c3ac3e84031f0934148a6");
 ck("source output body exact",F["source/"+target.module+".lean.txt"]===E.source);
 ck("full literal body exact",F["source/"+target.module+"Audit.lean.txt"]===E.audit);
 for(const [kind,raw,commands,queries,namespace]of [
 ["source",E.source,target.source_commands,target.source_queries,"P196.Research.OneEightLow111MatchedEightSecondSuccessor"],
 ["audit",E.audit,target.audit_commands,target.audit_queries,"P196.Research.OneEightLow111MatchedEightSecondSuccessorAudit"]]){
  const actual=raw.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
  ck(kind+" exact ordered commands",eq(actual,commands));
  ck(kind+" four full qualified query outputs",queries.length===4&&eq(queries,commands.map(x=>x.startsWith("#check ")?["check",namespace+"."+x.slice(7)]:["axioms",namespace+"."+x.slice(14)])));
 }
 ck("two full literal declarations",target.literal_declarations===2&&(E.audit.match(/^theorem literal_/gm)||[]).length===2);
 ck("source peer remains current158/18",JSON.parse(E.source_peer).current_data.count===158&&JSON.parse(E.source_peer).manual_assessments.length===18);
 ck("source-only229 peer is reused without new source suite",input.reused_source_peer.source_suite_rerun===0&&input.reused_source_peer.source_or_audit_changes_since_peer===0);
 const oldIds=JSON.parse(B["ACCEPTED_OBJECT_IDENTITIES_51.json"]),oldManifest=JSON.parse(B["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
 ck("all51 prior identity rows exact",eq(ids.objects.slice(0,51),oldIds.objects));
 ck("all35 prior carrier rows and62 parts exact",eq(manifest.objects.slice(0,35),oldManifest.objects));
 ck("precisely one actual parent append",ids.objects.length===52&&manifest.objects.length===36&&ids.objects[51].module==="OneEightLow111SmallSurvivorSuccessor"&&manifest.objects[35].module===ids.objects[51].module);
 ck("exact no-fresh-presence qualification",ids.objects[51].exists===null&&ids.objects[51].resolved_path===null&&ids.objects[51].unchanged_during_read===null);
 const parent=manifest.objects[35],transport=JSON.parse(E.parent_transport),admission=JSON.parse(E.parent_admission);
 ck("parent object same as Root actual admission",eq(parent.expected_object,{module:transport.module,...admission.actual_generated_object})&&eq(transport.original_object,admission.actual_generated_object));
 ck("parent original source/audit accepted",admission.exact_source===fp(E.parent_source).git_blob_sha1&&admission.exact_audit===fp(E.parent_audit).git_blob_sha1);
 ck("actual parent44 successful intake checks",admission.root_independent_checks.length===44&&admission.root_independent_checks.every(x=>x.pass));
 ck("actual parent three recorded native gates",eq(admission.actual_gate_commands.map(x=>[x.kind,x.returncode]),[["compile",0],["default_replay",0],["full_literal_audit",0]]));
 ck("actual parent original opaque receipt exact",F["accepted228/LEAN_VERIFICATION.redacted.json"]===E.parent_receipt&&pinEq(fp(E.parent_receipt),E.parent_receipt_ref));
 ck("actual parent original admission and transport bodies exact",F["accepted228/ROOT_COMPONENT_ADMISSION.json"]===E.parent_admission&&F["accepted228/OBJECT_TRANSPORT.json"]===E.parent_transport);
 for(let i=0;i<transport.parts.length;i++)ck("new original parent part "+(i+1),eq(parent.parts[i],{...transport.parts[i],commit:E.parent_admission_ref.commit}));
 ck("derived36/52/72/81937768 totals",manifest.objects.length===36&&ids.objects.length===52&&manifest.objects.reduce((s,x)=>s+x.parts.length,0)===72&&manifest.objects.reduce((s,x)=>s+x.expected_object.bytes,0)===81937768);
 ck("graph parent import edge actual",eq(graph.accepted_imports.OneEightLow111SmallSurvivorSuccessor,["OneEightLow111FifteenSixReduction"]));
 ck("minimal source closure matches frozen derivation",eq(graph.topological_order,C.derived_order)&&eq(input.provider_selection.selected36,C.derived_order)&&Object.keys(manifest.accepted_imports).length===36);
 ck("new target never accepted as its own provider",!ids.objects.some(x=>x.module===target.module)&&!manifest.objects.some(x=>x.module===target.module));
 ck("sole source and manifest target order",eq(template.target_order,[target.module])&&eq(manifest.target_order,[target.module])&&template.maximum_new_targets===1);
 ck("closed manifest current actual identities",manifest.complete===true&&manifest.activation_enabled===false&&eq(manifest.unresolved,[])&&manifest.physical_custody_sha256===fp(F["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256);
 for(const [name,count]of Object.entries(C.counts)){
  const g=counts.gates.find(x=>x.name===name);
  ck("current count join "+name,input.count_joins[name]===count&&counts.counts[name]===count&&g.count===count&&runner.includes(g.selector)&&runner.split("\n")[g.line-1]===g.text);
 }
 ck("actual authorization count36",template.provider_restoration.accepted_modules===36);
 ck("no remaining historical count enforcement35/51",!runner.split("\n").some(x=>/\b(?:35|51)\b/.test(x)&&!/sha256|sha1|[a-f0-9]{40}/.test(x)));
 for(const [key,path]of Object.entries(input.pin_paths))ck("whole current input join "+key,typeof F[path]==="string"&&pinEq(fp(F[path]),input.pins[key]));
 ck("current template runner pin",template.approved_runner_sha256===fp(runner).sha256);
 ck("current template workflow pin",template.approved_workflow_sha256===fp(workflow).sha256);
 ck("current template custody and manifest pins",template.physical_custody_sha256===fp(F["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256&&eq(template.closed_manifest_pin,[fp(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,fp(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
 ck("workflow actual runner pin twice",workflow.split(fp(runner).sha256).length-1===2);
 ck("workflow current identity path twice",workflow.split("ACCEPTED_OBJECT_IDENTITIES_52.json").length-1===2);
 ck("workflow current identity full pin",workflow.includes("len(custody)=="+fp(F["ACCEPTED_OBJECT_IDENTITIES_52.json"]).bytes)&&workflow.includes(fp(F["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256));
 const oldWorkflow=B["HOSTED_WORKFLOW.yml.txt"],fetchSpan=s=>s.slice(s.indexOf("def fetch("),s.indexOf("source=fetch("));
 ck("exact approved transport02 retry span",fetchSpan(oldWorkflow)===fetchSpan(workflow)&&fetchSpan(workflow).length>1000);
 ck("unchanged full public evidence helper",F["PUBLIC_EVIDENCE_EXPORT.py"]===B["PUBLIC_EVIDENCE_EXPORT.py"]&&runner.includes(B["PUBLIC_EVIDENCE_EXPORT.py"]));
 ck("unchanged full query parser",runner.slice(runner.indexOf("def parse_queries("),runner.indexOf("class Run:"))===B["HOSTED_RUNNER.py"].slice(B["HOSTED_RUNNER.py"].indexOf("def parse_queries("),B["HOSTED_RUNNER.py"].indexOf("class Run:")));
 ck("unchanged full actual subprocess stage",runner.slice(runner.indexOf("    def stage("),runner.indexOf("    def fetch_source("))===B["HOSTED_RUNNER.py"].slice(B["HOSTED_RUNNER.py"].indexOf("    def stage("),B["HOSTED_RUNNER.py"].indexOf("    def fetch_source(")));
 ck("unchanged exact failure excerpt hook",runner.slice(runner.indexOf("def emit_leaf_failure_excerpt("),runner.indexOf("def emit_public_admitted_evidence("))===B["HOSTED_RUNNER.py"].slice(B["HOSTED_RUNNER.py"].indexOf("def emit_leaf_failure_excerpt("),B["HOSTED_RUNNER.py"].indexOf("def emit_public_admitted_evidence(")));
 ck("same memory CPU wall stack limits",eq(input.resources,JSON.parse(B["INPUT_BINDINGS.json"]).resources)&&eq(template.limits,JSON.parse(B["ACTIVATION.TEMPLATE.json"]).limits));
 ck("same750 budget30 reserve14 minute job",input.runner_budget_seconds===750&&input.final_reserve_seconds===30&&input.job_minutes===14&&workflow.includes("timeout-minutes: 14")&&workflow.includes("timeout-minutes: 13"));
 ck("unchanged original standard-library map",F["STANDARD_LIBRARY_PINS.json"]===B["STANDARD_LIBRARY_PINS.json"]);
 ck("exact current owner797 enforcement",runner.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&template.required_actual_actor.agentNumber===797);
 ck("no actual task/grant/activation/current review",template.enabled===false&&template.task===null&&template.activation_id===null&&template.approved_task_id===null&&template.approved_preparation_commit===null&&template.current_control_review_pin===null&&Object.values(input.authority).every(x=>x===null));
 ck("operative ledger remains unset",template.prior_accounting.all_column50_known_lower_bound_seconds===null&&input.authority.operative_ledger===null);
 ck("old70705 exact-total unknown preserved",template.prior_accounting.prior_consumed_seconds===null&&template.prior_accounting.all_column50_seconds===null&&template.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&template.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
 ck("current observed lower bound exact",input.accounting.known_lower_bound_seconds==="5779.5967993129926"&&template.latest_root_accounting_observation.known_lower_bound_seconds==="5779.5967993129926");
 const ns=x=>{const [a,b=""]=x.split(".");return BigInt(a)*10000000000000n+BigInt(b.padEnd(13,"0"));};
 ck("actual parent charge once gives current lower bound",ns("5686.9753128979926")+ns("92.621486415")===ns("5779.5967993129926"));
 ck("prior raw failure receipt retained exact",F["failure228/LEAN_VERIFICATION.redacted.json"]===B["failure228/LEAN_VERIFICATION.redacted.json"]);
 ck("prior raw failed compile log exact",F["failure228/compile.log"]===B["failure228/compile.log"]);
 ck("prior entire history event prefix retained",eq(JSON.parse(F["PRESERVED_HISTORY.json"]).events.slice(0,JSON.parse(B["PRESERVED_HISTORY.json"]).events.length),JSON.parse(B["PRESERVED_HISTORY.json"]).events));
 ck("prior frozen13-body229 draft exact",F["history/FROZEN229_DRAFT_CARRIER.json"]===E.frozen_draft&&fp(E.frozen_draft).git_blob_sha1==="afcf4a1465e7b85bb9cbc8c8ab8671de890ff0f4");
 ck("bootstrap429 actual failure retained",F["failure_bootstrap429/ROOT_BOOTSTRAP_FAILURE.json"]===E.bootstrap_failure&&input.accounting.closed_additions[1].bootstrap_transport_seconds===null);
 ck("new author execution scope all zero",Object.values(input.execution).every(x=>x===0));
 return {schema:"p196-sole229-current-author-control-checks-v1",status:"PASS_CURRENT_DATA_ONLY",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,source_suite_runs:0,old_control_suite_runs:0,native_or_provider_execution:0};
}
