function verify226Controls(files, fingerprint, inverseHelpers) {
 const checks=[];function record(name,pass,details){checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});}
 const json=p=>JSON.parse(files[p]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const runner=files["HOSTED_RUNNER.py"],workflow=files["HOSTED_WORKFLOW.yml.txt"];
 const oldRunner=files["reference/baseline221/HOSTED_RUNNER.py"],oldWorkflow=files["reference/baseline221/HOSTED_WORKFLOW.yml.txt"];
 const delta=json("EXACT_CONTROLLER_DELTA.json"),input=json("INPUT_BINDINGS.json"),template=json("ACTIVATION.TEMPLATE.json");
 const manifest=json("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),graph=json("SOURCE_IMPORT_CLOSURE.json"),ids=json("ACCEPTED_OBJECT_IDENTITIES_50.json");
 const oldManifest=json("reference/baseline221/CLOSED_ACCEPTED_OBJECT_MANIFEST.json");
 const oldInput=json("reference/baseline221/INPUT_BINDINGS.json"),oldTemplate=json("reference/baseline221/ACTIVATION.TEMPLATE.json");
 const foundation="P196.Foundations.LychrelDigitSums";
 function reverse(text,groups,part) {
   for(const [index,g] of [...groups].reverse().entries()){
     record(part+" inverse after pin "+index,eq(fingerprint(text),g.whole_after));
     record(part+" inverse multiplicity "+index,text.split(g.after).length-1===g.occurrences);
     text=text.split(g.after).join(g.before);
     record(part+" inverse before pin "+index,eq(fingerprint(text),g.whole_before));
   }return text;
 }
 record("runner whole exact inverse",reverse(runner,delta.runner,"runner")===oldRunner);
 record("workflow whole exact inverse",reverse(workflow,delta.workflow,"workflow")===oldWorkflow);
 record("runner twelve scoped groups",delta.runner.length===12);
 record("workflow five scoped groups",delta.workflow.length===5);
 for(const [path,binding]of Object.entries(delta.metadata)){
   const beforeText=files[binding.preimage_path],afterText=files[path];
   record("metadata before pin "+path,eq(fingerprint(beforeText),binding.before));
   record("metadata after pin "+path,eq(fingerprint(afterText),binding.after));
   const generated=inverseHelpers.makeMetadataInverse(beforeText,afterText,fingerprint);
   record("metadata exact operations "+path,eq(generated.operations,binding.operations));
   record("metadata complete inverse "+path,generated.whole_forward_exact&&generated.whole_inverse_exact);
 }
 for(const [key,path]of Object.entries(input.pin_paths))record("current input whole pin "+key,eq(fingerprint(files[path]),input.pins[key]),path);
 const selectedText=runner.slice(runner.indexOf("SELECTED_PROVIDERS = ")+21,runner.indexOf("TARGETS = ")).trim();
 const targetsText=runner.slice(runner.indexOf("TARGETS = ")+10,runner.indexOf("STANDARD_PINS = ")).trim();
 const selected=JSON.parse(selectedText),targets=JSON.parse(targetsText),target=targets[0];
 record("selected Python literal equals one Foundation",eq(selected,[foundation]));
 record("TARGETS literal contains no unsupported JSON-only bare words",!/\b(?:null|true|false)\b/.test(targetsText.replace(/"(?:[^"\\]|\\.)*"/g,'""')));
 record("one new target",targets.length===1&&target.module==="SixElevenFutureSupport");
 record("input target equals exact Python literal",eq(input.ordered_targets,targets));
 const source=files["source/SixElevenFutureSupport.lean.txt"],audit=files["source/SixElevenFutureSupportAudit.lean.txt"];
 for(const [kind,body]of [["source",source],["audit",audit]]){
   const p=fingerprint(body);
   record(kind+" complete byte SHA pin",eq([p.bytes,p.sha256],target[kind+"_pin"]));
   record(kind+" complete Git pin",p.git_blob_sha1===target[kind+"_git_sha1"]);
   record(kind+" exact imports",eq([...body.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),target[kind+"_imports"]));
   record(kind+" exact command stream",eq(body.split("\n").filter(x=>x.trimStart().startsWith("#")),target[kind+"_commands"]));
 }
 record("source exact reviewed pin",target.source_git_sha1==="4c498917fea8f1949c249ce2a4d710ea51549096");
 record("audit exact reviewed pin",target.audit_git_sha1==="b735c02f537e0759134d2da9980b7380a31451e2");
 record("source outputs two",target.source_queries.length===2&&target.source_commands.length===2);
 record("audit outputs four",target.audit_queries.length===4&&target.audit_commands.length===4);
 record("audit re-queries original exact pair",eq(target.audit_queries.slice(0,2),target.source_queries));
 record("audit literal exact namespace",eq(target.audit_queries.slice(2),[["check","P196.Research.SixElevenFutureSupportAudit.literal_same_six_eleven_future_successor_support"],["axioms","P196.Research.SixElevenFutureSupportAudit.literal_same_six_eleven_future_successor_support"]]));
 record("one complete literal",target.literal_declarations===1&&(audit.match(/^(?:theorem|example)\s+(?:literal_[A-Za-z0-9_]+)?/gm)||[]).length===1);
 record("public/full literal arities14 retained metadata",eq(input.source_scope.public_arities,[14])&&eq(input.source_scope.full_literal_arities,[14]));
 record("original26 excluded",input.source_scope.wrapper26_selected===false&&target.module!=="OneEightLow111Q4FifteenSixFutureFilter");
 record("genuine source authority reused",target.source_review_blob==="7f76357b9be5ae932b059065a20f5b8b8aed4b3d"&&input.reused_source_peer.comparisons===170&&input.reused_source_peer.assessments===18&&input.reused_source_peer.source_review_rerun===0);
 record("current source publication exact",json("CURRENT_SOURCE_PUBLICATION.json").commit==="533c39a33e16dd1c2327862235bdc909ed8806ea");
 record("historical50 original body pin",fingerprint(files["ACCEPTED_OBJECT_IDENTITIES_50.json"]).git_blob_sha1==="56a87fbf7ba048dd1130848a384589ca3c82dc26");
 record("historical50 distinct module rows",ids.objects.length===50&&new Set(ids.objects.map(x=>x.module)).size===50);
 record("one carrier",manifest.objects.length===1&&manifest.objects[0].module===foundation);
 const row=manifest.objects[0],oldRow=oldManifest.objects.find(x=>x.module===foundation),identity=ids.objects.find(x=>x.module===foundation);
 record("complete Foundation carrier row unchanged",eq(row,oldRow));
 record("original Foundation byte identity",identity.bytes===13922984&&identity.sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"&&identity.git_blob_sha1==="63f80c5d3211e3835241337b7622593246519fb3");
 record("Foundation expected object equals historical binding",row.expected_object.bytes===identity.bytes&&row.expected_object.sha256===identity.sha256&&row.expected_object.git_blob_sha1===identity.git_blob_sha1&&row.expected_object.permissions===identity.permissions);
 record("eleven exact existing parts",row.parts.length===11);
 row.parts.forEach((part,index)=>{
  record("Foundation ordered part "+(index+1),part.order===index+1);
  record("Foundation full inherited part "+(index+1),eq(part,oldRow.parts[index]));
  record("Foundation immutable locator "+(index+1),/^[0-9a-f]{40}$/.test(part.commit)&&/^[0-9a-f]{40}$/.test(part.git_blob_sha1)&&/^[0-9a-f]{64}$/.test(part.sha256));
 });
 record("manifest complete disabled",manifest.complete===true&&manifest.activation_enabled===false&&eq(manifest.unresolved,[]));
 record("manifest target identity",eq(manifest.target_order,[target.module]));
 record("manifest physical custody equals unchanged50",manifest.physical_custody_sha256===fingerprint(files["ACCEPTED_OBJECT_IDENTITIES_50.json"]).sha256);
 record("Foundation only accepted import graph",eq(manifest.accepted_imports,{[foundation]:["Std"]}));
 record("graph target direct imports exact source",eq(graph.direct_imports,target.source_imports)&&eq(target.source_imports,[foundation]));
 record("provider union equals reachable import closure",eq(graph.topological_order,[foundation])&&eq(Object.keys(manifest.accepted_imports),[foundation]));
 record("all other49 identities excluded",graph.excluded_historical_modules.length===49&&!graph.excluded_historical_modules.includes(foundation));
 record("no current cache availability claim",graph.current_physical_presence_claimed===false&&input.provider_selection.current_physical_presence_claimed===false);
 record("six joined counts",eq(input.count_joins,{historical:50,selected:1,carriers:1,restored:1,finalized:1,authority:1}));
 for(const [name,needle]of [
  ["historical",'len(recorded) == 50 and len({row["module"] for row in recorded}) == 50'],
  ["selected","len(SELECTED_PROVIDERS) == 1 and len(set(SELECTED_PROVIDERS)) == 1"],
  ["carriers",'len(carriers) == 1 and len({row["module"] for row in carriers}) == 1'],
  ["restored",'len(self.provider_paths) == 1'],
  ["finalized",'len(self.report["restored_accepted_objects"]) == 1'],
  ["authority",'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 1']
 ])record("operative "+name+" count",runner.split(needle).length-1===1);
 record("no inherited34 count gate",!/(?:==\s*34\b|"accepted_modules":\s*34\b)/.test(runner));
 record("authority selected count1",template.provider_restoration.accepted_modules===1);
 record("provider stages forbidden",eq(template.provider_restoration,{mode:"EXACT_ACCEPTED_OBJECT_BYTES_ONLY",accepted_modules:1,provider_compile_count:0,provider_replay_count:0,new_provider_mathematical_credit:0}));
 function between(text,start,end){const a=text.indexOf(start),b=text.indexOf(end,a);if(a<0||b<0)throw new Error("Missing engine marker "+start);return text.slice(a,b);}
 for(const [name,start,end]of [
 ["paired query parser","def parse_queries","class Run:"],
 ["native resource and process engine","    def remaining(","    def restore_providers("],
 ["full compile replay audit sequence","    def execute(","    def finalize("],
 ["failure excerpt hook","def emit_leaf_failure_excerpt","def emit_public_admitted_evidence"],
 ["public evidence helper","def emit_public_admitted_evidence","def main():"]
 ])record(name+" unchanged",between(runner,start,end)===between(oldRunner,start,end));
 const main=runner.slice(runner.indexOf("def main():")),oldMain=oldRunner.slice(oldRunner.indexOf("def main():"));
 record("main cleanup/finalization/export order unchanged",main===oldMain);
 record("exact approved helper body",fingerprint(files["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df");
 record("exact approved failure-hook body",fingerprint(files["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]).git_blob_sha1==="accb9c193392ce15d807f16fe6f70cf7e31e1fa7");
 record("resources identical to actual baseline",eq(input.resources,oldInput.resources)&&eq(template.limits,oldTemplate.limits));
 record("600CPU600wall8GiB64MiB",template.limits.cpu_seconds===600&&template.limits.wall_seconds===600&&template.limits.memory_bytes===8589934592&&template.limits.stack_bytes===67108864);
 record("750s budget30s reserve14min job unchanged",input.runner_budget_seconds===750&&input.final_reserve_seconds===30&&input.job_minutes===14);
 record("Std1471 full pin unchanged",fingerprint(files["STANDARD_LIBRARY_PINS.json"]).git_blob_sha1==="126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6");
 record("all runtime metadata unchanged",eq(input.runtime,oldInput.runtime));
 record("sole success count remains1",runner.includes('return len(admitted) == 1')&&!runner.includes('return len(admitted) == 2'));
 record("correct226 success and authority status",runner.includes('"PASS_SIX_ELEVEN_FUTURE_SUPPORT_CORE"')&&runner.includes('"ROOT_APPROVED_SIX_ELEVEN_FUTURE_SUPPORT_CORE_ACCEPTED_OBJECTS_ONLY"'));
 record("isolated226 packet",runner.includes('PACKET = "research/checkpoints/six-eleven-future-support-core-hosted226"'));
 record("workflow only existing branch and226 activation",workflow.includes("p196-custody/f86-v163-recovery")&&workflow.includes("research/checkpoints/six-eleven-future-support-core-hosted226/ACTIVATION.json")&&!workflow.includes("workflow_dispatch"));
 record("workflow runner hash twice",workflow.split(fingerprint(runner).sha256).length-1===2);
 record("workflow and template pin",template.approved_runner_sha256===fingerprint(runner).sha256&&template.approved_workflow_sha256===fingerprint(workflow).sha256);
 record("closed manifest template pin",eq(template.closed_manifest_pin,[fingerprint(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,fingerprint(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
 record("template strictly disabled",template.enabled===false&&template.status.startsWith("DISABLED_"));
 for(const key of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"])record("fresh template authority null "+key,template[key]===null);
 for(const key of ["prior_consumed_seconds","all_column50_seconds","all_column50_known_lower_bound_seconds"])record("operative ledger null "+key,template.prior_accounting[key]===null);
 record("dedup approval remains unset",Object.entries(template.deduplication).every(([k,v])=>k==="old70705_unknown_not_reinterpreted"?v===true:v===false));
 record("no actual activation or workflow ref action",!Object.keys(files).some(p=>p==="ACTIVATION.json"||p.startsWith(".github/workflows/")));
 for(const [key,val]of Object.entries(input.execution))record("current execution zero "+key,val===0);
 const history=json("PRESERVED_HISTORY.json"),oldHistory=json("reference/baseline221/PRESERVED_HISTORY.json");
 record("complete old event prefix unchanged",eq(history.events.slice(0,oldHistory.events.length),oldHistory.events));
 record("only actual222 actual221 and pending223 events appended",history.events.length===oldHistory.events.length+3);
 record("raw actual receipt exactly retained",fingerprint(files["reference/actual221/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="f321e34ce9cf780c6a5c98dbda49337034ae0798");
 record("actual221 complete admission bound",fingerprint(files["reference/actual221/ROOT_COMPONENT_ADMISSION.json"]).git_blob_sha1==="11ba739b66d273f31272d9dc966af0ba9bb15923");
 record("actual221 current genuine controls bound",fingerprint(files["reference/baseline221/INDEPENDENT_CURRENT_CONTROL_REVIEW.json"]).git_blob_sha1==="3f287c394744e02f12d6f763d6d2305e062e11df");
 const receipt=json("reference/actual221/LEAN_VERIFICATION.redacted.json");
 record("actual221 saved target admitted",eq(receipt.accepted_modules,["OneEightLow111FifteenSixReduction"])&&receipt.status==="PASS_FIFTEEN_SIX_REDUCTION_CORE");
 record("actual221 saved run and baseline",receipt.github.GITHUB_RUN_ID==="52504854872"&&receipt.github.GITHUB_SHA==="b4f5d9cdfd8e62e58f1efe6c6bd7b11694e0bf68");
 record("actual221 charge preserved",receipt.current_runner_charge_seconds==="285.339314226");
 record("opaque receipt not reserialized",history.raw_native_receipts_reserialized===false);
 const observation=json("CURRENT_ACCOUNTING_OBSERVATION.json");
 function units(s){const [a,b=""]=s.split(".");return BigInt(a)*10n**13n+BigInt(b.padEnd(13,"0"));}
 record("preparation ledger exact two already-counted sums",units("5133.1741063019926")+units("54.488722586")+units("285.339314226")===units(observation.known_lower_bound_seconds));
 record("known lower bound5473 exact string",input.accounting.latest_observed_known_lower_bound==="5473.0021431139926"&&observation.known_lower_bound_seconds==="5473.0021431139926");
 record("exact totalnull and old70705 unknown",input.accounting.exact_total===null&&observation.exact_total_seconds===null&&template.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&template.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
 record("pending223 cost not zeroed",observation.pending223.wrapper_cost_seconds===null&&observation.pending223.cost_already_added===false);
 record("author prefreeze metadata syntax error retained",json("AUTHOR_OBSERVATION_HISTORY.json")[0].kind==="prefreeze_DATA_recipe_syntax_failure");
 return {schema:"p196-six-eleven226-current-author-DATA-v1",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),executions:{native:0,controller:0,helper:0,provider:0,source_proof_suite:0,old_control_suite:0,probe:0,ref:0},qualification:"New bounded current control/data comparisons only. Existing source170/18, author197 and actual221 controls/proof stages were not rerun. This author result is not independent current-control approval."};
}