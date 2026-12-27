function verifyRemainingThreeComponentSource(manifest,pool,U) {
  "use strict";
  const checks=[];
  function C(name,pass){if(!pass)throw Error(name);checks.push({name,pass:true});}
  const pin=r=>({bytes:r.bytes??r.size,sha256:r.sha256,git_blob:r.git_blob??r.computed_git_blob});
  const stable=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(stable):Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])]))):v;
  const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
  const identify=s=>pin(U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)));
  for(const [key,row] of Object.entries(pool)){
    const bytes=row.encoding==="base64"?U.decodeCanonicalBase64(row.body,U.LIMITS.logical_record_bytes):U.utf8Encode(row.body,U.LIMITS.logical_record_bytes);
    C("whole input body "+key,eq(pin(U.rawIdentity(bytes)),pin(row.record))&&row.record.git_blob===key);
  }
  const files=new Map(manifest.files.map(f=>[f.path,f]));
  C("106 complete selected runtime files",files.size===106&&manifest.files.length===106);
  const B=p=>pool[files.get(p).body_ref].body;
  for(const f of manifest.files){C("selected byte join "+f.path,pool[f.body_ref]&&eq(pin(pool[f.body_ref].record),pin(f.record)));C("safe path "+f.path,!f.path.startsWith("/")&&!f.path.includes("\\")&&!/[\u0000-\u001f]/.test(f.path)&&f.path.split("/").every(x=>x&&x!=="."&&x!==".."));}
  const inv=manifest.inverse;
  C("106 complete inverse pairs",inv.pairs.length===106);
  let copies=0,mutations=0;
  for(const pair of inv.pairs){
    C("inverse full bodies "+pair.path,!!pool[pair.before_ref]&&!!pool[pair.after_ref]&&files.get(pair.path)?.body_ref===pair.after_ref);
    const before=pool[pair.before_ref],after=pool[pair.after_ref];
    if(pair.operation==="literal_copy"){copies++;C("literal inverse "+pair.path,pair.before_ref===pair.after_ref&&before.body===after.body);}
    else {mutations++;C("whole inverse replacement "+pair.path,["whole_file_creation","whole_file_replacement"].includes(pair.operation)&&(pair.before_ref!==pair.after_ref||(pair.operation==="whole_file_creation"&&before.body===""&&after.body==="")));if(pair.operation==="whole_file_creation")C("empty creation origin "+pair.path,before.body==="");}
  }
  C("45 literal copies61 complete mutations",copies===45&&mutations===61&&eq(inv.summary,{pairs:106,literal_copies:45,whole_file_mutations:61}));
  const controller=B("original18_remaining3_after352.py"),scope=JSON.parse(B("scope.json")),binding=JSON.parse(B("inactive-binding.json")),helper=B("helpers/accepted352_prefix.py");
  const oldController=pool["e0e2726211c0956b150783fb0be7c4f4be921af5"].body,oldScope=JSON.parse(pool["0443ff1f0d43c83211cfbd82ba036d055be08e51"].body);
  C("selected controller pin",identify(controller).git_blob==="8a297eb8dfb2d31b494dde9c86924941198cf49c");
  C("selected scope pin",identify(B("scope.json")).git_blob==="4ef858ad7e38f75c9e71d2b817b686a5e106c863");
  C("selected helper pin",identify(helper).git_blob==="1c1171386699bb2f427e71365b547ccc6aebfc35");
  C("selected inactive pin",identify(B("inactive-binding.json")).git_blob==="c999adb185a0b2dfbd0ab5d0610c5328d62f3457");
  C("full3/5/60/9 types",scope.targets.length===3&&eq(scope.targets.map(r=>r.full_statements.map(s=>s.explicit_arguments)),[[0,6,18],[18],[18]])&&scope.counts.fresh_modules===3&&scope.counts.new_full_endpoints===5&&scope.counts.explicit_arguments===60&&scope.counts.native_stages===9);
  C("context31/80 initial31/86 final34/89",scope.counts.retained_parent_objects===31&&scope.counts.retained_parent_context_files===80&&scope.counts.initial_context_files===86&&scope.counts.final_context_objects===34&&scope.counts.final_context_files===89);
  for(const k of ["limits","exporter_limits","runtime","admitted_parent","parent_contract","parent_context","compact_producer","accepted340","accepted_suppliers_manifest","accepted_suppliers_helper","merged_parent_objects","merged_parent_context"])C("unchanged authority/engine dependency "+k,eq(scope[k],oldScope[k]));
  C("all five inherited helper pins literal",eq(scope.helpers.slice(0,5),oldScope.helpers));
  for(const h of scope.helpers)C("helper body "+h.path,eq(identify(B(h.path)),pin(h.record)));
  C("new targets exclude the two admitted modules",eq(scope.accepted352.retained_targets,oldScope.targets.slice(0,2))&&scope.targets.every(r=>!scope.accepted352.objects[r.module]));
  C("oldest/unguarded rows literal",eq(scope.targets.slice(1),oldScope.targets.slice(3)));
  const selected=scope.targets[0],old=oldScope.targets[2],src=B(selected.source.path),prior=pool[old.source.git_blob].body;
  C("PrefixAge exact single unfold",src===prior.replace("    EarlyHeadFourWordCertificate earlyDigits := by\n  decide","    EarlyHeadFourWordCertificate earlyDigits := by\n  unfold EarlyHeadFourWordCertificate\n  decide")&&prior.split("    EarlyHeadFourWordCertificate earlyDigits := by\n  decide").length===2);
  C("all PrefixAge public types/audits/options unchanged",eq(selected.full_statements,old.full_statements)&&eq(selected.audit,old.audit)&&eq(selected.source_options,old.source_options));
  for(const row of scope.targets){
    C("exact source bytes "+row.module,eq(identify(B(row.source.path)),pin(row.source)));
    C("exact full audit bytes "+row.module,eq(identify(B(row.audit.path)),pin(row.audit)));
    for(const st of row.full_statements){C("complete public header "+st.endpoint,B(row.source.path).split(st.public_header+" := by").length===2);C("literal full imported example "+st.endpoint,B(row.audit.path).split(st.full_header+st.header_delimiter).length===2&&B(row.audit.path).split(st.full_call).length===2);}
  }
  const slice=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b,s.indexOf(a)));
  C("compact loader unchanged",slice(controller,"class CompactInput:","class OriginalRemainingThree")===slice(oldController,"class CompactInput:","class OriginalRemainingFive"));
  C("accepted317 validator unchanged",slice(controller,"    def validate_parent_receipt(","    def prepare(")===slice(oldController,"    def validate_parent_receipt(","    def prepare("));
  C("original stage engine inherited",!controller.includes("    def stage(")&&controller.includes('self.stage(number, kind, row, "NEW_SOURCE")'));
  C("Fifteen fresh duplicate override removed",!controller.includes("g.observed_axioms =")&&helper.includes("if number == 6:")&&helper.includes("lists[0] == lists[1]"));
  C("same original340 historical budget view",eq(scope.original340_budget,oldScope.retry_budget)&&eq(scope.original340_history,oldScope.retry_history)&&helper.includes('view.scope["retry_budget"] = gate.scope["original340_budget"]')&&!helper.includes('gate.scope["retry_budget"] =')&&controller.includes('prefix340.validate(g, view, HERE, self.scope["accepted340"])'));
  C("662/605 prior debit",eq(scope.retry_budget.aggregate_debit,{wall_seconds:662,cpu_seconds:605}));
  C("same1200 group and1800 nominal caps",eq(scope.retry_budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(scope.retry_budget.original_aggregate_caps,{wall_seconds:1800,cpu_seconds:1800})&&eq(scope.retry_budget.available_before_current_costs,{wall_seconds:538,cpu_seconds:595}));
  C("measured current352 versus conservative older CPU",scope.retry_history.current352_cpu_is_measured===true&&scope.retry_history.older329_cpu_exact===null&&scope.retry_budget.prior_cumulative_debit_is_measurement===false);
  C("no cost reset/refund/doublecount",scope.retry_budget.no_reset_between_stages===true&&scope.retry_budget.accepted_prefix_cost_refunded===false&&scope.retry_budget.prior329_or340_doublecounted===false);
  C("remaining subtracts full prior charge",controller.includes('wall = min(wall, group["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))')&&controller.includes('cpu = min(cpu, group["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))')&&controller.includes('wall -= debit["wall_seconds"]')&&controller.includes('cpu -= debit["cpu_seconds"]'));
  const originals=scope.accepted352.originals;
  C("all52 native and two binding originals",Object.keys(originals).length===54&&Object.keys(originals).filter(k=>k.startsWith("host-bindings/")).length===2);
  const raw=n=>B(originals[n].path),data=n=>U.parseLosslessJSON(raw(n)).value;
  for(const [n,row] of Object.entries(originals))C("historical original byte join "+n,eq(identify(raw(n)),pin(row)));
  const six=data("stage-results/06-audit.json"),seven=data("stage-results/07-compile.json"),attempt=data("attempt-result.json"),full=six.context_after;
  C("genuine full31/86",Object.keys(full).length===86&&Object.keys(full).filter(p=>p.endsWith(".olean")).length===31);
  const omit=scope.accepted352.excluded_uncompiled_source_audit_paths;
  C("only six pending texts omitted",eq(omit,oldScope.targets.slice(2).flatMap(r=>[r.context_source,r.context_audit])));
  const retained=Object.fromEntries(Object.entries(full).filter(([p])=>!omit.includes(p)).map(([p,v])=>[p,pin(v)]));
  C("exact31/80 byte projection",Object.keys(retained).length===80&&eq(retained,scope.accepted352.restored_context));
  const objs=Object.fromEntries(Object.entries(retained).filter(([p])=>p.endsWith(".olean")).map(([p,v])=>[p.slice(0,-6).replaceAll("/","."),v]));
  C("exact31 object identities",Object.keys(objs).length===31&&eq(objs,scope.accepted352.restored_objects));
  C("failed07 exact boundary",seven.status==="FAILED"&&seven.context_after===null&&seven.process===null&&seven.observed_axioms===null&&eq(seven.context_before,full)&&raw("stages/07-compile/stdout.bin").includes("sorryAx"));
  C("whole failed only two accepted",attempt.status==="FAILED_NO_FULL_FIVE_MODULE_ACCEPTANCE"&&attempt.last_started_stage==="07-compile"&&Object.keys(attempt.accepted_fresh_modules).length===2&&!objs[scope.accepted352.failed_module]);
  for(const [k,v]of Object.entries(scope.retry_history.exact_observed_decimal_literals))C("observed decimal preserved "+k,attempt.retry_cumulative_costs[k].source===v);
  C("no invented after-native compiler",!originals["compiler-after-native.json"]&&scope.accepted352.after_native_compiler_observation===null);
  for(const name of ["root","peer"]){const row=scope.accepted352.authority[name],report=JSON.parse(B(row.path));C("pinned authored "+name+" bytes",eq(identify(B(row.path)),pin(row)));for(const test of row.checks){let v=report;for(const k of test.path)v=v[k];C("authored "+name+" field "+test.path.join("."),eq(v,test.equals));}}
  C("schema correction exact nested record field",scope.accepted352.authority.root.checks.some(c=>eq(c.path,["independent_review","computed_git_blob"])&&c.equals==="cf1f10cdf346d8023c40f0c378651d79e0b5fc55"));
  C("new objects never synthesized as body",Object.values(scope.accepted352.objects).every(r=>!pool[r.git_blob]));
  C("all binary paths authenticated before install",helper.includes("g.read_pinned(root, relative, contract")&&helper.includes('set(location["relative_paths"]) == set(contract["objects"])')&&helper.includes("not gate.context.is_relative_to(root)"));
  C("accepted restoration has no native subprocess",!helper.includes("subprocess")&&!helper.includes("Popen")&&!helper.includes("os.system")&&helper.includes('"accepted_prefix_compiles": 0')&&helper.includes('"accepted_prefix_replays": 0')&&helper.includes('"accepted_prefix_audits": 0'));
  C("full epoch and old35 custody preserved",helper.includes('"original_full86_preserved_as_raw": True')&&helper.includes('"historical_epoch_relabelled": False')&&helper.includes("all(current[p] == rec for p, rec in old.items())"));
  C("both new compiler observations",controller.includes('self.observed_compiler("before-native")')&&controller.includes('self.observed_compiler("after-native")'));
  C("inactive externals null",["source_commit","base_commit","run_id","job_id","attempt","root_input_review"].every(k=>binding[k]===null)&&binding.compact_parent.artifact_id===null&&binding.accepted352_objects.root_directory===null&&Object.values(binding.accepted352_objects.relative_paths).every(v=>v===null));
  C("exact selected pins propagated",eq(binding.scope_record,identify(B("scope.json")))&&eq(binding.controller_record,identify(controller))&&controller.includes("SPEC = "+JSON.stringify(identify(B("scope.json"))))&&controller.includes("PREFIX352_HELPER = "+JSON.stringify(identify(helper))));
  const members=[];for(const phase of ["before-native","after-native"]){for(const p of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/compiler-"+phase+"/"+p);members.push("compiler-"+phase+".json");}
  for(let n=1;n<=9;n++){const stage=String(n).padStart(2,"0")+"-"+["compile","replay","audit"][(n-1)%3];for(const p of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+stage+"/"+p);members.push("stage-inputs/"+stage+".json","stage-results/"+stage+".json");}
  members.push("compact25-validation.json","accepted28-validation.json","accepted29-prefix340-validation.json","accepted31-prefix352-validation.json","original18-remaining3-acceptance.json","attempt-result.json");
  C("success output70 only current records",members.length===70&&new Set(members).size===70);
  return {schema:"p196-original18-remaining3-source-checks-v2",status:"PASS_SOURCE_ONLY",checks,check_count:checks.length,selected:manifest.selected,scope:scope.counts,inverse:inv.summary,prospective_native_success_members:members,prospective_native_success_count:70,separate_host_binding_originals:2,resource_debit:scope.retry_budget.aggregate_debit,group_caps:scope.retry_budget.cumulative_native_group_caps,completed_parent_recompile_replay_audit:0,failed07_admitted:false,new_current_fixture_or_native_executed:false,provider_original_requests:0,ref_mutations:0,reset_recovery_qualification:manifest.reset_qualification};
}
