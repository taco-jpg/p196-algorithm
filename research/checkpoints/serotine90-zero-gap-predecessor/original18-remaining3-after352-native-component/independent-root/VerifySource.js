function independentlyReviewRemainingThreeSource(manifest,pool,U,authorResult){
 "use strict";
 const checks=[];const C=(name,pass)=>{if(!pass)throw Error(name);checks.push({name,pass:true});};
 const stable=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const norm=r=>({bytes:r.bytes??r.size,sha256:r.sha256,git_blob:r.git_blob??r.computed_git_blob});
 const identify=s=>norm(U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)));
 const files=new Map(manifest.files.map(x=>[x.path,x]));
 const body=p=>pool[files.get(p).body_ref].body;
 const s=JSON.parse(body("scope.json")),c=body("original18_remaining3_after352.py"),h=body("helpers/accepted352_prefix.py"),b=JSON.parse(body("inactive-binding.json"));
 const old=JSON.parse(pool["0443ff1f0d43c83211cfbd82ba036d055be08e51"].body);
 C("complete reusable input manifest",manifest.schema==="p196-original18-remaining3-complete-source-input-manifest-v2"&&manifest.parts.length===10&&manifest.files.length===106&&files.size===106&&Object.keys(pool).length===106);
 C("author745 is exact source evidence",authorResult.status==="PASS_SOURCE_ONLY"&&authorResult.check_count===745&&authorResult.checks.length===745&&authorResult.checks.every(x=>x.pass===true));
 const selected={"original18_remaining3_after352.py":"8a297eb8dfb2d31b494dde9c86924941198cf49c","scope.json":"4ef858ad7e38f75c9e71d2b817b686a5e106c863","helpers/accepted352_prefix.py":"1c1171386699bb2f427e71365b547ccc6aebfc35","inactive-binding.json":"c999adb185a0b2dfbd0ab5d0610c5328d62f3457"};
 for(const[p,sha]of Object.entries(selected))C("selected whole bytes "+p,identify(body(p)).git_blob===sha&&files.get(p).body_ref===sha);
 C("complete inverse covers exactly selected paths",manifest.inverse.pairs.length===106&&eq(manifest.inverse.pairs.map(x=>x.path).sort(),[...files.keys()].sort()));
 C("inverse complete before and after references",manifest.inverse.pairs.every(x=>pool[x.before_ref]&&pool[x.after_ref]&&files.get(x.path).body_ref===x.after_ref));
 C("inverse distinguishes absent empty creations",manifest.inverse.pairs.filter(x=>x.before_ref===x.after_ref&&x.operation!=="literal_copy").every(x=>x.operation==="whole_file_creation"&&pool[x.after_ref].body===""));
 C("three-module serial order",eq(s.targets.map(x=>x.module.split(".").at(-1)),["ZeroGapOriginal88PrefixAgeCertificate","ZeroGapOriginal88UnguardedReturn","ZeroGapOriginal88OldestIncomingProfile"]));
 const available=new Set(Object.keys(s.accepted352.restored_objects));
 for(const row of s.targets){
  C("imports already available "+row.module,row.imports.every(x=>available.has(x)));
  C("target fresh "+row.module,!available.has(row.module));available.add(row.module);
  const src=body(row.source.path),audit=body(row.audit.path);
  C("target source identity "+row.module,eq(identify(src),norm(row.source)));
  C("target audit identity "+row.module,eq(identify(audit),norm(row.audit)));
  C("no unverified Lean proof constructs "+row.module,!/\b(?:sorry|admit|native_decide)\b/.test(src)&&!/^\s*(?:axiom|unsafe\s+def|opaque)\s/m.test(src));
  C("literal direct imports "+row.module,eq([...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),row.imports));
  for(const st of row.full_statements){
   C("complete public type "+st.endpoint,src.split(st.public_header+" := by").length===2);
   C("complete external audit type and application "+st.endpoint,audit.split(st.full_header+st.header_delimiter).length===2&&audit.split(st.full_call).length===2);
  }
 }
 C("all five full interfaces",eq(s.targets.map(x=>x.full_statements.map(y=>y.explicit_arguments)),[[0,6,18],[18],[18]])&&available.size===34);
 C("only certificate source changes among pending mathematical sources",eq(s.targets.slice(1),old.targets.slice(3))&&eq(s.targets[0].full_statements,old.targets[2].full_statements)&&eq(s.targets[0].audit,old.targets[2].audit)&&eq(s.targets[0].source_options,old.targets[2].source_options));
 const before=pool[old.targets[2].source.git_blob].body,after=body(s.targets[0].source.path),needle="    EarlyHeadFourWordCertificate earlyDigits := by\n  decide";
 C("single ordinary unfold repairs definition visibility",before.split(needle).length===2&&after===before.replace(needle,"    EarlyHeadFourWordCertificate earlyDigits := by\n  unfold EarlyHeadFourWordCertificate\n  decide")&&identify(after).bytes-identify(before).bytes===38);
 C("ordinary axiom allowlist retained",eq(s.allowed_axioms,["Classical.choice","Quot.sound","propext"])&&eq(s.allowed_axioms,old.allowed_axioms));
 C("native engine and exporter literal dependencies",eq(s.helpers.slice(0,5),old.helpers)&&eq(s.limits,old.limits)&&eq(s.runtime,old.runtime)&&eq(s.exporter_limits,old.exporter_limits));
 C("bounded memory one CPU",s.limits.virtual_memory_bytes===8589934592&&s.limits.one_cpu===true&&s.limits.threads===1);
 C("future external execution and carrier unbound",manifest.future_current_execution===null&&manifest.future_current_carrier===null&&s.future_current_execution===null&&s.accepted352.current_carrier===null&&["source_commit","base_commit","run_id","job_id","attempt","root_input_review"].every(k=>b[k]===null));
 const originals=s.accepted352.originals;
 const data=n=>U.parseLosslessJSON(body(originals[n].path)).value;
 const stage6=data("stage-results/06-audit.json"),stage7=data("stage-results/07-compile.json"),attempt=data("attempt-result.json");
 const whole=stage6.context_after,omit=s.accepted352.excluded_uncompiled_source_audit_paths;
 C("all genuine parent originals retained",Object.keys(originals).length===54&&Object.keys(originals).filter(x=>x.startsWith("host-bindings/")).length===2&&Object.keys(whole).length===86);
 C("pending sources only omitted from accepted projection",eq(omit,old.targets.slice(2).flatMap(x=>[x.context_source,x.context_audit]))&&omit.length===6&&omit.every(x=>!x.endsWith(".olean")));
 const projection=Object.fromEntries(Object.entries(whole).filter(([p])=>!omit.includes(p)).map(([p,r])=>[p,norm(r)]));
 C("complete accepted31/80 projection",Object.keys(projection).length===80&&Object.keys(projection).filter(x=>x.endsWith(".olean")).length===31&&eq(projection,s.accepted352.restored_context));
 C("failed stage supplies no after epoch or object",stage7.context_after===null&&stage7.process===null&&stage7.observed_axioms===null&&eq(stage7.context_before,whole)&&!s.accepted352.restored_objects[stage7.module]&&attempt.status==="FAILED_NO_FULL_FIVE_MODULE_ACCEPTANCE");
 C("absent compiler observation not reconstructed",!originals["compiler-after-native.json"]&&s.accepted352.after_native_compiler_observation===null);
 const rawCosts=attempt.retry_cumulative_costs;
 const ceilDecimal=x=>{if(!/^[0-9]+(?:\.[0-9]+)?$/.test(x))throw Error("nondecimal prior cost");const[a,f=""]=x.split(".");return Number(BigInt(a)+(/[1-9]/.test(f)?1n:0n));};
 C("genuine cumulative decimal literals preserved",rawCosts.cumulative_charged_wall_seconds.source==="661.508569941"&&rawCosts.cumulative_charged_cpu_seconds.source==="604.387132"&&rawCosts.current_measured_child_cpu_seconds.source==="402.38713199999995");
 C("conservative exact upward budget charge",s.retry_budget.aggregate_debit.wall_seconds===ceilDecimal(rawCosts.cumulative_charged_wall_seconds.source)&&s.retry_budget.aggregate_debit.cpu_seconds===ceilDecimal(rawCosts.cumulative_charged_cpu_seconds.source));
 C("same1200 resource group and remaining allowance",eq(s.retry_budget.cumulative_native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(s.retry_budget.available_before_current_costs,{wall_seconds:538,cpu_seconds:595})&&s.retry_budget.accepted_prefix_cost_refunded===false&&s.retry_budget.no_reset_between_stages===true&&s.retry_budget.prior329_or340_doublecounted===false);
 C("remaining budget clamps current costs then prior",c.includes('wall = min(wall, group["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))')&&c.includes('cpu = min(cpu, group["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))')&&c.includes('wall -= debit["wall_seconds"]')&&c.includes('cpu -= debit["cpu_seconds"]'));
 C("historical340 view isolated",h.includes('view.scope = dict(gate.scope)')&&h.includes('view.scope["retry_budget"] = gate.scope["original340_budget"]')&&!h.includes('gate.scope["retry_budget"] ='));
 C("both current accepted objects require real carrier bytes",Object.keys(s.accepted352.objects).length===2&&Object.values(s.accepted352.objects).every(x=>!pool[x.git_blob])&&h.includes('object_raw = g.read_pinned(root, relative, contract["objects"][module]')&&h.includes('set(location["relative_paths"]) == set(contract["objects"])'));
 C("restoration cannot replace existing contexts",h.includes('require(path not in gate.context_snapshot()')&&h.includes('all(current[p] == rec for p, rec in old.items())')&&h.includes('all(gate.objects[m] == rec for m, rec in old_objects.items())'));
 C("accepted dependency helper has no native execution",!/\b(?:subprocess|Popen)\b|os\.system/.test(h)&&h.includes('"accepted_prefix_compiles": 0')&&h.includes('"accepted_prefix_replays": 0')&&h.includes('"accepted_prefix_audits": 0'));
 C("fresh engine is inherited without a stage override",!/^    def stage\(/m.test(c)&&!c.includes("g.observed_axioms =")&&c.includes('for row in self.scope["targets"]:')&&c.includes('for kind in ("compile", "replay", "audit"):')&&c.includes('observations[kind] = self.stage(number, kind, row, "NEW_SOURCE")'));
 C("native source and full audit must agree",c.includes('require(observations["compile"] == observations["audit"]')&&c.includes('all(r["status"] == "PASS" for r in self.stage_records)'));
 C("final exact34/89 and nine stages",c.includes('len(self.accepted) == 3 and len(self.objects) == 34 and len(final) == 89')&&c.includes('len(self.stage_records) == 9')&&c.includes('all(final[p] == old for p, old in self.parent_snapshot.items())'));
 C("complete before and after compiler observations required",c.includes('self.observed_compiler("before-native")')&&c.includes('self.observed_compiler("after-native")'));
 C("complete evidence export required",c.includes('not self.export_errors and not self.raw_exporter.missing_members')&&c.includes('self.export("required", "original18-remaining3-acceptance.json")'));
 C("failed attempts keep presence separate from acceptance",c.includes('"partial_object_presence_is_not_acceptance": True')&&c.includes('"FAILED_NO_FULL_THREE_MODULE_ACCEPTANCE"'));
 return {schema:"p196-root179-remaining3-independent-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_NATIVE_ACCEPTANCE",check_count:checks.length,checks,selected,scope:{modules:3,endpoints:5,arguments:60,stages:9,initial_objects:31,initial_files:86,final_objects:34,final_files:89},prior_debit:{wall:662,cpu:605},remaining_budget:{wall:538,cpu:595},author_checks_reused:745,accepted_proof_runs:0,current_native_runs:0,original_requests:0};
}
