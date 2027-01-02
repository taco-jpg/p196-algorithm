
function reviewNative16Observer(load,H){
 const checks=[],findings=[],ck=(name,v)=>{checks.push({name,pass:!!v});if(!v)findings.push({check:name});},eq=(n,a,b)=>ck(n,H.equal(a,b));
 const A=load("native16_observer_api"),P=load("native16_observer_plan"),M=load("native16_manifest"),S=load("native16_observer_schema");
 for(const [key,artifact]of[["native16_observer_inverse","source"],["native16_observer_plan_inverse","plan"],["native16_observer_schema_inverse","schema"]]){
  const inv=load(key);eq(artifact+" inherited identity",inv.before,A.inherited[artifact]);eq(artifact+" complete old bytes",H.textPin(inv.before_utf8),inv.before);eq(artifact+" complete new bytes",H.textPin(inv.after_utf8),A.subject[artifact]);eq(artifact+" exact current identity",inv.after,A.subject[artifact]);
  let f=inv.before_utf8;for(const [i,e]of inv.ordered_edits.entries()){ck(artifact+" forward region"+i,f.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq(artifact+" complete forward",f,inv.after_utf8);
  let b=inv.after_utf8;for(const [i,e]of [...inv.ordered_edits].reverse().entries()){ck(artifact+" inverse region"+i,b.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after);b=b.slice(0,e.at_utf16)+e.before+b.slice(e.at_utf16+e.after.length);}eq(artifact+" complete inverse",b,inv.before_utf8);
 }
 const prior=JSON.parse(load("native16_observer_plan_inverse").before_utf8),pin=load("native16_observer_plan_pin"),raw=load("native16_observer_source_raw");
 eq("eleven identity and plan regions",load("native16_observer_inverse").ordered_edits.length,11);
 ck("exact immutable plan constant",raw.includes("const EXPECTED_PLAN="+JSON.stringify(pin)+";"));
 eq("literal source/type target descriptors",P.targets,M.build_order);eq("exact counts",P.counts,M.counts);eq("baseline",P.baseline,M.baseline);
 eq("flat original activation",P.original_activation,load("finite196_native16_activation"));
 eq("control peer",P.frozen.control_peer,load("finite196_native16_peer_pin"));eq("release",P.frozen.release,load("finite196_native16_release_pin"));
 eq("activation pin",P.frozen.activation,load("finite196_native16_activation_pin"));
 for(const k of["controller","manifest","workflow"])eq("frozen "+k,P.frozen[k],load("native16_"+k+"_pin"));
 eq("exact expected original",{id:P.expected_run.id,job_id:P.expected_run.job_id,head:P.expected_run.head,stage:P.expected_run.stage,attempt:P.expected_run.attempt,run_number:P.expected_run.run_number},{id:53174599317,job_id:164664205805,head:"a0206958627d6083089e67c73998956d04429edc",stage:"0600cda9f4a3166055aa26592815d72be7e9262e",attempt:1,run_number:1});
 eq("first138 restore rows literal",P.expected_restore.providers.slice(0,138),prior.expected_restore.providers);
 eq("restore authority remains complete baseline",P.expected_restore.authority,P.baseline);
 const providers=load("actual140_providers").providers;
 for(const [i,r]of P.expected_restore.providers.entries()){const p=providers[i];eq("restore source"+i,r.source,p.source);eq("restore object"+i,r.object,p.object);eq("restore imports"+i,r.imports,p.imports);eq("restore module"+i,r.module,p.module);for(const [k,v]of Object.entries(r.qualification))eq("restore scope"+i+" "+k,v,p[k]);ck("no provider/type invocation"+i,r.provider_compiler_invocations===0&&r.prior_type_reexecutions===0);}
 ck("restore complete counts",P.expected_restore.providers.length===140&&P.expected_restore.provider_count===140&&P.expected_restore.object_bytes===77433688);
 for(const k of["expected_runtime","allowed_axioms","limits","historical_native11_pre_entry","held_base_safety_actual_authority","original_hash_utf8_helpers","official_sdk_modules"])eq("retained observer contract "+k,P[k],prior[k]);
 eq("current exclusion count",P.excluded_source_count,1048);eq("no unbound fields",P.unbound_fields,[]);
 eq("input verified baseline",P.expected_inputs_verified.baseline,M.baseline);eq("input verified counts",P.expected_inputs_verified.counts,M.counts);eq("input verified manifest",P.expected_inputs_verified.manifest,load("native16_manifest_pin"));
 for(const k of["source","plan"])eq("schema exact "+k,S[k],A.subject[k]);
 ck("pure callback observer",!/\btools\s*\.|\bfetch\s*\(|\bexec_command\b|\bwrite_stdin\b/.test(raw));
 ck("syntax-only entry present",typeof new Function(raw+";return observeFinite196Native16;")()==="function");
 return{schema:"P196_NATIVE16_ROOT_OBSERVER_STATIC_CHECKS_V1",comparisons:checks.length,checks,findings};
}