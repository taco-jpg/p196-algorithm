
function reviewNative21Observer(load,H){
 const checks=[],findings=[],ck=(name,v)=>{checks.push({name,pass:!!v});if(!v)findings.push({check:name});},eq=(n,a,b)=>ck(n,H.equal(a,b));
 const A=load("native21_observer_api"),P=load("native21_observer_plan"),M=load("native21_manifest"),S=load("native21_observer_schema");
 for(const [key,artifact]of[["native21_observer_inverse","source"],["native21_observer_plan_inverse","plan"],["native21_observer_schema_inverse","schema"]]){
  const inv=load(key);eq(artifact+" inherited identity",inv.before,A.inherited[artifact]);eq(artifact+" complete old bytes",H.textPin(inv.before_utf8),inv.before);eq(artifact+" complete new bytes",H.textPin(inv.after_utf8),A.subject[artifact]);eq(artifact+" exact current identity",inv.after,A.subject[artifact]);
  let f=inv.before_utf8;for(const [i,e]of inv.ordered_edits.entries()){ck(artifact+" forward region"+i,f.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before);f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}eq(artifact+" complete forward",f,inv.after_utf8);
  let b=inv.after_utf8;for(const [i,e]of [...inv.ordered_edits].reverse().entries()){ck(artifact+" inverse region"+i,b.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after);b=b.slice(0,e.at_utf16)+e.before+b.slice(e.at_utf16+e.after.length);}eq(artifact+" complete inverse",b,inv.before_utf8);
 }
 const prior=JSON.parse(load("native21_observer_plan_inverse").before_utf8),pin=load("native21_observer_plan_pin"),raw=load("native21_observer_source_raw");
 eq("eleven identity and plan regions",load("native21_observer_inverse").ordered_edits.length,11);
 ck("exact immutable plan constant",raw.includes("const EXPECTED_PLAN="+JSON.stringify(pin)+";"));
 eq("literal source/type target descriptors",P.targets,M.build_order);eq("exact counts",P.counts,M.counts);eq("baseline",P.baseline,M.baseline);
 eq("flat original activation",P.original_activation,load("finite196_native21_activation"));
 eq("control peer",P.frozen.control_peer,load("finite196_native21_peer_pin"));eq("release",P.frozen.release,load("finite196_native21_release_pin"));
 eq("activation pin",P.frozen.activation,load("finite196_native21_activation_pin"));
 for(const k of["controller","manifest","workflow"])eq("frozen "+k,P.frozen[k],load("native21_"+k+"_pin"));
 eq("exact expected original",{id:P.expected_run.id,job_id:P.expected_run.job_id,head:P.expected_run.head,stage:P.expected_run.stage,attempt:P.expected_run.attempt,run_number:P.expected_run.run_number},{id:53194254423,job_id:164726450131,head:"2fde3980317d01934fd35259492d77127cd87a34",stage:"f773d151d1600c04a0cd13334c9c0b47167dc54e",attempt:1,run_number:1});
 eq("first155 restore rows literal",P.expected_restore.providers.slice(0,155),prior.expected_restore.providers);
 eq("restore authority remains complete baseline",P.expected_restore.authority,P.baseline);
 const providers=load("actual156_providers").providers;
 for(const [i,r]of P.expected_restore.providers.entries()){const p=providers[i];eq("restore source"+i,r.source,p.source);eq("restore object"+i,r.object,p.object);eq("restore imports"+i,r.imports,p.imports);eq("restore module"+i,r.module,p.module);for(const [k,v]of Object.entries(r.qualification))eq("restore scope"+i+" "+k,v,p[k]);ck("no provider/type invocation"+i,r.provider_compiler_invocations===0&&r.prior_type_reexecutions===0);}
 ck("restore complete counts",P.expected_restore.providers.length===156&&P.expected_restore.provider_count===156&&P.expected_restore.object_bytes===82999824);
 for(const k of["expected_runtime","allowed_axioms","limits","historical_native11_pre_entry","held_base_safety_actual_authority","original_hash_utf8_helpers","official_sdk_modules"])eq("retained observer contract "+k,P[k],prior[k]);
 eq("current exclusion count",P.excluded_source_count,1071);eq("no unbound fields",P.unbound_fields,[]);
 eq("input verified baseline",P.expected_inputs_verified.baseline,M.baseline);eq("input verified counts",P.expected_inputs_verified.counts,M.counts);eq("input verified manifest",P.expected_inputs_verified.manifest,load("native21_manifest_pin"));
 for(const k of["source","plan"])eq("schema exact "+k,S[k],A.subject[k]);
 ck("pure callback observer",!/\btools\s*\.|\bfetch\s*\(|\bexec_command\b|\bwrite_stdin\b/.test(raw));
 ck("syntax-only entry present",typeof new Function(raw+";return observeFinite196Native21;")()==="function");
 return{schema:"P196_NATIVE21_ROOT_OBSERVER_STATIC_CHECKS_V1",comparisons:checks.length,checks,findings};
}
function reviewNative21ObserverFull(load,H){
 const r=reviewNative21Observer(load,H),ck=(name,pass)=>r.checks.push({name:"ROOT "+name,pass:!!pass}),eq=H.equal,I=load("native21_observer_inverse"),A=load("native21_observer_api"),P=load("native21_observer_plan");
 ck("whole previous observer is adopted Native20",I.before_utf8===load("native20_observer_source_raw")&&eq(I.before,load("native20_observer_source_pin")));
 ck("only exact identity or plan substitutions",I.ordered_edits.every(e=>[["NATIVE20","NATIVE21"],["Native20","Native21"],["native20","native21"]].some(([a,b])=>e.before===a&&e.after===b)||(e.before==="const EXPECTED_PLAN="+JSON.stringify(load("native20_observer_plan_pin"))+";"&&e.after==="const EXPECTED_PLAN="+JSON.stringify(load("native21_observer_plan_pin"))+";")));
 ck("complete current source exact",I.after_utf8===load("native21_observer_source_raw"));
 ck("no widened public source scope",P.targets.length===5&&P.counts.public_types===11&&P.counts.ordered_audits===11);
 ck("current actual authority retains native20 one complete observer",A.inherited.native20_observer_invocations===1&&A.inherited.native20_complete_results===1);
 ck("earlier native16 two calls one complete preserved separately",A.inherited.native16_observer_invocations===2&&A.inherited.native16_complete_results===1&&eq(A.inherited.native16_host_error,load("native17_adopter_prior_observer_error_history_pin")));
 ck("actual parent distinct from staging checkpoint",P.expected_run.stage===load("finite196_native21_activation").stage_commit&&A.publication.checkpoint===load("cp708_publish_result").commit&&eq(A.publication.stage_readback,load("cp708_stage_verification_pin")));
 ck("read only callback no tools",!/tools\s*\.|fetch\s*\(/.test(load("native21_observer_source_raw")));
 r.comparisons=r.checks.length;r.findings=r.checks.filter(x=>!x.pass);return r;
}