function reviewFull34ActualSourceIndependently(I,U){
const checks=[],need=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
const whole=(x,m)=>{need(x&&typeof x.body==="string",m+" complete body");U.assertIdentity(id(x.body),norm(x.record),m);checks.push(m+" whole identity");return x.body;};
const a=JSON.parse(whole(I.author_input,"author complete source input")),idx=JSON.parse(whole(I.author_index,"author index")),peer=JSON.parse(whole(I.component_peer,"independent component review"));
need(a.current_execution===null&&a.current_native_originals===null&&a.current_native_acceptance===null,"No current fixture in source input");
need(Object.values(a.actions).every(x=>x===0),"Author source-only actions");
const v=whole(a.candidate.verifier,"selected actual verifier"),t=JSON.parse(whole(a.candidate.template,"selected NULL template")),c=JSON.parse(whole(a.candidate.contract,"literal producer output contract"));
const scopeEntry=a.component.files["scope.json"],scope=JSON.parse(whole(scopeEntry,"frozen producer scope"));
U.parseLosslessJSON(scopeEntry.body);checks.push("Fixed scope is accepted by actual lossless parser without reserved tags");
need(Object.values(t.external_expected).every(x=>x===null)&&Object.keys(t.external_expected).length===21&&Object.keys(t.raw_files).length===0,"All21 future externals NULL, no raw fixtures");
need(t.fixed_scope.body===scopeEntry.body,"Template binds whole frozen scope");
need(norm(a.candidate.verifier.record).computed_git_blob===norm(idx.verifier).computed_git_blob,"Author sole index selects exact verifier");
need(peer.status==="PASS_FULL34_SOURCE_ONLY_CURRENT_EXECUTION_UNBOUND"&&peer.concrete_remaining_source_blockers.length===0,"Producer independent648 source clearance");
need(norm(peer.selected.controller).computed_git_blob==="ca84f90bdde5de381222acac8453315bcfb59194"&&norm(peer.selected.scope).computed_git_blob==="59c84b3332703973dd03c252a837763a04d724b5"&&norm(peer.selected.parent_helper).computed_git_blob==="23dae717b3a191fb3300581373dd86eb1bbe8087","Exact peer-reviewed producer and restoration helper");
const inv=JSON.parse(whole(a.complete_inverse,"complete construction inverse"));
need(inv.pairs.length===3&&inv.stage_count===24,"Complete three-pair24-stage derivation");
let stages=0;
for(const p of inv.pairs){
 let cur=whole(p.before,"inverse before "+p.name),saved=cur;
 for(const s of p.stages){U.assertIdentity(id(cur),norm(s.before_record),"inverse stage before");need(Number.isInteger(s.offset)&&s.offset>=0&&cur.slice(s.offset,s.offset+s.before.length)===s.before,"Exact forward position "+s.label);cur=cur.slice(0,s.offset)+s.after+cur.slice(s.offset+s.before.length);U.assertIdentity(id(cur),norm(s.after_record),"inverse stage after");checks.push("Complete forward identity "+s.label);stages++;}
 need(cur===whole(p.after,"inverse after "+p.name),"Exact final inverse body "+p.name);
 for(const s of p.stages.slice().reverse()){need(cur.slice(s.offset,s.offset+s.after.length)===s.after,"Exact reverse position "+s.label);cur=cur.slice(0,s.offset)+s.before+cur.slice(s.offset+s.after.length);}
 need(cur===saved,"Complete reverse derivation "+p.name);
}
need(stages===24,"Exactly24 explicit derivation stages");
need(inv.pairs[0].after.body===v&&inv.pairs[1].after.body===a.candidate.template.body&&inv.pairs[2].after.body===a.candidate.contract.body,"Inverse endpoints bind all three selected artifacts");
need(scope.targets.length===2&&scope.targets.every(r=>r.full_statements.length===1&&r.full_statements[0].explicit_arguments===17),"Literal two full17 statements");
need(JSON.stringify(scope.targets.map(r=>r.module))===JSON.stringify(["P196.Direct196Overflow.AZeroMinimumWidthResidue","P196.Direct196Overflow.AZeroMinimumWidthPalindromic"]),"Ordered exact two source consumers");
need(scope.targets[1].imports.includes(scope.targets[0].module),"Second consumer directly imports first consumer");
need(c.native_scope.modules===2&&c.native_scope.full_endpoints===2&&c.native_scope.explicit_arguments===34&&c.native_scope.native_stages===6,"Contract exact2/2/34/6");
need(c.native_scope.accepted_parent_objects===27&&c.native_scope.accepted_parent_context_files===66&&c.native_scope.initial_context_files===70&&c.native_scope.final_objects===29&&c.native_scope.final_context_files===72,"Exact parent/initial/final context sizes");
const names=["compiler-before-native","01-compile","02-replay","03-audit","04-compile","05-replay","06-audit","compiler-after-native"],members=["full34-parent27-validation.json"];
for(const n of names){for(const q of["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+n+"/"+q);if(n.startsWith("compiler-"))members.push(n+".json");else members.push("stage-inputs/"+n+".json","stage-results/"+n+".json");}
members.push("full34-acceptance.json","attempt-result.json");
need(members.length===49&&new Set(members).size===49&&JSON.stringify(members)===JSON.stringify(c.native_success_originals),"Independently constructed exact49 export set");
need(!members.some(x=>x.includes("component-binding")),"Two host bindings remain outside native49");
for(const [label,parts]of[
["Lossless raw bytes",["U.parseLosslessJSON","U.decodeCanonicalBase64","Original part offset/gap","exact original bytes","all_original_number_tokens"]],
["Strict process controls",['"-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"',"start.virtual_memory_bytes===8589934592","start.cpu_affinity.length===1","Exact process timeout min","raw_streams_complete===true","residual_group_after_leader_exit===false"]],
["Both actual bindings",["original Root component binding","Only actual materialization path substitution: "]],
["Original349 separate",["Accepted349 originals cannot be current full34 output","Original349 final66 epoch retained losslessly","Original346 final63 epoch remains separate","Exact31 historical native identity set"]],
["Current context joins",["Exact direct imports ","Actual same dependency object ","Exact sequential context before ","Compile preserves complete prior epoch ","Same complete object/context epoch through ","New compilation cannot overwrite an accepted object"]],
["Full typed audit and axiom checks",["Literal complete full17 type/call/argument order","Duplicate axiom endpoint","Disallowed axiom","Raw exact axiom observations ","Same source/full imported audit axiom map "]],
["Failure stays partial",['if(e.terminal_outcome==="FAILURE")',"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION","full_component_admission:false","no_missing_context_or_stream_reconstructed:true"]],
["Complete success only",["Incomplete successful two-module native scope","Both exact compiler observations","Exactly two new accepted consumers","Exact final29 objects/72 files","Final full34 native wall is below1200","full_host_or_archive_admission:false"]]
])for(const p of parts)need(v.includes(p),"Required current verification guard: "+label+" / "+p);
need(v.includes('same(budget,{wall_seconds:1200,cpu_seconds:1200}')&&v.includes("prior.wall_seconds===0&&prior.cpu_seconds===0"),"Exact zero-prior1200 group budget");
need(v.includes('final_cpu_measurement:null'),"Unavailable final CPU stays unknown");
need(v.includes('host_custody_or_archive_authenticated_by_this_verifier:false')&&v.includes('binary_payloads_acquired_or_authenticated_by_this_verifier:false'),"Native verifier does not overclaim archive or binary acquisition");
need(typeof Function(v+";return verifyA0Full34Actual;")()==="function","Current verifier syntax only; not invoked");
const authorResult=whole(I.author_result,"single focused361 reproduction"),expected=whole(I.author_expected_result,"saved source361 result");
need(authorResult===expected&&I.author_reproduction_invocations===1,"Only new361 reproduced exactly once");
return{schema:"p196-root179-full34-actual-verifier-independent-source-checks-v1",status:"PASS_SOURCE_ONLY_CURRENT_EXECUTION_UNBOUND",checks,check_count:checks.length,selected_verifier:norm(a.candidate.verifier.record),selected_template:norm(a.candidate.template.record),producer_peer:norm(I.component_peer.record),inverse_stages:stages,native_success_originals:49,separate_host_bindings:2,modules:2,endpoints:2,explicit_arguments:34,native_stages:6,external_NULL_count:21,focused361_reproductions:1,old099_actual_or_source_suite_reruns:0,current_actual_invocations:0,synthetic_current_fixtures:0,native_or_provider_actions:0};
}