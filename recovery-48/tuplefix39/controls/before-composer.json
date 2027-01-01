return function(H,oldPlanRaw,oldConfigRaw,S){
"use strict";
function need(v,m){if(!v)throw Error(m);}
const copy=x=>JSON.parse(JSON.stringify(x)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=p=>p&&Object.keys(p).sort().join(",")==="bytes,git_blob,sha256"&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{40}$/.test(p.git_blob)&&/^[0-9a-f]{64}$/.test(p.sha256);
const samePin=(a,b)=>pin(a)&&pin(b)&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const oldP=JSON.parse(oldPlanRaw),oldC=JSON.parse(oldConfigRaw),P=copy(oldP),C=copy(oldC);
need(P.schema==="p196.public-manifest-binding-cli.v1.plan"&&C.schema==="p196.public.repository-maintenance.v1.config","SCHEMAS");
need(P.remote_writes===false&&P.native_commands===false&&P.private_controllers===false&&C.remote_writes===false&&C.mode==="final-maintenance","PUBLIC_SCOPE");
need(eq(P.target,C.target),"PRIOR_TARGET");
need(S.target&&Object.keys(S.target).sort().join(",")==="commit,tree"&&/^[0-9a-f]{40}$/.test(S.target.commit)&&/^[0-9a-f]{40}$/.test(S.target.tree),"TARGET");
need(pin(S.physical_adoption)&&Number.isSafeInteger(S.target_files)&&S.target_files>0&&S.target_files<=120000,"ACTUAL_TARGET");
need(Number.isSafeInteger(S.case_count)&&S.case_count>=100&&S.case_count<=160,"FINITE_CASE_COUNT");
need(Array.isArray(S.new_extensions)&&S.new_extensions.length>0,"EXTENSIONS");
let cursor=oldP.target.commit,cursorTree=oldP.target.tree;const additions=[];
for(const e of S.new_extensions){
 need(typeof e.body==="string"&&samePin(H.pin(e.body),e.identity),"EXTENSION_WHOLE");
 need(typeof e.file==="string"&&/^extensions\/[a-z0-9-]+\.json$/.test(e.file)&&!P.extensions.some(x=>x.file===e.file)&&!additions.some(x=>x.file===e.file),"NEW_EXTENSION_PATH");
 const v=JSON.parse(e.body);
 need(v.schema==="p196.public-manifest-binding-cli.v1.extension"&&v.selection_status==="ROOT_SELECTED_PUBLIC_PHYSICAL_TRANSITION"&&v.source.commit===cursor&&v.source.tree===cursorTree&&Array.isArray(v.operations)&&v.operations.length>0,"TYPED_CHAIN");
 need(/^[0-9a-f]{40}$/.test(v.source.tree)&&/^[0-9a-f]{40}$/.test(v.target.commit)&&/^[0-9a-f]{40}$/.test(v.target.tree)&&pin(v.physical_adoption),"EXTENSION_TARGET");
 need(v.operations.every(x=>["A","M","R"].includes(x.operation)),"NO_DELETIONS");
 cursor=v.target.commit;cursorTree=v.target.tree;additions.push({file:e.file,identity:e.identity,mode:"100644"});
}
need(cursor===S.target.commit&&JSON.parse(S.new_extensions.at(-1).body).target.tree===S.target.tree,"COMPLETE_TARGET_CHAIN");
need(S.source_pins&&Object.keys(oldC.source_pins).every(k=>pin(S.source_pins[k]))&&Object.values(S.source_pins).every(pin),"SOURCE_PINS");
need(S.controls&&["public_manifest_rebind_core.py","test_public_manifest_rebinding.py","public_manifest_binding_cli.py","public_generated_manifest_binding.py","origin_predecessor_core.py"].every(k=>pin(S.controls[k])),"CONTROLS");
for(const k of ["public_manifest_binding_cli.py","public_generated_manifest_binding.py"])need(samePin(S.controls[k],oldP.control_pins[k]),"LITERAL_CONTROL_"+k);
need(Array.isArray(S.origin_context)&&S.origin_context.length===24&&new Set(S.origin_context.map(x=>x.path)).size===24&&pin(S.origin_membership)&&pin(S.origin_context_identity),"EXPLICIT_24_ORIGINS");
const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
need(S.origin_profile&&Object.keys(S.origin_profile).sort().join(",")==="request_count,request_identity,schema"&&S.origin_profile.schema==="p196.public-manifest.exact24-origins.v1"&&S.origin_profile.request_count===24&&samePin(H.pin(canonical(S.origin_context)),S.origin_profile.request_identity),"EXPLICIT_WHOLE_24_PROFILE");
need(S.review&&typeof S.review==="object"&&S.authority&&typeof S.authority==="object","REVIEW_AUTHORITY");
P.target=copy(S.target);P.context.target_commit=S.target.commit;P.context.post_baseline_origins=copy(S.origin_context);P.context.post_baseline_origin_profile=copy(S.origin_profile);
P.extensions=P.extensions.concat(additions);P.source_pins=copy(S.source_pins);P.control_pins=copy(S.controls);P.physical_adoption=copy(S.physical_adoption);
P.scope={status:"ROOT_SELECTED_COMPLETE_PUBLIC_TARGET_PENDING_ALL_MAINTENANCE_GATES",antecedent_selection:oldP.scope,current_target:copy(S.target),current_target_files:S.target_files,current_selection:copy(S.review),original_membership_proof:copy(S.origin_membership),origin_context:copy(S.origin_context_identity),source_payload_mutation:false,changed_paths_on_success:["docs/history/physical_migration.json"],current_python_cases:null,required_python_cases:S.case_count,native_acceptance:false,main_publication:false,qualification:"All additional original roles are explicit; original owner metadata is preserved. Native and main-publication acceptance remain separate."};
const planRaw=JSON.stringify(P,null,2)+"\n",planPin=H.pin(planRaw);
C.target=copy(S.target);C.source_pins=copy(S.source_pins);C.physical_adoption=copy(S.physical_adoption);
Object.assign(C.control_pins,copy(S.controls));for(const e of additions)C.control_pins[e.file]=e.identity;C.control_pins["public_binding_plan.json"]=planPin;
need(S.publisher_files&&Object.keys(S.publisher_files).sort().join(",")==="process_runtime.py,publish_public_outputs.py,recover_public_inspection.py,run_public_publisher_cases.py,test_public_outputs.py","PUBLISHER_DOMAIN");
for(const [path,p]of Object.entries(S.publisher_files)){need(pin(p),"PUBLISHER_PIN");if(path==="process_runtime.py")need(samePin(p,oldC.control_pins[path]),"LITERAL_RUNTIME");C.control_pins[path]=p;}
need(C.commands.length===39&&C.commands.every((x,i)=>x.critical===(i<32))&&C.commands[0].stage==="owned-manifest-binding-cases","ALL_39");
const n=S.case_count;
C.commands[0].argv=["python3","-I","-B","-c","import sys,unittest; sys.path[:0]=['<public-controls>','tools']; import test_public_manifest_rebinding as t; suite=unittest.defaultTestLoader.loadTestsFromModule(t); assert suite.countTestCases()=="+n+"; result=unittest.TextTestRunner(verbosity=2).run(suite); raise SystemExit(0 if result.wasSuccessful() and result.testsRun=="+n+" and not result.skipped and not result.expectedFailures and not result.unexpectedSuccesses else 1)"];
need(eq(C.commands.slice(1),oldC.commands.slice(1)),"OTHER_38_LITERAL");
need(eq(P.limits,oldP.limits)&&P.limits.manifest_bytes===100663296&&P.limits.evidence_bytes===2147483648&&P.limits.tracked_paths===120000,"RESOURCE_LIMITS");
need(eq(P.baseline,oldP.baseline)&&eq(P.inspected,oldP.inspected)&&eq(P.fixtures,oldP.fixtures)&&P.baseline_files===oldP.baseline_files&&P.inspected_files===oldP.inspected_files,"ORIGINAL_INPUTS");
for(const k of ["map_before","original_row_counts","observed_undeclared_identity","baseline_extension_relocations"])need(eq(P.context[k],oldP.context[k]),"ORIGINAL_CONTEXT_"+k);
need(Array.isArray(C.declared_obsolete_generated_paths)&&C.declared_obsolete_generated_paths.length===0,"NO_OUTPUT_DELETIONS");
C.source_review={antecedent:oldC.source_review,current:copy(S.review),Root_authority:copy(S.authority),source_composition:"Only the first case-count gate changes among39 commands; the other38 argv vectors and all critical/final-gate flags remain literal.",actual_current_python_cases:null,required_current_python_cases:n,original_membership_proof:copy(S.origin_membership)};
C.qualification="All39 maintenance commands, exact"+n+" binding cases with zero skips or expected failures, all seven final audits, and same-job32 publisher cases remain required. Original96MiB manifest,2GiB evidence and120000-path limits are unchanged. Actual derivation measures full compact size. Detached20-output publication requires the separately bound Root INPUT and all gates. No native or main acceptance is inferred.";
const configRaw=JSON.stringify(C,null,2)+"\n";
return {plan:{body:planRaw,identity:planPin},config:{body:configRaw,identity:H.pin(configRaw)},summary:{target:S.target,target_files:S.target_files,extensions:P.extensions.length,origin_owners:24,case_count:n,commands:39,unchanged_argv:38,final_gates:7,manifest_bytes:100663296,ref_writes:0,native_acceptance:false}};
};