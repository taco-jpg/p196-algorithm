return function hosted(I,M,H,edit){
const doc=x=>JSON.parse(x.body),artifact=x=>{const body=JSON.stringify(x,null,2)+"\n";return{body,pin:H.pin(body)}};
const targets=M.objects.selection.targets,sources=targets.map(t=>t.source.git_blob);
const tests=edit(I.TransportTests.body,[
{label:"selected18queuechecks",before:'PLAN["preflight"]["counts"],[14,8,16]',after:'PLAN["preflight"]["counts"],[14,8,18]'},
{label:"selected18queueprogram",before:"9159a448c963568f717d08a33ea3047b1d976ee2",after:I.Tests.pin.git_blob},
{label:"exact288stagedinputs",before:"self.assertEqual(len(rows),224)",after:"self.assertEqual(len(rows),288)"}],H);
const tuple=artifact({schema:"P196_QUEUE3_EXACT_FIVE_TARGET_TUPLES_V1",status:"DISABLED_SOURCE_ONLY_UNENTERED",
 sources,targets:targets.map(t=>({module:t.module,source:t.source,full:t.full,imported:t.imported,source_plan:t.source_plan,source_peer:t.source_peer,source_peer_format:t.source_peer_format,spec:t.files.spec.pin,events:t.events,queue_dependencies:t.queue_dependencies})),
 initial_provider_count:88,initial_context_files:191,internal_target_edges:0,native_actions:0});
const P=doc(I.NativePlan);
P.status="DISABLED_HOSTED_FIXED_FIVE_QUEUE";P.sources=sources;
P.roots.queue_control_root=M.objects.config.control_root;P.roots.queue_context=M.objects.config.context;
P.preflight.queue_pin=I.Tests.pin;P.preflight.transport_pin=tests.pin;P.preflight.counts=[14,8,18];
P.preflight.qualification="Original14 and donor8 remain literal. Eighteen queue tests preserve all sixteen prior regression topics and add complete original queued-provider evidence validation and negative custody/pin tests. All five selected targets have no internal dependency; generic dependency skip/promotion is exercised with isolated fixtures. Ten staged-transport tests change only the exact queue-test pin, eighteen-test count and288 input-row count. All fifty tests are mandatory before the original archive acquisition; none has been run by the author.";
P.fresh={...P.fresh,status:"DISABLED_FIXED_FIVE_QUEUE_REVIEW_REQUIRED",adapter:I.Runner.pin,config:M.config.pin,guard:M.guard.pin,input_map:M.input_map.pin,policy:I.Policy.pin,authority:I.Authority.pin,selection:M.selection.pin,provider_plan:M.provider_plan.pin,independent_adapter_peer:null,initial_provider_count:88,initial_context_files:191,files:M.objects.input_map.files,pending_files:[],actual_ready:null};
P.execution.authorized=false;P.source_selection=M.selection.pin;P.source_tuple=tuple.pin;
P.provider_graph={nodes:93,edges:162,initial_providers:88,original_providers:83,local_four_gate_providers:5,targets:5,internal_target_edges:0,reachable_nodes:93};
P.local_provider_custody=[...P.local_provider_custody,...I.qualified.map(x=>{const r=doc(x);return{module:r.module,source:r.source,object:r.object,authority:r.authority,status:r.status,original_run:{run_id:53031160724,job_id:164207650509,head:"709277b64a236cb1afaa3218ac0d0348b9a23942"},publication_run:{run_id:53035308135,job_id:164221378501,head:"e139bdbd63f12a4aad6b1b20053c6163d9302cf3"},manifest:I.Manifest.pin,report:r.authority.native_report,provider_replay_allowed:false}})];
P.authority_scope={consumed:873,external_reserved:44,qualification:"Pinned Guard1-9/Root scope, prior queue1 entries, and all five actual queue2 consumed sources. Failed actual5 remains consumed. Three original queue2 accepted providers are copied under literal Root custody rows; G46 is consumption-only,58f stays skipped/unentered. Later external cohorts remain unmerged. Trace is consumption-only. All36 donor8 fixture paths remain test-only and outside the88 native-provider graph/context."};
P.unresolved=["Root must publish an independent acyclic adapter review for the nine exact selected control pins; fresh.independent_adapter_peer is explicitly null and the disabled tuple cannot execute.","Root must freeze only reviewed status/authorization fields and exact propagated identities, obtain a final hosted review, then create the sole new ACTIVATE child. No stage, ref, activation or native action is performed by the author."];
P.qualification="Disabled third fixed-five queue. One original preparation2 archive and copied88-provider context. Five new independent sources, each with four original gates. All prior queue2 sources remain consumed; no accepted or failed source is replayed. Unchanged integrity/failure policy permits later independent leaves after a failure, without automatic retry. Test-only donor objects remain outside native imports.";
P.staged_input_count_bound={previous:256,selected:320,exact_rows:288,reason:"Three complete original queued-provider evidence sets and literal custody rows add staged metadata. All per-file bounds, exact object-media/cache transport and hydration limits remain unchanged."};
P.measured_immediate_predecessor={...M.objects.config.preceding_fixed_queue2,publication_manifest:I.Manifest.pin,custody_adoption:I.RootAdoption.pin,qualified_provider_rows:I.qualified.map(x=>x.pin),original_native_processes:17,provider_replays:0};
P.authoring_status={native_calls:0,python_tests:"NOT_RUN_MANDATORY_ON_HOST",artifact_acquisitions:0,job_log_requests:0,object_acquisitions:0,ref_mutations:0,activation:false};
const plan=artifact(P),old=I.NativeController.body;
const changes=[
{label:"uniquequeue3route",before:"root972-fixed-five-queue2-preflight-repair",after:"root972-fixed-five-queue3-once",count:4},
{label:"queue3controlroot",before:"fixed_five_native_queue2_v1",after:"fixed_five_native_queue3_v1"},
{label:"queue3context",before:"fixed_five2_v1",after:"fixed_five3_v1"},
{label:"exactnewsourceorder",before:old.match(/^FIXED_SOURCES=.*$/m)[0],after:"FIXED_SOURCES="+JSON.stringify(sources)},
{label:"disabledplanpin",before:old.match(/^PLAN_PIN=.*$/m)[0],after:"PLAN_PIN="+JSON.stringify(plan.pin)},
{label:"initial88providers",before:'F["initial_provider_count"]==85',after:'F["initial_provider_count"]==88'},
{label:"initial191files",before:'F["initial_context_files"]==185',after:'F["initial_context_files"]==191'},
{label:"required18queuechecks",before:'P["preflight"]["counts"]==[14,8,16]',after:'P["preflight"]["counts"]==[14,8,18]'},
{label:"exact288inputswithin320",before:"1<=len(files)<=256",after:"1<=len(files)<=320"},
{label:"runall18queuechecks",before:'("pure_fixed_queue_preflight",16',after:'("pure_fixed_queue_preflight",18'},
{label:"ready88providers",before:'ready["provider_count"]==85',after:'ready["provider_count"]==88'},
{label:"ready191files",before:'len(ready["context_files"])==185',after:'len(ready["context_files"])==191'},
{label:"printed88providers",before:'printed["provider_count"]==85',after:'printed["provider_count"]==88'},
{label:"printed191files",before:'printed["context_files"]==185',after:'printed["context_files"]==191'}];
const controller=edit(old,changes,H),w=I.NativeWorkflow.body;
const oldObjectLines=w.split("\n").filter(x=>/fixed_five2_v1\/work\/objects\//.test(x)).join("\n");
const newObjectLines=targets.map(t=>"            "+M.objects.config.context+"/work/objects/"+t.module.replaceAll(".","/")+".olean").join("\n");
const workflow=edit(w,[
{label:"queue3workflowname",before:"name: P196 Root972 second fixed-five queue preflight repair",after:"name: P196 Root972 third fixed-five queue"},
{label:"queue3targetobjectaliases",before:oldObjectLines,after:newObjectLines},
{label:"queue3uniqueactivationroute",before:"root972-fixed-five-queue2-preflight-repair",after:"root972-fixed-five-queue3-once",count:10},
{label:"queue3controlroot",before:"fixed_five_native_queue2_v1",after:"fixed_five_native_queue3_v1"},
{label:"queue3readycontext",before:"fixed_five2_v1",after:"fixed_five3_v1"},
{label:"selectedcontrollerpin",before:w.match(/CONTROLLER_PIN=\{.*\}/)[0],after:"CONTROLLER_PIN="+JSON.stringify(controller.pin)}],H);
const delta=artifact({schema:"P196_QUEUE3_HOSTED_EXACT_INVERSES_V1",status:"DISABLED_ONLY",controller:{original:controller.original,selected:controller.pin,edits:controller.edits,inverse_exact:true},workflow:{original:workflow.original,selected:workflow.pin,edits:workflow.edits,inverse_exact:true},transport_tests:{original:tests.original,selected:tests.pin,edits:tests.edits,inverse_exact:true},input_count_policy:{old_cap:256,new_cap:320,actual_rows:288,all_per_file_transport_and_hydration_limits_unchanged:true},native_actions:0,python_tests:"NOT_RUN"});
return{tests,tuple,plan,controller,workflow,delta,objects:{plan:P}};
};