return function build(I,M,H,edit){
const clone=x=>JSON.parse(JSON.stringify(x)),doc=x=>JSON.parse(x.body),artifact=x=>{const body=JSON.stringify(x,null,2)+"\n";return{body,pin:H.pin(body)}};
const targets=M.objects.selection.targets,sources=targets.map(t=>t.source.git_blob),rows=M.statistics.files;
const tests=edit(I.transport_tests.body,[
 {label:"exact-selected18-queue-test-pin",before:"6ffdbf3a17d91a2c7a573525bf8e27e65f3b9612",after:I.tests.pin.git_blob},
 {label:"exact-selected-staged-row-count",before:"self.assertEqual(len(rows),288)",after:"self.assertEqual(len(rows),"+rows+")"}
],H);
const tuple=artifact({schema:"P196_QUEUE4_EXACT_FIVE_CAP_TUPLES_V1",status:"DISABLED_SOURCE_ONLY_UNENTERED",sources,
 targets:targets.map(t=>({module:t.module,source:t.source,full:t.full,imported:t.imported,source_plan:t.source_plan,source_peer:t.source_peer,source_peer_format:t.source_peer_format,spec:t.files.spec.pin,events:t.events,queue_dependencies:t.queue_dependencies})),
 initial_provider_count:89,initial_context_files:193,internal_target_edges:1,source_closure:I.source_closure,source_closure_packet:I.source_closure_packet,native_actions:0});
const P=doc(I.old_plan);P.status="DISABLED_HOSTED_FIXED_FIVE_QUEUE";P.sources=sources;
P.roots.queue_control_root=M.objects.config.control_root;P.roots.queue_context=M.objects.config.context;
P.preflight.queue_pin=I.tests.pin;P.preflight.transport_pin=tests.pin;
P.preflight.qualification="Original14 and donor8 programs remain literal. Eighteen queue tests retain the four-gate/no-retry/budget/integrity regressions and directly exercise the actual first-G47 to last-G47 dependency, seven existing peer schemas, and all six complete original singleton custody records. Ten transport tests change only the exact selected queue-test pin and300-row count. All50 pure tests are mandatory before the one original archive; author execution is NOT_RUN.";
P.fresh={...P.fresh,status:"DISABLED_FIXED_FIVE_QUEUE_REVIEW_REQUIRED",adapter:I.runner.pin,config:M.config.pin,guard:M.guard.pin,input_map:M.input_map.pin,policy:I.policy.pin,authority:I.authority.pin,finalizer:I.finalizer.pin,selection:M.selection.pin,provider_plan:M.provider_plan.pin,
 independent_adapter_peer:null,initial_provider_count:89,initial_context_files:193,trace_scope:M.objects.selection.trace_scope,files:M.objects.input_map.files,pending_files:M.objects.input_map.pending_files,actual_ready:null};
P.execution.authorized=false;P.source_selection=M.selection.pin;P.source_tuple=tuple.pin;
P.provider_graph={nodes:94,edges:164,initial_providers:89,original_providers:83,local_four_gate_providers:6,targets:5,internal_target_edges:1,reachable_nodes:94};
P.local_provider_custody=Object.values(I.local_descriptors).map(d=>({module:d.module,source:d.source,object:d.object,original_run:d.original_run,publication_run:d.publication_run,manifest:d.files.publication_manifest.pin,report:d.files.report.pin,status:d.status,provider_replay_allowed:false}));
P.authority_scope={consumed:878,external_reserved:44,qualification:"Bounded original Guard1-9 and Root records plus all three actual partial queue outcomes. All five queue3 sources remain consumed, including failed41c. None is replayed or used as a provider. Later external cohorts remain unmerged. Six original singleton providers include required Trace. Existing36 donor8 fixture paths also supply already-qualified6f/High and add no extra native context modules."};
P.unresolved=[...M.objects.selection.missing_inputs,
 "Root must publish an independent acyclic adapter review binding the exact nine selected control pins; fresh.independent_adapter_peer remains null.",
 "Root must freeze only reviewed authorization/status fields and propagated pins, then obtain the separate hosted review and create the sole new ACTIVATE child."];
P.qualification="Disabled fourth fixed-five cap queue. One original preparation2 archive, copied89-provider context, five new cap entries and one exact first-G47 to last-G47 dependency. Original stage/checker/LocalRun/budgets/finalizer/no-retry and final-integrity rules remain. Failed dependency skips the last cap without consumption; independent caps may continue only under the original integrity rule.";
P.staged_input_count_bound={previous:320,selected:320,exact_rows:rows,reason:"Unused queue2 provider evidence is removed; required Trace/Actual1902 custody and original queue3 consumption metadata are added. No input-count cap, per-file transport bound, archive bound or hydration limit changes."};
P.measured_immediate_predecessor={...M.objects.config.preceding_fixed_queue3,original_native_processes:17,provider_replays:0,qualification:"Actual original partial result: four accepted, one failed, allfive consumed. Original full result publication is required; no new provider qualification is inferred."};
P.test_only_fixture_scope={original_donor8_preserved:true,fixture_paths:36,scope:"Same immutable6f/High fixture bytes now also belong to the required qualified provider union. No additional native module, accepted-provider replay, or unused queue2 object acquisition."};
P.authoring_status={native_calls:0,python_tests:"NOT_RUN_MANDATORY_ON_HOST",artifact_acquisitions:0,job_log_requests:0,object_acquisitions:0,ref_mutations:0,activation:false};
const plan=artifact(P),old=I.old_controller.body;
const controller=edit(old,[
 {label:"unique-queue4-activation-route",before:"root972-fixed-five-queue3-once",after:"root972-fixed-five-queue4-once",count:4},
 {label:"queue4-control-root",before:"fixed_five_native_queue3_v1",after:"fixed_five_native_queue4_v1"},
 {label:"queue4-context",before:"fixed_five3_v1",after:"fixed_five4_v1"},
 {label:"five-exact-cap-sources",before:old.match(/^FIXED_SOURCES=.*$/m)[0],after:"FIXED_SOURCES="+JSON.stringify(sources)},
 {label:"disabled-exact-plan",before:old.match(/^PLAN_PIN=.*$/m)[0],after:"PLAN_PIN="+JSON.stringify(plan.pin)},
 {label:"initial89-providers",before:'F["initial_provider_count"]==88',after:'F["initial_provider_count"]==89'},
 {label:"initial193-context-files",before:'F["initial_context_files"]==191',after:'F["initial_context_files"]==193'},
 {label:"required-trace-provider",before:'F["trace_scope"]=="CONSUMPTION_ONLY_NOT_A_PROVIDER"',after:'F["trace_scope"]=="QUALIFIED_COPY_ONLY_PROVIDER_REQUIRED_BY_SELECTED_CAPS"'},
 {label:"prepared89-providers",before:'ready["provider_count"]==88',after:'ready["provider_count"]==89'},
 {label:"prepared193-files",before:'len(ready["context_files"])==191',after:'len(ready["context_files"])==193'},
 {label:"printed89-providers",before:'printed["provider_count"]==88',after:'printed["provider_count"]==89'},
 {label:"printed193-files",before:'printed["context_files"]==191',after:'printed["context_files"]==193'}
],H);
const w=I.old_workflow.body,oldPaths=w.split("\n").filter(l=>/fixed_five3_v1\/work\/objects\//.test(l)).join("\n"),newPaths=targets.map(t=>"            "+M.objects.config.context+"/work/objects/"+t.module.replaceAll(".","/")+".olean").join("\n");
const workflow=edit(w,[
 {label:"queue4-workflow-name",before:"name: P196 Root972 third fixed-five queue",after:"name: P196 Root972 fourth fixed-five cap queue"},
 {label:"five-selected-original-object-aliases",before:oldPaths,after:newPaths},
 {label:"queue4-unique-activation-route",before:"root972-fixed-five-queue3-once",after:"root972-fixed-five-queue4-once",count:10},
 {label:"queue4-control-root",before:"fixed_five_native_queue3_v1",after:"fixed_five_native_queue4_v1"},
 {label:"queue4-context",before:"fixed_five3_v1",after:"fixed_five4_v1"},
 {label:"exact-disabled-controller",before:w.match(/CONTROLLER_PIN=\{.*\}/)[0],after:"CONTROLLER_PIN="+JSON.stringify(controller.pin)}
],H);
const delta=artifact({schema:"p196.queue4.hosted-exact-inverse.v1",status:"DISABLED_PENDING_REVIEW",controller:{original:controller.original,selected:controller.pin,edits:controller.edits,inverse_exact:true},workflow:{original:workflow.original,selected:workflow.pin,edits:workflow.edits,inverse_exact:true},transport_tests:{original:tests.original,selected:tests.pin,edits:tests.edits,inverse_exact:true},
 limits:"All original transport/hydration/process/source/checker limits remain literal; input cap320 is unchanged.",native_actions:0,python_tests:"NOT_RUN"});
return{tests,tuple,plan,controller,workflow,delta,objects:{plan:P}};
};