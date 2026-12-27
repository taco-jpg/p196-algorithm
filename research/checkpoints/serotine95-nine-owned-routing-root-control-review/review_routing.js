function reviewOwnedRouting(I,H){
 const cklist=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(n,v)=>{cklist.push({name:n,passed:!!v});if(!v)throw Error(n)};
 const ob="research/serotine134-nine-source-union91-native-20261224",nb="research/serotine95-affine-nine-consumers-r1-native-20261224",core="fae998114ae56f7db8bc41434d632c34dec585dd",base="8f974c1fbdb44ae806d969bc8d5dabae9496fb4b";
 ck("actual_core",I.core.sha===core&&I.core.tree.sha==="7a794257ad90bf4347a6d47835d26da55584ce7b");
 ck("sole_parent",I.core.parents.length===1&&I.core.parents[0].sha===base);
 ck("actual_retired_base",I.base.sha===base&&I.base.tree.sha==="9dce08541a5574906eb87e1ce1a5a66272b7d5c1"&&I.base.parents[0].sha==="6717ac211722e0d960cf8058c2b521c9c7338982");
 const pairs=[["controller",'BRANCH="'+ob+'"','BRANCH="'+nb+'"'],["workflow","branches: ["+ob+"]","branches: ["+nb+"]"],["scope",'"activation_branch": "'+ob+'"','"activation_branch": "'+nb+'"']];
 for(const[n,a,b]of pairs){ck(n+"_one_frame",I["old_"+n].split(a).length===2&&I[n].split(b).length===2);ck(n+"_complete_forward",I["old_"+n].replace(a,b)===I[n]);ck(n+"_complete_inverse",I[n].replace(b,a)===I["old_"+n]);}
 const S=JSON.parse(I.scope),OS=JSON.parse(I.old_scope),C=I.contract,OC=I.old_contract;
 ck("prepared",S.status==="PREPARED_INACTIVE");
 for(const k of["source_commit","activation_base","root_control_review","independent_control_review"])ck("unfrozen_"+k,S[k]===null);
 ck("only_scope_branch",eq({...OS,activation_branch:nb},S));
 ck("nine_modules",S.new_module_count===9&&S.targets.length===9);
 ck("nine_endpoints",S.new_endpoint_count===9&&S.targets.flatMap(t=>t.endpoints).length===9);
 ck("91_providers",S.old_module_count===91&&S.provider_union_count===91);
 ck("27_stages",S.new_native_stages===27);
 ck("legacy6_111",S.legacy_module_count===6&&S.legacy_graft_count===111);
 ck("exact_targets",eq(S.targets,OS.targets));
 ck("no_old_processes",S.old_builds===0&&S.old_replays===0&&S.new_tool_builds===0);
 ck("no_original_requests",S.receiver_original_requests_in_this_gate===0);
 ck("no_canonical_ledger_trace",S.canonical_verifier_invoked===false&&S.new_ledger_entries===0&&S.new_trace_files===0);
 ck("exact23delta",I.delta.changes.length===23);
 ck("10adds13mods",I.delta.changes.filter(x=>!x.old).length===10&&I.delta.changes.filter(x=>x.old).length===13&&I.delta.changes.every(x=>x.current));
 ck("only_gate_paths",I.delta.changes.every(x=>x.path.startsWith(I.prefix+"/")));
 ck("no_source_review_edits",I.delta.changes.every(x=>!/(\/sources\/|\/reviews\/)/.test(x.path)));
 ck("no_workflow_installed",I.delta.changes.every(x=>!x.path.startsWith(".github/workflows/")));
 ck("bound_contract",C.reviewed_commit===core&&C.source_identity_binding_pending===false);
 ck("schema_status",C.required_report_schema==="p196-r134-nine-source-union91-control-review-v1"&&C.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 ck("same_required_literals",eq(C.required_literals,OC.required_literals));
 ck("same_counts_descriptor",["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"].every(k=>C[k]===OC[k]));
 ck("same_freeze_fields",eq(C.freeze_fields,OC.freeze_fields));
 ck("two_fresh_controls",eq(C.controls_required,["root","independent"])&&C.distinct_reviewer_strings_required===true&&C.current_approval===false);
 ck("exact17roles",Object.keys(C.roles).length===17&&I.actual_roles.length===17);
 for(const[role,p]of Object.entries(C.roles)){const e=I.actual_roles.find(x=>x.role===role);ck("actual_role_"+role,e?.path===p.path&&e.entry.sha===p.git_blob&&e.entry.size===p.bytes);if(!["controller","workflow"].includes(role))ck("unchanged_role_"+role,eq(p,OC.roles[role]));}
 ck("controller_pin",eq(C.roles.controller,{path:OC.roles.controller.path,...H(I.controller)}));
 ck("workflow_pin",eq(C.roles.workflow,{path:OC.roles.workflow.path,...H(I.workflow)}));
 ck("binding_parent",I.binding.parents.length===1&&I.binding.parents[0].sha===core);
 ck("bound_publication",I.publication.actual_core===core&&I.publication.actual_tree===I.core.tree.sha&&eq(I.publication.actual_parents,[base]));
 ck("owned_routing",C.routing_revision.old_branch===ob&&C.routing_revision.activation_branch===nb&&C.routing_revision.behavioral_change_count===3);
 ck("historical_root",I.supersession.historical_controls.find(x=>x.role==="root").historical_checks===586&&I.supersession.historical_controls.every(x=>x.current_routing_approval===false));
 ck("historical_peer",I.supersession.historical_controls.find(x=>x.role==="independent").historical_checks===1515);
 ck("no_permissions_change",I.supersession.no_permissions_or_rules_changed===true);
 ck("unchanged_source_api",I.supersession.authorization.behavioral_changes.length===3&&S.target_sources_unchanged===true);
 ck("author_counts_separate",I.author_report.checks_passed===476&&I.author_report.checks_failed===0);
 return{schema:C.required_report_schema,status:C.required_status,reviewer:"Root95-owned-route-current-control-review",reviewed_commit:core,source_prefix:I.prefix,candidate_binding:I.binding.sha,prior_current_control:"41433a17b36b93584b7648e5e4e8839cfc0013d3",new_module_count:9,new_endpoint_count:9,old_module_count:91,new_native_stages:27,legacy_module_count:6,legacy_graft_count:111,target_descriptor_sha256:C.target_descriptor_sha256,source_api_reviews_preserved:true,source_audit_changed:false,received1912_binding_ready:true,checks_passed:cklist.length,checks_failed:0,blockers:[],...C.roles,fresh_routing_checks:cklist,behavioral_changes:["controller BRANCH","scope.activation_branch","workflow push branch filter"],previous_root_checks:586,previous_root_checks_counted_as_current:false,previous_independent_checks:1515,previous_independent_checks_counted_as_current:false,author_checks_reported:476,author_checks_reexecuted_by_root:false,author_checks_counted_as_current:false,assessment:"Exact reversible routing-only revision. Complete controller and workflow inverse equality preserves their previously reviewed verification, provider, resource, and permission behavior. No mathematical source or dependency object changed.",native_acceptance:false,python_executed:false,lean_executed:false,operations:{ref_writes:0,native_runs:0,original_requests:0,old_proof_replays:0},original196_status:"UNDECIDED"};
}
