function finish230Controls(draft,closure,actual,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),pretty=x=>JSON.stringify(x,null,2)+"\n",fp=H.fingerprint;
 const id=fp(closure.identityRaw),manifest=fp(closure.manifestRaw),graph=fp(closure.graphRaw);
 const changesR=[],changesW=[];
 function replace(raw,list,name,before,after,count=1){const n=raw.split(before).length-1;if(n!==count)throw Error(name+" occurrence "+n);list.push({id:name,old:before,new:after,occurrences:n});return raw.split(before).join(after);}
 let runner=draft["draft/HOSTED_RUNNER.py"];
 runner=replace(runner,changesR,"admitted-parent scope status",runner.split("\n")[1],
 '"""Disabled sole230 core16/adapter18 preparation; exact original admitted228 provider reuse, fresh Root797 authority required."""');
 runner=replace(runner,changesR,"actual52 physical custody pin","PHYSICAL_CUSTODY = (None, None)",'PHYSICAL_CUSTODY = ('+id.bytes+', "'+id.sha256+'")');
 runner=replace(runner,changesR,"actual52 physical Git pin","PHYSICAL_CUSTODY_GIT = None",'PHYSICAL_CUSTODY_GIT = "'+id.git_blob_sha1+'"');
 runner=replace(runner,changesR,"sole230 receipt success label","PASS_SMALL_LOW110_SURVIVOR_SUCCESSOR_REPAIR01_CORE","PASS_UPPER_TWELVE_POSITIVE_RETURN_CORE");
 let workflow=draft["draft/HOSTED_WORKFLOW.yml.txt"];
 workflow=replace(workflow,changesW,"current runner hash",fp(draft["draft/HOSTED_RUNNER.py"]).sha256,fp(runner).sha256,2);
 workflow=replace(workflow,changesW,"actual52 custody byte and SHA gate",'assert len(custody)==None and hashlib.sha256(custody).hexdigest()==None',
 'assert len(custody)=='+id.bytes+' and hashlib.sha256(custody).hexdigest()=="'+id.sha256+'"');
 const full=clone(JSON.parse(draft["EXACT_SCOPE_DELTA.json"]));
 const replacements=new Map(changesR.map(x=>[x.old,x.new]));
 for(const g of full.runner.groups)if(replacements.has(g.new))g.new=replacements.get(g.new);
 full.runner.groups.push(changesR.find(x=>x.id==="sole230 receipt success label"));
 for(const g of full.workflow.groups){
  if(g.id==="runner SHA pin")g.new=fp(runner).sha256;
  if(g.id==="unresolved exact physical custody gate"){g.id="actual52 exact physical custody gate";g.new=changesW.find(x=>x.id==="actual52 custody byte and SHA gate").new;}
 }
 full.schema="p196-sole230-current-exact-control-delta-v1";full.status="DISABLED_ACTUAL_PARENT_BOUND_CURRENT_PEER_REQUIRED";
 full.runner.after=fp(runner);full.workflow.after=fp(workflow);full.pending_physical_values_are_null=false;
 full.preserved_pending_draft={runner:fp(draft["draft/HOSTED_RUNNER.py"]),workflow:fp(draft["draft/HOSTED_WORKFLOW.yml.txt"])};
 function apply(raw,groups,reverse){let x=raw;for(const g of reverse?[...groups].reverse():groups){const from=reverse?g.new:g.old,to=reverse?g.old:g.new;if(x.split(from).length-1!==g.occurrences)throw Error("inverse "+g.id);x=x.split(from).join(to);}return x;}
 if(apply(draft["reference/baseline228r1/HOSTED_RUNNER.py"],full.runner.groups,false)!==runner||
 apply(runner,full.runner.groups,true)!==draft["reference/baseline228r1/HOSTED_RUNNER.py"]||
 apply(draft["transport02/candidate/current/HOSTED_WORKFLOW.yml.txt"],full.workflow.groups,false)!==workflow||
 apply(workflow,full.workflow.groups,true)!==draft["transport02/candidate/current/HOSTED_WORKFLOW.yml.txt"])throw Error("whole baseline inverse");
 if(apply(runner,changesR,true)!==draft["draft/HOSTED_RUNNER.py"]||apply(workflow,changesW,true)!==draft["draft/HOSTED_WORKFLOW.yml.txt"])throw Error("whole draft inverse");
 const actualAdm=JSON.parse(actual.admission.raw),account=JSON.parse(closure.accountingRaw);
 const parentBinding={status:"ACTUAL_ORIGINAL_PARENT_ADMITTED",module:"OneEightLow111SmallSurvivorSuccessor",admission:actual.admission.pin,receipt:{...actual.receipt.pin,raw_preserved:true},transport:actual.transport.pin,source:actual.source.pin,full_audit:actual.audit.pin,
 object:actualAdm.actual_generated_object,source_imports:["OneEightLow111FifteenSixReduction"],provider_stage_repeats:0,
 source_authority_qualification:"The source230 peer's original pending-parent notes remain historical. Actual repaired228 has the same full public contract and its exact reviewed source/object is now bound.",
 whole_parent_success_report_reused_not_rerun:true};
 const a=JSON.parse(draft["draft/ACTIVATION.TEMPLATE.json"]);
 a.status="DISABLED_SOLE230_ACTUAL_PARENT_BOUND_CURRENT_REVIEW_AND_FRESH_ROOT797_AUTHORITY_REQUIRED";
 a.approved_runner_sha256=fp(runner).sha256;a.approved_workflow_sha256=fp(workflow).sha256;
 a.physical_custody_sha256=id.sha256;a.closed_manifest_pin=[manifest.bytes,manifest.sha256];
 a.latest_root_accounting_observation=account;a.prior_accounting.historical_evidence.push(...closure.newEvents);
 a.admitted_supplier228=parentBinding;delete a.required_parent228_admission;delete a.current_draft_finalization;
 a.current_finalization={parent_receipt_bound:true,closed_manifest_ready:true,identity52_ready:true,actual_current_observation_bound:true,current_control_peer_required:true,fresh_Root797_authority_required:true,no_current_native_authority:true};
 a.activation_instructions="Disabled sole230 only. Exact admitted repaired228 original object and transport are bound with prior35 providers, for36 selected/52 historical/72 parts/81937768 bytes. Root must provide current genuine control review, fresh actual bowen/797 task/fence/expiry, unique activation, accepted preparation and operative lower-bound ledger. The current5779.5967993129926 is only a closed observation; future costs require actual receipts. Exact total stays null plus70705 UNQUANTIFIED. Every prior failed/successful event remains, including failed22863.810028137 and successful228r1t2 92.621486415 exactly once; leaves are not added separately. Generic16/original18 with4+4 outputs only; no original26 or provider stage repeats. Transport02 remains unchanged with120-second retry eligibility qualification and14/13-minute outer gates.";
 const activationRaw=pretty(a);
 const inputs=JSON.parse(draft["draft/INPUT_BINDINGS.json"]),oldPins=inputs.pins;
 inputs.schema="p196-sole230-disabled-current-input-bindings-v1";inputs.status="DISABLED_REAL_PARENT_BOUND_CURRENT_PEER_AND_FRESH_AUTHORITY_REQUIRED";
 inputs.pins={runner:fp(runner),workflow:fp(workflow),activation_template:fp(activationRaw),
 source:oldPins.source,full_literal_audit:oldPins.full_literal_audit,source_peer:oldPins.source_peer,source_peer_descriptor:oldPins.source_peer_descriptor,source_peer_readback:oldPins.source_peer_readback,source_handoff:oldPins.source_handoff,
 baseline_runner:oldPins.baseline_runner,transport02_workflow:oldPins.transport02_workflow,transport02_peer:oldPins.transport02_peer,transport02_peer_descriptor:oldPins.transport02_peer_descriptor,transport02_peer_readback:oldPins.transport02_peer_readback,
 original51_identities:oldPins.original51_identities,original35_manifest:oldPins.original35_manifest,standard_library:oldPins.standard_library,
 identity52:id,closed36:manifest,source_import_closure:graph,preserved_history:fp(closure.historyRaw),current_accounting:fp(closure.accountingRaw),
 actual_parent228_admission:actual.admission.pin,actual_parent228_object:actualAdm.actual_generated_object,actual_parent228_receipt:actual.receipt.pin,actual_parent228_transport:actual.transport.pin,
 frozen_draft_runner:fp(draft["draft/HOSTED_RUNNER.py"]),frozen_draft_workflow:fp(draft["draft/HOSTED_WORKFLOW.yml.txt"]),frozen_draft_inputs:fp(draft["draft/INPUT_BINDINGS.json"])};
 inputs.provider_selection={status:"COMPLETE_EXACT_ACCEPTED_REMOTE_CLOSURE",accepted_providers:JSON.parse(closure.manifestRaw).objects.map(x=>x.module),selected_count:36,historical_identity_count:52,encoded_parts:72,total_raw_object_bytes:81937768,
 prior35_rows_exact:true,prior51_rows_exact:true,new_provider:parentBinding,physical_presence_claimed:false,provider_compile_replay:0};
 inputs.count_joins={historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36,status:"CURRENT_EXACT_REQUIREMENTS_WITH_COMPLETE_CLOSED_INPUTS"};
 inputs.accounting=account;inputs.qualification="Complete disabled sole230 preparation; actual parent closure bound, independent current-control review and fresh Root authority still required. No source/old-suite/provider/native repetition; original26 excluded.";
 const scope=JSON.parse(draft["SCOPE.json"]);scope.status="DISABLED_ACTUAL_PARENT_BOUND_CURRENT_REVIEW_AND_AUTHORITY_REQUIRED";
 scope.parent228=parentBinding;scope.final_provider_counts=inputs.provider_selection;scope.current_accounting=account;
 return {runner,workflow,activationRaw,inputsRaw:pretty(inputs),scopeRaw:pretty(scope),fullDelta:full,pendingDraftDelta:{schema:"p196-sole230-actual-parent-draft-successor-delta-v1",runner:{before:fp(draft["draft/HOSTED_RUNNER.py"]),after:fp(runner),groups:changesR,whole_inverse_exact:true},workflow:{before:fp(draft["draft/HOSTED_WORKFLOW.yml.txt"]),after:fp(workflow),groups:changesW,whole_inverse_exact:true},native:0,qualification:"The frozen draft and161 observations remain historical. The sole success-status string was an inherited scope label caught before finalization; finalization control flow is unchanged."},parentBinding};
}