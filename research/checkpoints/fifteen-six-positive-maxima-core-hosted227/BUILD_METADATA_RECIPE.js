function build227Metadata(baseline,files,target,scope,providers,baselineAuthority,sourcePeer,accounting226,identityContinuity,fingerprint) {
 const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
 const graph=JSON.parse(providers.graph),closed=JSON.parse(providers.closed);
 const observation=clone(accounting226);
 observation.schema="p196-positive-maxima227-preparation-accounting-v1";
 observation.pending223.status="Unresolved in the latest retained Root observation; last reported running. No current terminal outcome is inferred.";
 observation.pending223.qualification="Cost is unknown in this frozen preparation and is not zero. Root must bind its actual terminal charge before any fresh227 activation.";
 observation.qualification="Preparation-time observation5473.0021431139926 only.22254.488722586 and221285.339314226 already occur once; no costs reset or re-added. Later223 and any subsequent charges require actual fresh Root accounting. Exact total remains null with permanent70705 UNQUANTIFIED.";
 files["CURRENT_ACCOUNTING_OBSERVATION.json"]=json(observation);
 const history=clone(JSON.parse(baseline["PRESERVED_HISTORY.json"]));
 history.schema="p196-positive-maxima227-preserved-history-v1";
 history.events.push({kind:"actual222_admitted_unique_cost_Root_report",...clone(observation.newly_closed_events_already_counted_once[0]),already_counted_once:true},{kind:"actual221_admitted_execution_baseline_unique_cost",...clone(observation.newly_closed_events_already_counted_once[1]),already_counted_once:true},{kind:"scope223_pending_at227_preparation_no_cost_assumption",...clone(observation.pending223)});
 history.latest_observation=clone(observation);history.actual221_execution_baseline=clone(baselineAuthority);
 history.original221_history_preimage=fingerprint(baseline["PRESERVED_HISTORY.json"]);
 history.selected227_provider_scope={selected:clone(providers.selected),historical_identity_count:51,source_direct_imports:clone(target.source_imports),actual221_original_object_reused:true,current_physical_cache_claimed:false};
 history.raw_native_receipts_reserialized=false;
 files["PRESERVED_HISTORY.json"]=json(history);
 const continuity={
  schema:"p196-native227-current-identity-continuity-v1",actual_current_agent:797,owner:"bowen",
  historical_executed221_agent:516,current_claim:null,current_fence:null,current_expiry:null,current_authority:null,
  source:"Root reports original516 private session lost after runtime replacement; authenticated replacement identity is actual bowen797 GPT-6 Astra Pro. This is identity continuity, not an assertion that797 is516.",
  retained226_identity_record:fingerprint(files["reference/identity226/CURRENT_IDENTITY_CONTINUITY.json"]),
  exact_code_change:'task["agentNumber"] == 516 -> task["agentNumber"] == 797',
  owner_task_fence_status_expiry_guards_unchanged:true,native_authority_granted:false
 };
 files["CURRENT_IDENTITY_CONTINUITY.json"]=json(continuity);
 const template=clone(JSON.parse(baseline["ACTIVATION.TEMPLATE.json"]));
 template.status="DISABLED_SOLE227_PROVIDER_COMPLETE_PENDING_CURRENT_REVIEW_AND_AUTHORITY";
 template.approved_runner_sha256=fingerprint(files["HOSTED_RUNNER.py"]).sha256;
 template.approved_workflow_sha256=fingerprint(files["HOSTED_WORKFLOW.yml.txt"]).sha256;
 template.target_order=[target.module];
 template.physical_custody_sha256=fingerprint(providers.identity).sha256;
 template.closed_manifest_pin=[fingerprint(providers.closed).bytes,fingerprint(providers.closed).sha256];
 template.provider_restoration.accepted_modules=35;
 template.prior_accounting.historical_evidence=clone(history.events);
 template.latest_root_accounting_observation=clone(observation);
 template.activation_instructions="Disabled227 selects only OneEightLow111FifteenSixPositiveMaxima generic18 and its complete literal18:2 source outputs plus2 audit outputs. Restore35 exact accepted objects,33 originals plus208 and221; all six count joins51/35/35/35/35/35. Original26 wrapper and generic226 are excluded. Actual221 execution is baseline authority, not227 activation. Root must supply a genuine current227 control review, fresh actual797 task/fence/expiry/grant/dedup/activation and operative ledger including all later actual charges. No provider compile/replay, source edits, probe or ref action.";
 template.selected_supplier221={module:"OneEightLow111FifteenSixReduction",admission:baselineAuthority.actual_admission,receipt:baselineAuthority.actual_public_receipt,original_object:clone(closed.objects.at(-1).expected_object),transport:clone(closed.objects.at(-1).provenance.transport),parts:9,provider_compile_replay_allowed:false};
 template.current_identity_continuity=clone(continuity);
 template.actual221_execution_baseline=clone(baselineAuthority);template.reused_genuine_source_peer=clone(sourcePeer);
 template.approved_public_evidence_helper.current_reuse={baseline_runner:baselineAuthority.runner,baseline_descriptor:baselineAuthority.descriptor,genuine_current_baseline_peer:baselineAuthority.genuine_control_peer,actual_baseline_admission:baselineAuthority.actual_admission,actual_baseline_receipt:baselineAuthority.actual_public_receipt,helper_definition_unchanged:true,post_finalize_call_unchanged:true,current227_control_review:null};
 files["ACTIVATION.TEMPLATE.json"]=json(template);
 const input=clone(JSON.parse(baseline["INPUT_BINDINGS.json"]));
 input.schema="p196-positive-maxima227-input-bindings-v1";
 input.status="DISABLED_SOURCE_AND_ACCEPTED_PROVIDER_COMPLETE_PENDING_CURRENT_CONTROL_REVIEW";
 input.proposed_root=scope.root;input.proposed_workflow=scope.workflow_path;
 input.native_result_schema=scope.schema;
 input.artifact_name_pattern="p196-fifteen-six-positive-maxima-core-native-"+"$"+"{{ github.run_id }}-"+"$"+"{{ github.run_attempt }}";
 const paths={runner:"HOSTED_RUNNER.py",workflow:"HOSTED_WORKFLOW.yml.txt",activation_template:"ACTIVATION.TEMPLATE.json",
 source:"source/OneEightLow111FifteenSixPositiveMaxima.lean.txt",full_literal_audit:"source/OneEightLow111FifteenSixPositiveMaximaAudit.lean.txt",
 genuine_source_peer:"reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json",source_peer_descriptor:"reference/source_peer/PEER_COMPLETE.json",source_peer_readback:"reference/source_peer/PEER_READBACK.json",source_handoff:"reference/source_author/SOURCE_HANDOFF.json",source_readback:"reference/source_author/SOURCE_READBACK.json",
 identity51:"ACCEPTED_OBJECT_IDENTITIES_51.json",closed35:"CLOSED_ACCEPTED_OBJECT_MANIFEST.json",closure_graph:"SOURCE_IMPORT_CLOSURE.json",standard_library:"STANDARD_LIBRARY_PINS.json",
 actual221_admission:"reference/actual221/ROOT_COMPONENT_ADMISSION.json",actual221_opaque_public_receipt:"reference/actual221/LEAN_VERIFICATION.redacted.json",actual221_object_transport:"reference/actual221/OBJECT_TRANSPORT.json",provider_source221:"reference/actual221/OneEightLow111FifteenSixReduction.lean.txt",
 baseline221_current_control_peer:"reference/baseline221/INDEPENDENT_CURRENT_CONTROL_REVIEW.json",baseline221_control_peer_descriptor:"reference/baseline221/CONTROL_PEER_COMPLETE.json",preserved_history:"PRESERVED_HISTORY.json",preparation_accounting:"CURRENT_ACCOUNTING_OBSERVATION.json",current_identity:"CURRENT_IDENTITY_CONTINUITY.json"};
 input.pin_paths=paths;input.pins=Object.fromEntries(Object.entries(paths).map(([k,p])=>[k,fingerprint(files[p])]));
 input.ordered_targets=[clone(target)];
 input.source_scope={generic_only:true,public_arities:[18],full_literal_arities:[18],literal_declarations:1,source_checks:1,source_axiom_queries:1,audit_checks:1,audit_axiom_queries:1,ordered_outputs:4,wrapper26_selected:false,source_edited:false};
 input.provider_selection={selected:clone(providers.selected),direct_imports:clone(target.source_imports),recorded_identity_count:51,minimal:true,original_provider_count:33,admitted208:1,admitted221:1,total_object_bytes:78043736,encoded_parts:62,encoded_total_bytes:closed.objects.reduce((n,r)=>n+r.parts.reduce((s,p)=>s+p.bytes,0),0),all34_inherited_carrier_rows_unchanged:true,all50_historical_identity_rows_unchanged:true,excluded_historical_modules:clone(graph.excluded_historical_modules),unresolved:[],current_physical_presence_claimed:false,current_provider_decode_or_materialization:false,provider_compile_replay_allowed:false,Std_from_unchanged_runtime:true};
 input.count_joins=clone(providers.counts);input.reused_control_baseline=clone(baselineAuthority);input.reused_source_peer=clone(sourcePeer);
 input.approved_public_evidence_helper=clone(template.approved_public_evidence_helper);
 input.accounting={latest_observed_known_lower_bound:"5473.0021431139926",fresh_activation_known_lower_bound:null,exact_total:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED",historical_events_retained:true,all_closed_charges_once:true,pending223:clone(observation.pending223),original153_unchanged:true,extra_helper_elapsed_zero_claimed:false};
 input.current_identity=clone(continuity);
 input.qualification="Disabled sole227 source/DATA adapter from actually executed221. Unchanged generic18 and complete literal18,2 source and2 audit outputs. Exact accepted35-provider source closure,62 parts,78043736 bytes;51 historical identities. No wrapper26, generic226, provider rebuild/replay, source proof re-review, old suite, native/helper/controller invocation, probe, activation or ref action. Complete actual221 public receipt remains opaque and byte-exact.";
 files["INPUT_BINDINGS.json"]=json(input);
 files["CURRENT_SOURCE_CUSTODY.json"]=json({schema:"p196-native227-reviewed-source-custody-v1",source:input.pins.source,audit:input.pins.full_literal_audit,source_author_handoff:input.pins.source_handoff,source_readback:input.pins.source_readback,genuine_peer:clone(sourcePeer),source_only:true,branch_publication_claim:null,current_native_admission:false});
 files["QUERY_INVENTORY.json"]=json({schema:"p196-positive-maxima227-complete-query-inventory-v1",target:target.module,source_commands:clone(target.source_commands),source_queries:clone(target.source_queries),audit_commands:clone(target.audit_commands),audit_queries:clone(target.audit_queries),source_outputs:2,audit_outputs:2,total_outputs:4,literal_declarations:1,public_arities:[18],full_literal_arities:[18],wrapper26_excluded:true,source_and_audit_unchanged:true});
 files["COUNT_JOIN_EVIDENCE.json"]=json({schema:"p196-positive-maxima227-six-count-joins-v1",...clone(providers.counts),source_direct_imports:clone(target.source_imports),all50_historical_rows_unchanged:true,all34_inherited_carriers_unchanged:true,actual221_original_object_parts:9,all_parts:62,physical_total_bytes:78043736,current_cache_claim:false,scope_qualification:"Historical51 identities are a ledger; the exact native restoration selection is35. Every operative selected/carrier/restored/finalized/authority count is35."});
 return {files,template,input,history,observation,continuity};
}