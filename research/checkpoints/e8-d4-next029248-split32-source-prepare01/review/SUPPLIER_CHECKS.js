
function auditPreparation(inputs) {
 const {cfg,baselineOuter,outer,baselineStatic,manifest,baselineProof,proof,packet,contract,peer,peerChecks,whole,prior,dependencies,actualMap,driver,oldDriver,derived,workflow,oldWorkflow,bundleAssets,sparsePaths,expectedCounts,bodies}=inputs;
 const checks=[],canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const check=(name,ok,actual=null)=>{checks.push({name,status:ok?"PASS":"FAIL",actual});if(!ok)throw Error("Supplier check: "+name+" :: "+JSON.stringify(actual));};
 const same=(name,a,b)=>check(name,eq(a,b),a===null||["string","number","boolean"].includes(typeof a)?a:null);
 const zero=(name,v)=>check(name,typeof v==="number"&&Number.isInteger(v)&&v===0,{type:typeof v,value:v});
 const st=outer.staging, pin=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
 same("root peer schema",peer.schema,"e8-next4096-independent-source-api-review-v1");
 same("root peer status",peer.status,"INDEPENDENT_SOURCE_API_REVIEW_PASS_UNCOMPILED");
 same("genuine reviewer",peer.reviewer,"/root");
 same("peer candidate",peer.candidate,st.repair_candidate);
 same("peer source packet",peer.source_packet,pin(st.source_packet));
 const scope={start:29248,end_exclusive:33344,unique_indices:4096,original128_sources:32,new32_children:128,new128_facades:32,modules:160,endpoints:160,private_decisions:128,typed_joins:96,external_imports:203,actual_input_pairs:646};
 same("peer exact scope",peer.scope,scope);same("packet exact scope",packet.scope,scope);same("contract exact scope",contract.scope,scope);
 same("source file count",st.source_files.length,160);same("source byte count",st.source_files.reduce((n,x)=>n+x.bytes,0),214752);
 const peerKeys=["module","path","git_blob","sha256","bytes","range","endpoint"];
 same("peer minimal source projection",peer.source_files,st.source_files.map(x=>Object.fromEntries(peerKeys.map(k=>[k,x[k]]))));
 same("peer complete source findings",peer.source_checks,{all217_full_Git_payloads_exact:true,source_bytes:214752,closed_witness_unchanged:true,no_sorry_admit_native_decide_new_axioms:true,all192_derivations_forward_and_reverse_exact:true,child_inverse_groups:384,facade_inverse_groups:224,original128_inverse_groups:128,typed_joins:96,same_cohort_imports:128,original128_public_types_preserved:true});
 same("peer complete dependency findings",peer.dependencies,{descriptor:pin(st.original203_binding),actual_input_pairs:646,complete_original_records:203,all_fields_and_provenance_exact:true,recursive_closure_exact:true,no_new_canonical_map:true,no_accepted_targets_scheduled:true});
 same("peer current coverage",peer.coverage,{interval:[29248,33344],unique_indices:4096,disjoint_from_current_accepted:{publication:st.preceding20_acceptance.publication,root:pin(st.preceding20_acceptance),modules:175,covered:48704,union:[[0,29248],[101440,114752],[199744,205888]]}});
 same("peer checks pin",peer.checks,pin(st.source_peer_checks));same("peer check count",peer.check_count,4692);
 same("peer overlay pin",peer.whole_tree,pin(st.source_peer_whole_tree));same("peer overlay check count",peer.whole_tree_checks,871);
 for(const k of ["new_proof_acceptance","source_predicate_evaluations","compiler_invocations","original_log_or_archive_reads","ref_writes"])zero("peer "+k,peer[k]);
 same("peer undecided",peer.P196_status,"UNDECIDED");
 same("peer checks schema",peerChecks.schema,"e8-next4096-independent-source-api-checks-v1");same("peer checks status",peerChecks.status,"ALL_PASS");same("complete peer checks length",peerChecks.checks.length,4692);check("all complete independent checks actual boolean ok",peerChecks.checks.every(x=>x.ok===true));
 same("overlay status",whole.status,"FULL_EXPECTED_OVERLAY_AND_UNCHANGED_PARENT");same("overlay candidate",whole.candidate_tree,st.repair_candidate.tree);same("overlay parent",whole.parent_tree,packet.parent.tree);same("overlay file count",whole.files,218);same("overlay check length",whole.checks.length,871);check("all overlay ok",whole.checks.every(x=>x.ok===true));
 same("preceding20 schema",prior.schema,"e8-d4-next028736-original-root-acceptance-v1");same("preceding20 actual accepted status",prior.status,"LEAN_ACCEPTED_20_MODULES_20_ENDPOINTS_512_UNIQUE_INDICES");
 same("preceding module count",prior.new_modules,20);same("preceding endpoint count",prior.new_endpoints,20);same("preceding index count",prior.new_unique_indices,512);same("preceding exact interval",prior.source_index_interval,[28736,29248]);
 same("current accepted totals",prior.accepted_D4_after,{modules:175,endpoints:175,covered:48704,total:237443,remaining:188739,coverage:[[0,29248],[101440,114752],[199744,205888]]});
 same("preceding no intake invented",prior.canonical_intake_created,false);for(const k of ["strict_Lean4_build","official_same_object_replay","imported_endpoint_axiom_audit","source_statement_review","all60_original_actions_pass","original_source_and_objects_unchanged"])same("preceding original "+k,prior.verification[k],true);
 zero("preceding root no compilation",prior.verification.new_root_compilation_or_replay);
 same("actual source packet schema",packet.schema,"e8-d4-next029248-split32-source-packet-v1");same("actual source packet frozen status",packet.status,"SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW");
 same("packet source count",packet.source_count,160);same("packet source bytes",packet.source_bytes,214752);same("packet source files",packet.source_files,st.source_files);
 zero("packet integer accepted proofs repeated",packet.accepted_proofs_repeated);zero("packet integer predicate evaluations",packet.source_predicate_evaluations);same("packet h4 false",packet.complete_h4,false);
 for(const k of ["source_preparation","native_run","new_objects","new_acceptance"])same("packet future null "+k,packet[k],null);
 same("contract schema",contract.schema,"e8-d4-next029248-split32-source-contract-v1");same("contract status",contract.status,"SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_NATIVE_FREEZE");
 same("contract target order",contract.source_order,proof.target_order);same("contract source bindings",contract.source_bindings,st.source_files);
 same("contract actual original646",contract.actual_input,{...outer.accepted_input,publication:st.actual_input_publication});
 same("contract exact203",contract.required_external_records,203);same("contract descriptor",contract.dependency_descriptor,pin(st.original203_binding));same("contract accepted template",contract.accepted_template_root,packet.accepted_root);
 for(const k of ["universal_hI_required","sourceCheck4_unchanged","original128_interfaces_unchanged","accepted155_not_scheduled","preceding20_attempted_not_scheduled","original257_snapshot_preserved","prior4_now_accepted_not_scheduled","selected32_original128_replaced_by_exact128plus32_derivatives","other217_not_scheduled","excluded1024_not_scheduled"])same("actual contract bool "+k,contract[k],true);
 same("all160 exact future guards",contract.required_future_guards,[
 "Restore the exact original646 source and object records under their original provenance.",
 "Require all160 new target paths absent in the restored original646 workspace; source915f absence was not independently inspected here.",
 "Create128 new32 children and32 original-name128 typed facades in that restored workspace. Their32 original unaccepted128 proof bodies remain immutable history; no accepted or existing source file may be overwritten.",
 "Reject any different or extra target, dependency, interval, public parameter, source body, or accepted-target replay.",
 "Use exact closed independent source/API peer; do not treat author static checks as compiler acceptance."]);
 for(const k of ["source_preparation","source_freeze","native_controls","native_run","objects","receipt","canonical_map","independent_peer","mathematical_acceptance"])same("contract history null "+k,contract[k],null);
 for(const k of ["full_h4","physical_return_exclusion"])same("contract false "+k,contract[k],false);same("contract P196",contract.P196_status,"UNDECIDED");
 check("legacy all20 key not consumed by runtime guards",!derived.functions.validate_split32_plan.includes("required_for_all20"));same("unobserved original915f absence remains explicit",packet.source_absence_guard.original915f_independently_observed,false);
 same("dependency schema",dependencies.schema,"e8-d4-next029248-split32-dependencies-v1");same("dependency source status",dependencies.status,"SOURCE_ONLY_UNCOMPILED");
 same("dependency actual original646",dependencies.actual_input,{...outer.accepted_input,publication:st.actual_input_publication});
 same("dependency count",dependencies.external_import_count,203);same("complete records length",Object.keys(dependencies.exact_accepted_records).length,203);
 same("dependency sorted names",dependencies.required_accepted_modules,st.required_project_dependency_names);same("dependency target order",dependencies.target_order,proof.target_order);
 same("dependency targets",dependencies.targets,proof.target_order.map(n=>proof.modules[n]));same("dependency internal edges",dependencies.same_cohort_edges,st.same_cohort_edges);
 same("dependency no post646 imports",dependencies.accepted_post646_prefix_imports,[]);
 same("all complete original records preserved",dependencies.all_203_complete_records_reused_unchanged,true);
 same("dependency no invented651666676",dependencies.actual651_or666_or676_created,false);same("dependency no canonical map",dependencies.canonical_input_created,false);
 for(const k of ["new_cached_map","new_source_freeze","new_objects"])same("dependency pending "+k,dependencies[k],null);
 same("actual646 count",Object.keys(actualMap).length,646);
 for(const [name,row] of Object.entries(dependencies.exact_accepted_records))same("complete actual646 record:"+name,actualMap[name],row);
 same("full dependency name set",Object.keys(dependencies.exact_accepted_records).sort(),dependencies.required_accepted_modules);
 const seen=new Set(),active=new Set(),external=new Set(),edges=[],priorNames=new Set();
 function visit(n){check("recursive dependency acyclic:"+n,!active.has(n)&&Object.hasOwn(actualMap,n));if(seen.has(n))return;active.add(n);for(const child of actualMap[n].imports)if(child.startsWith("P196."))visit(child);active.delete(n);seen.add(n);}
 for(const name of proof.target_order) {
  check("new target absent from actual646:"+name,!Object.hasOwn(actualMap,name));
  const row=proof.modules[name],sf=st.source_files.find(x=>x.module===name),body=bodies[sf.git_blob];
  check("complete target body retained:"+name,typeof body==="string");
  same("exact target source digest:"+name,body===undefined?null:pinText(body),{git_blob:sf.git_blob,sha256:row.sha256,bytes:row.bytes});
  same("target imports:"+name,[...body.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),row.imports);
  same("target options:"+name,[...body.matchAll(/^set_option .+$/gm)].map(x=>x[0]),row.options);
  same("target namespace:"+name,[...body.matchAll(/^namespace (\S+)$/gm)].map(x=>x[1]),[name.replace(/^P196\./,"")]);
  same("sole target print:"+name,[...body.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].includes(".")?x[1]:name.replace(/^P196\./,"")+"."+x[1]),row.endpoints);
  check("no new unaccepted external proof tokens:"+name,!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(body));
  check("no duplicate imports:"+name,new Set(row.imports).size===row.imports.length);
  for(const child of row.imports)if(Object.hasOwn(proof.modules,child)){check("earlier same cohort:"+name+"<-"+child,priorNames.has(child));edges.push({predecessor:child,dependent:name});}else{check("accepted external:"+child,child.startsWith("P196.")&&Object.hasOwn(actualMap,child));external.add(child);visit(child);}
  priorNames.add(name);
 }
 same("complete internal edges128",edges,st.same_cohort_edges);same("internal edge count",edges.length,128);
 same("recursive exact203",Array.from(seen).sort(),dependencies.required_accepted_modules);same("external direct imports",Array.from(external).sort(),dependencies.external_direct_imports.slice().sort());
 same("34 unchanged driver functions",derived.unchanged_functions.length,34);same("seven fixed changed driver functions",derived.changed_functions,["common","validate_static","build_actual_specification","validate_split32_plan","prepare","checked_staging","freeze"]);
 for(const k of ["repository","binding_status","helpers","artifacts","source","original_intake","accepted_input","limits"])same("unchanged outer "+k,outer[k],baselineOuter[k]);
 same("new outer schema",outer.schema,"e8-d4-next029248-split32-hosted-source-prepare-plan-v1");same("fresh branch",outer.branch,cfg.branch);same("fresh workflow",outer.workflow_path,cfg.workflow);
 same("runner path",outer.runner.path,cfg.control_prefix+"/hosted_next029248_split32_prepare.py");same("runner bytes",outer.runner.bytes,pinText(driver).bytes);same("runner SHA",outer.runner.sha256,pinText(driver).sha256);
 same("static fixed schema",manifest.schema,"e8-d4-next029248-split32-hosted-static-input-files-v1");same("static source-only status",manifest.status,"EXACT_PINNED_SOURCE_INPUTS_NOT_INVOKED");zero("static helper invocations",manifest.helper_invocations);zero("static proof invocations",manifest.proof_invocations);
 same("static checkpoint",manifest.input_checkpoint_prefix,cfg.checkpoint);same("static bundle count",manifest.bundle_file_count,384);same("bundle row count",manifest.bundle_files.length,384);
 same("maintenance4 exact",manifest.maintenance_files,baselineStatic.maintenance_files);same("bundle actual byte sum",manifest.bundle_bytes,manifest.bundle_files.reduce((n,x)=>n+x.bytes,0));
 check("unchanged256MiB static limit satisfied",manifest.bundle_bytes<=256*1048576);check("unchanged4096 file limit satisfied",manifest.bundle_files.length<=4096);
 same("fresh writes count",160+1+st.evidence_copies.length+st.actual_metadata.length,387);same("new evidence223",st.evidence_copies.length,223);same("actual metadata3",st.actual_metadata.length,3);
 same("original465 evidence prefix exact",proof.evidence.slice(0,465),baselineProof.evidence.slice(0,465));
 same("new complete evidence suffix",proof.evidence.slice(465),[...st.evidence_copies,...st.actual_metadata].map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes})));same("full evidence count",proof.evidence.length,691);
 for(const k of Object.keys(baselineProof).filter(k=>!["branch","target_order","modules","target_counts","scope","evidence","d4_next028736_split32_staging"].includes(k)))same("unchanged original proof-plan field:"+k,proof[k],baselineProof[k]);
 same("exact target counts",proof.target_counts,{modules:160,restoration_modules:0,new_proof_modules:160,literal_data_modules:0,printed_endpoints:160,restored_endpoints:0,new_endpoints:160});
 same("new source stage",proof.d4_next029248_split32_staging,st.source_stage);
 check("all fresh writes unique",new Set([...proof.target_order.map(n=>proof.modules[n].path),cfg.source_plan_path,...st.evidence_copies.map(x=>x.path),...st.actual_metadata.map(x=>x.path)]).size===387);
 check("fresh-path refusal retained byte-exact",derived.functions.prepare.includes('need(all(not os.path.lexists(c["source_repo"] / relative(path)) for path, _ in prepared),\n         "Refuse any unexpected pre-existing selected source or evidence path")'));
 for(const item of manifest.bundle_files){check("static bundle path safe:"+item.path,item.path.startsWith("bundle/")&&!item.path.split("/").includes(".."));const asset=bundleAssets.find(x=>"bundle/"+x.bundle_path===item.path);check("static asset:"+item.path,!!asset);same("static pin:"+item.path,{sha256:asset.sha256,bytes:asset.bytes},{sha256:item.sha256,bytes:item.bytes});}
 same("sparse439",sparsePaths.length,439);same("sparse unique439",new Set(sparsePaths).size,439);
 const timeout=s=>[...s.matchAll(/timeout-minutes: (\d+)/g)].map(x=>Number(x[1]));same("all workflow limits unchanged",timeout(workflow),timeout(oldWorkflow));
 same("all action versions unchanged",[...workflow.matchAll(/uses: (\S+)/g)].map(x=>x[1]),[...oldWorkflow.matchAll(/uses: (\S+)/g)].map(x=>x[1]));
 check("job100 preserved",workflow.includes("timeout-minutes: 100"));check("strict existing1260s phase calls",workflow.match(/1260s python3/g)?.length===3);
 check("existing first attempt checks",workflow.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'")&&derived.functions.common.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
 check("first-attempt failure guards preserved",workflow.includes("cancel-in-progress: false")&&workflow.includes("persist-credentials: false")&&!workflow.includes("workflow_dispatch:"));
 const labels=workflow.split("\n").filter(x=>/^\s+- name: /.test(x));
 check("no unquoted colon-space step name",labels.every(x=>{const s=x.replace(/^\s+- name: /,"");return s.startsWith('"')||s.startsWith("'")||!s.includes(": ");}));
 check("preceding accepted root namespace exact in new guard",derived.functions.validate_split32_plan.includes('prior["schema"] == "e8-d4-next028736-original-root-acceptance-v1"'));
 check("strict integerzero packet guard retained",derived.functions.validate_split32_plan.includes('type(packet["accepted_proofs_repeated"]) is int and packet["accepted_proofs_repeated"] == 0'));
 same("author intended count ledger",expectedCounts,{bundle:384,evidence:223,actual_metadata:3,new_writes:387,proof_evidence:691,targets:160,endpoints:160,imports:203,pairs:646});
 return {schema:"e8-d4-next029248-preparation-supplier-source-checks-v1",status:"PASS_METADATA_AND_SOURCE_CONTROLS_ONLY_NOT_INVOKED",check_count:checks.length,checks,source_predicate_evaluations:0,compiler_invocations:0,project_helper_invocations:0,original_API_calls:0,original_log_or_archive_reads:0,opaque_body_reads:0,ref_mutations:0,limitations:["Original915f restored-path absence is enforced by unchanged runtime refusal and was not observed here.","All supplier conditions were checked against saved JSON/text only; no deployed Python, source predicate, project helper or workflow was executed.","All160 source proofs remain uncompiled and all actual freeze/native result identities remain null."]};
}
