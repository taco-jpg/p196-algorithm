function reviewCore97(input,H){
 const checks=[],failures=[];const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const check=(id,pass,detail)=>{const r={id,pass:!!pass};if(detail!==undefined)r.detail=detail;checks.push(r);if(!pass)failures.push(r);};
 const {current,baseline,inverse,api,manifest,contract,additional,docs,constants:C}=input;
 let forward=baseline.text;for(let i=0;i<inverse.operations.length;i++){const o=inverse.operations[i];check("inverse.forward_unique."+i,forward.split(o.before).length===2,o.label);forward=forward.replace(o.before,o.after);}
 check("inverse.whole_forward",forward===current.text);
 let backward=current.text;for(let i=inverse.operations.length-1;i>=0;i--){const o=inverse.operations[i];check("inverse.backward_unique."+i,backward.split(o.after).length===2,o.label);backward=backward.replace(o.after,o.before);}
 check("inverse.whole_backward",backward===baseline.text);
 check("inverse.current_pin",eq(H.pin(current.text),inverse.current));check("inverse.baseline_pin",eq(H.pin(baseline.text),inverse.baseline));
 check("api.whole_current",api.header.complete_source+api.definitions.map(d=>d.complete_source).join("")+api.tail.complete_source===current.text);
 const baselineBlocks=api.definitions.filter(d=>d.baseline_complete_source!==null&&d.baseline_complete_source!==undefined);
 check("api.whole_baseline",api.header.baseline_complete_source+baselineBlocks.map(d=>d.baseline_complete_source).join("")+api.tail.baseline_complete_source===baseline.text);
 for(const where of ["header","tail"]){check("api."+where+".pin",eq(H.pin(api[where].complete_source),api[where].pin));check("api."+where+".baseline_pin",eq(H.pin(api[where].baseline_complete_source),api[where].baseline_pin));}
 const blocks=Object.fromEntries(api.definitions.map(d=>[d.name,d.complete_source]));
 let unchanged=0,changed=0,added=0;
 for(const d of api.definitions){
   check("api."+d.name+".source_pin",eq(H.pin(d.complete_source),d.source_pin));
   check("api."+d.name+".signature",d.complete_source.startsWith(d.signature+"\n"));
   if(d.baseline_complete_source!==null&&d.baseline_complete_source!==undefined){
     check("api."+d.name+".baseline_pin",eq(H.pin(d.baseline_complete_source),d.baseline_pin));
     const same=d.complete_source===d.baseline_complete_source;check("api."+d.name+".status",d.byte_identical_to_baseline===same);if(same)unchanged++;else changed++;
   }else added++;
 }
 check("api.block_counts",api.definitions.length===38&&unchanged===32&&changed===4&&added===2,{unchanged,changed,added});
 const subjectMatches=[...api.header.complete_source.matchAll(/^\s+\("([^"]+)", "([0-9a-f]{40})"\),$/gm)].map(m=>[m[1],m[2]]);
 check("subjects.exact",eq(subjectMatches,manifest.subjects.map(s=>[s.module,s.source.git_blob]))&&eq(manifest.subjects,contract.subjects));
 check("subjects.exact_prints",manifest.subjects.reduce((n,s)=>n+s.axiom_commands.length,0)===4&&manifest.subjects.every(s=>s.status==="NOT_INVOKED"&&s.prior_status==="NOT_INVOKED"));
 const fieldMap={LATE_METADATA_BINDINGS:"late_metadata_bindings",LATE_ORIGINAL_VERIFICATION:"prior_late_verification",RECENT_ORIGINALS_API:"recent_originals_api",RECENT_METADATA_BINDINGS:"recent_metadata_bindings",SELECTED_RECENT_MODULES:"selected_recent_modules",FORWARD_PROVENANCE_BINDING:"forward_official_provenance_binding",FORWARD_PROVENANCE_REVIEW:"forward_official_provenance_review",HISTORICAL_FORWARD_ROW:"historical_forward_original_row",EXPECTED_ORIGINAL_ROWS:"original_objects",CORE97_ADDITIONAL_ORIGINALS_API:"additional_originals_api",CORE97_ADDITIONAL_METADATA_BINDINGS:"additional_metadata_bindings",CORE97_ADDITIONAL_MODULES:"selected_additional_modules",CORE97_ADDITIONAL_ROWS:"additional_originals",CORE97_CURRENT_RECENT_SELECTION:"current_recent_selection"};
 for(const [name,field]of Object.entries(fieldMap))check("caller.constant."+name,eq(C[name],manifest[field]),field);
 for(const field of ["scope","subjects","imports","dependency_order","original_order","foundation_bundle","original_objects","limits","additional_originals_api","additional_metadata_bindings","selected_additional_modules","additional_originals","prior_additional_verifications","current_recent_selection","branch","workflow","owned_prefix"])check("caller.contract."+field,eq(manifest[field],contract[field]));
 check("scope.fixed38",manifest.required_synthetic_cases===38&&contract.required_synthetic_cases===38);
 const originals=new Map(manifest.original_objects.map(r=>[r.module,r])),foundation=manifest.foundation_bundle.selected;
 check("scope.exact45",originals.size===8&&foundation.length===37&&new Set([...originals.keys(),...foundation.map(r=>r.module)]).size===45);
 check("scope.subject_disjoint",manifest.subjects.every(s=>!originals.has(s.module)&&!foundation.some(r=>r.module===s.module)));
 check("constants.Late_exact",eq(C.LATE_ORIGINAL_ROW,originals.get("P196.W20ScalarT240.LatePrefixTransport")));
 check("constants.legacy_exact",C.LEGACY_QUALIFIED_ROWS.length===2&&C.LEGACY_QUALIFIED_ROWS.every(r=>eq(r,originals.get(r.module))));
 check("additional.pin",eq(H.pin(additional.text),manifest.additional_originals_api));
 const A=additional.value;
 check("additional.all_manifest_fields",eq(A.selected_modules,manifest.selected_additional_modules)&&eq(A.original_objects,manifest.additional_originals)&&eq(A.metadata_bindings,manifest.additional_metadata_bindings)&&eq(A.batches,manifest.prior_additional_verifications));
 check("additional.counts",eq(A.counts,{batches:2,complete_historical_subjects:15,complete_historical_invocations:8,successful_originals:6,failed_originals:2,blocked_originals:7,selected_originals:2,selected_printed_axioms:10,metadata_files:12}));
 check("additional.raw_pending",A.raw_verification_completed===false&&A.raw_before_install_mandatory===true&&A.new_original_requests===0&&A.payload_actions===0&&A.old_source_compiles===0&&A.old_proof_replays===0&&A.canonical_acceptance===false&&A.ledger_adoption===false);
 for(const [filename,pin] of Object.entries(A.metadata_bindings))check("document."+filename,eq(H.pin(docs[filename].text),pin));
 for(const [key,batch] of Object.entries(A.batches)){
   const get=file=>docs[file].value,r=get(batch.result_file),auth=get(batch.authentication_file),loc=get(batch.object_inventory_file),review=get(batch.root_release_file),pub=get(batch.custody.publication_file),ex=C.CORE97_ADDITIONAL_BATCHES[key],custody=batch.custody;
   check(key+".header",eq(batch.original_identity,ex.identity)&&eq(batch.selected_modules,ex.selected_modules)&&eq(batch.counts,ex.counts)&&r.schema===batch.result_schema&&r.schema===ex.result_schema&&r.status===batch.result_status&&r.status==="SUBJECT_FAILURES_PRESERVED");
   check(key+".complete_result",eq(r.subjects,batch.original_subjects)&&eq(r.toolchain,batch.original_toolchain)&&eq(r.activation,batch.original_activation));
   const ident=batch.original_identity,counts=batch.counts;
   check(key+".activation",r.activation.commit===ident.head_sha&&r.activation.run_id===String(ident.run_id)&&r.activation.run_attempt===1&&r.activation.ready_only_inverse===true&&r.activation.workflow_hash_only_inverse===true);
   check(key+".counts",r.official_subjects===counts.subjects&&r.native_invocations===counts.invocations&&r.restored_original_count===counts.restored_originals);
   const full=new Map(r.subjects.map(s=>[s.module,s])),pass=r.subjects.filter(s=>s.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"),failed=r.subjects.filter(s=>s.status==="OFFICIAL_COMPILE_FAILED"),blocked=r.subjects.filter(s=>s.status==="BLOCKED_BY_FAILED_SUBJECT");
   check(key+".all_outcomes",full.size===r.subjects.length&&pass.length===counts.pass&&failed.length===counts.failed&&blocked.length===counts.blocked&&r.subjects.filter(s=>"execution"in s).length===counts.invocations&&pass.reduce((n,s)=>n+s.axioms.length,0)===counts.accepted_prints&&eq(r.successful_subjects,pass.map(s=>s.module).sort()));
   for(const s of failed)check(key+".failed."+s.module,!!s.execution&&(s.execution.returncode!==0||s.execution.termination!==null)&&!("object"in s)&&!("axioms"in s));
   for(const s of blocked)check(key+".blocked."+s.module,!("execution"in s)&&!("object"in s)&&!("axioms"in s));
   check(key+".custody_release",review.candidate===custody.commit&&review.tree===custody.tree&&review.sole_parent===custody.sole_parent&&review.reference===custody.reference&&eq(review.authentication,A.metadata_bindings[batch.authentication_file])&&review.canonical_acceptance===false&&review.ledger_adoption===false);
   const tc=r.toolchain;
   check(key+".producer",tc.asset_id===250981932&&tc.bytes===343842845&&tc.observed_archive_sha256==="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"&&tc.version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n"&&tc.version_process.returncode===0&&tc.version_process.termination===null&&tc.decompression.returncode===0&&tc.decompression.termination===null);
   const authRows=key==="guard4"?auth.successful_subjects:auth.success,authMap=new Map(authRows.map(s=>[s.module,s])),locMap=new Map(loc.objects.map(s=>[s.module,s]));
   check(key+".auth_inventory",authMap.size===authRows.length&&authMap.size===pass.length&&locMap.size===loc.objects.length&&locMap.size===pass.length&&pass.every(s=>authMap.has(s.module)&&locMap.has(s.module)));
   if(key==="guard4"){
     const h=get(custody.handoff_file),read=get(custody.committed_readback_file);
     check(key+".auth",auth.schema==="p196.guard4.original_authentication.v1"&&auth.status==="AUTHENTICATED_ORIGINAL_3_PASS_1_FAIL_COMPRESSED_CUSTODY_RAW_PENDING"&&auth.checks_total===234&&auth.checks_passed===234&&auth.checks.length===234&&auth.checks.every(x=>x.pass===true)&&auth.failures.length===0&&eq(auth.complete_subject_records,r.subjects)&&eq(auth.result,A.metadata_bindings[batch.result_file]));
     check(key+".intake_counters",auth.original_identity.original_log_requests===0&&auth.original_identity.parser_invocations===0&&auth.original_job_log_requests===1&&auth.parser_factory_invocations===1);
     check(key+".handoff",h.candidate===custody.commit&&h.tree===custody.tree&&h.sole_parent===custody.sole_parent&&h.proposed_ref===custody.reference&&eq(h.authentication,A.metadata_bindings[batch.authentication_file])&&eq(h.result,A.metadata_bindings[batch.result_file])&&eq(h.object_locators,A.metadata_bindings[batch.object_inventory_file])&&eq(h.readback,A.metadata_bindings[custody.committed_readback_file])&&eq(h.source_outcomes,{pass:3,failed:1,blocked:0})&&h.successful_prints===14);
     check(key+".readbacks",read.status==="EXACT_43_ADDITIONS_ALL_40_TEXT_AND_3_COMPRESSED_BINARY_READBACKS_PASS"&&read.commit.sha===custody.commit&&read.commit.tree.sha===custody.tree&&eq(read.commit.parents.map(p=>p.sha),[custody.sole_parent])&&read.readbacks.length===43&&new Set(read.readbacks.map(r=>r.path)).size===43&&read.readbacks.filter(r=>r.encoding==="base64").length===3&&read.readbacks.every(r=>r.commit===custody.commit&&r.status===(r.encoding==="base64"?"REMOTE_COMMITTED_FULL_BINARY_READBACK":"REMOTE_COMMITTED_FULL_TEXT_READBACK")));
     check(key+".publication",pub.status==="PUBLISHED_EXACT_REVIEWED_EVIDENCE_REFERENCE"&&pub.candidate===custody.commit&&pub.tree===custody.tree&&pub.sole_parent===custody.sole_parent&&pub.reference===custody.reference&&pub.postread.object.sha===custody.commit&&eq(pub.root_release,A.metadata_bindings[batch.root_release_file]));
     check(key+".snapshot",eq(pub.identity_snapshot_clarification,h.identity_snapshot_clarification)&&eq(pub.identity_snapshot_clarification,read.identity_snapshot_clarification)&&pub.identity_snapshot_clarification.stage==="PRE_ORIGINAL_LOG_REQUEST_IDENTITY_SNAPSHOT");
     check(key+".no_raw_adoption",auth.raw_gzip_decodes===0&&auth.object_installations===0&&auth.raw_identity_verified===false&&read.raw_gzip_decodes===0&&read.object_installations===0&&read.raw_identity_verified===false&&pub.raw_gzip_decodes===0&&pub.installation===false&&pub.raw_identity_verified===false&&pub.raw_before_install_mandatory===true);
   }else{
     check(key+".auth",auth.schema==="p196-small11-original-authentication-checks-v1"&&auth.passed===280&&auth.checks.length===280&&auth.failed.length===0&&auth.checks.every(x=>x.pass===true)&&eq(auth.inputs.result,A.metadata_bindings[batch.result_file])&&auth.qualification.official_lean_producer_authenticated===true&&auth.qualification.current_forward_official_same_object_binding_preserved===true&&auth.payload_decode_performed===false&&auth.raw_object_decode_performed===false);
     check(key+".failed_blocked_exact",eq(auth.failed_subjects,failed)&&eq(auth.blocked_subjects,blocked));
     check(key+".release",review.status==="RELEASED_EXACT_CUSTODY_REFERENCE_AFTER_FRESH_GUARDS"&&eq(review.object_locators,A.metadata_bindings[batch.object_inventory_file])&&review.native_invocations_authorized_here===0);
     check(key+".publication",pub.status==="EXISTING_PUBLISHED_REF_EXACT_METADATA_OBSERVATION"&&pub.commit===custody.commit&&pub.tree===custody.tree&&pub.sole_parent===custody.sole_parent&&pub.reference===custody.reference&&pub.observed_ref.object.sha===custody.commit&&eq(pub.root_release,A.metadata_bindings[batch.root_release_file])&&loc.commit===custody.commit&&loc.tree===custody.tree&&loc.sole_parent===custody.sole_parent);
   }
   for(const s of pass){
     const record=authMap.get(s.module),locator=locMap.get(s.module),p=s.execution;
     check(key+".passed_source."+s.module,s.source_changed===false&&s.source_git_blob===s.source.git_blob&&eq(s.object,s.retained_original_object)&&p.returncode===0&&p.termination===null&&p.wall_limit_seconds===1200&&p.address_space_limit_bytes===6442450944&&p.elapsed_seconds>=0&&p.elapsed_seconds<=1200&&p.peak_rss_kib>0&&p.command.length===5&&eq(p.command.slice(1,3),["-j1","-o"])&&p.command[0]===tc.version_process.command[0]&&p.command.at(-1)===s.module.replaceAll(".","/")+".lean");
     check(key+".passed_cross_bindings."+s.module,eq(record.source,locator.source)&&eq(record.source,s.source)&&eq(record.object,key==="guard4"?locator.raw_object:locator.object)&&eq(record.object,s.object)&&eq(record.execution,locator.original_execution)&&eq(record.execution,p)&&eq(record.printed_axioms,locator.printed_axioms)&&eq(record.printed_axioms,s.axioms)&&locator.qualification==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&record.canonical_acceptance===false&&locator.canonical_acceptance===false);
     check(key+".axioms."+s.module,new Set(s.axioms.map(a=>a.declaration)).size===s.axioms.length&&s.axioms.every(a=>a.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
     if(batch.selected_modules.includes(s.module)){
       const row=originals.get(s.module),pin=key==="guard4"?locator.compressed:locator.transport.pin,path=key==="guard4"?locator.compressed_path:locator.transport.retained_path;
       check(key+".selected_row."+s.module,eq(row.source,s.source)&&eq(row.object,s.object)&&eq(row.original_execution,p)&&eq(row.printed_axioms,s.axioms)&&row.qualification==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&row.transport.kind==="gzip"&&eq(row.transport.pin,pin)&&row.transport.retained_path===path&&row.transport.retained_commit===custody.commit);
     }
   }
 }
 const selection=C.CORE97_CURRENT_RECENT_SELECTION,history=selection.metadata_only_rows;
 check("wrapper.historical_exclusion",history.length===2&&eq(history.map(r=>r.module),selection.metadata_only_modules)&&history.every(r=>!originals.has(r.module))&&selection.metadata_only_rows_never_restored===true);
 check("wrapper.current5",selection.current_modules.length===5&&new Set(selection.current_modules).size===5&&selection.current_modules.every(m=>originals.has(m))&&selection.metadata_only_modules.every(m=>!selection.current_modules.includes(m))&&eq(C.SELECTED_RECENT_MODULES.filter(m=>!selection.metadata_only_modules.includes(m)).concat(C.CORE97_ADDITIONAL_MODULES),selection.current_modules));
 for(const n of ["authenticate_core97_additions","authenticate_core97_originals"]){
   check(n+".metadata_only",!/\b(?:git_blob|decode_object|copy_original|bounded_gzip|run_process|download_toolchain|request|urlopen|subprocess)\s*\(/.test(blocks[n]));
 }
 const main=blocks.main;
 check("main.authentication_before_payload",main.indexOf("authenticate_core97_originals")<main.indexOf("restore_foundation")&&main.indexOf("authenticate_core97_originals")<main.indexOf('for row in manifest["original_objects"]'));
 check("main.decode_before_copy",main.indexOf("original = decode_object(")<main.indexOf("copy_original(original,"));
 check("main.raw_gate_before_compile",main.indexOf("all five selected recent raw identities exact before installation")<main.indexOf("for index, subject in enumerate"));
 check("main.no_success_replay",main.includes('for index, subject in enumerate(manifest["subjects"])')&&manifest.subjects.length===2);
 check("main.generic_dependency_block",main.includes('prerequisites = subject_names.intersection(manifest["imports"][module])')&&main.includes('if not prerequisites <= passed:'));
 check("main.reject_failure_axioms",main.indexOf('if process["returncode"] != 0 or process["termination"] is not None:')<main.indexOf('audit = audit_axioms(')&&main.includes('row.update(status="OFFICIAL_AXIOM_OUTPUT_REJECTED"'));
 check("main.retention_finally",main.includes('finally:')&&main.includes('atomic_json(output / "RESULT.json", result)')&&main.includes('P196_REMAINING97_CORE_TWO_SOURCE_RESULT_BASE64='));
 check("restore.exact37",blocks.restore_foundation.includes('inventory["selected_object_files"] == 37')&&blocks.restore_foundation.includes('selected_objects=37'));
 return{schema:"p196-remaining97-core-two-independent-controller-caller-field-comparison-v1",counts:{checks:checks.length,failures:failures.length,complete_current_blocks:38,unchanged_blocks:unchanged,changed_old_blocks:changed,added_authenticators:added,whole_inverse_regions:inverse.operations.length,metadata_files:Object.keys(docs).length,subjects:2,originals:45,foundation:37,other:8,imports:47,prints:4,fixtures_pending:38},checks,failures,source_status:"NOT_INVOKED",review_scope:"Static exact source/API/inverse and immutable metadata caller-field checks only. No Python AST, fixture, controller, payload, original endpoint or native invocation."};
}
