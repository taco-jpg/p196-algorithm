function checkSmall11Metadata(d){
const V=k=>load(k).value,P=k=>load(k).pin;
const canonical=x=>JSON.stringify((function norm(y){if(Array.isArray(y))return y.map(norm);if(y&&typeof y==="object")return Object.fromEntries(Object.keys(y).sort().map(k=>[k,norm(y[k])]));return y;})(x));
const eq=(a,b)=>canonical(a)===canonical(b),records=[],C=(id,pass)=>records.push({id,pass:!!pass}),E=(id,a,b)=>C(id,eq(a,b));
const api=d.api,m=d.restoration,p=V("small11_projection"),base=V("small11_baseline"),ct=V("small11_runtime_contract"),proposal=V("small11_forward_proposal"),release=V("small11_forward_release");
for(const k of ["scope","subjects","imports","foundation_bundle","original_objects","prior_official","qualified_forward_original","prior_late_verification","late_metadata_bindings","selected_late_modules","limits","source_reviews","historical_forward_original_row","forward_official_provenance_binding","forward_official_provenance_review"])E("contract."+k,m[k],ct[k]);
for(const k of ["prior_official","limits","official_success_authentication_basis","qualified_forward_original","prior_late_verification","selected_late_modules","late_metadata_bindings","selected_official_modules"])E("baseline."+k,m[k],base[k]);
E("schema",m.schema,ct.restoration_schema);E("status",m.status,ct.restoration_status);E("fixed37",m.required_synthetic_cases,37);C("not_ready",m.ready===false);
E("base",m.source_checkpoint,ct.source_checkpoint);E("base_role",m.source_checkpoint_role,"BASE_ONLY");
for(const k of ["branch","workflow","owned_prefix"])E("route."+k,m.stage_needs[k],ct[k]);
E("batch_contract",d.batch_contracts,ct.recent_batch_contract);
E("historical_foundation",m.foundation_bundle,base.foundation_bundle);
for(const [i,row] of p.foundation_bundle.selected.entries())E("foundation.row."+i,m.foundation_bundle.selected[i],row);
for(const row of p.original_objects){const now=m.original_objects.find(r=>r.module===row.module);E(row.module+".source",now.source,row.source);E(row.module+".object",now.object,row.object);E(row.module+".whole",now,row.module.endsWith(".ActualPrefixForward")?proposal.current_official_original_row:row);}
for(const k of ["history","subjects","source_packet","source_checkpoint_provenance","qualification","execution"]){const dest={history:"complete_previous_history",subjects:"previous_subjects",source_packet:"previous_source_packet",source_checkpoint_provenance:"previous_source_checkpoint_provenance",qualification:"previous_qualification",execution:"previous_execution_metadata"}[k];E("whole_previous."+k,m.history[dest],base[k]);}
E("previous_local2_pending",m.history.previous_local2_pending_snapshot,p.local2_originals);
E("historical_forward_descriptor",m.qualified_forward_original,proposal.historical_qualification);
E("historical_forward_row",m.historical_forward_original_row,proposal.historical_original_row);
E("release.proposal",release.binding_proposal,P("small11_forward_proposal"));
E("release.source",release.exact_source,proposal.current_official_original_row.source);E("release.raw",release.exact_raw,proposal.current_official_original_row.object);E("release.gzip",release.exact_compressed,proposal.current_official_original_row.transport.pin);
C("release.status",release.status==="RELEASED_EXACT_CUSTODY_PUBLICATION_AND_IDENTICAL_OBJECT_PROVENANCE"&&release.failed===0&&release.historical_records_rewritten===false&&release.canonical_acceptance===false&&release.ledger_adoption===false);
E("forward.publication_release",V("small11_forward_publication").root_release,P("small11_forward_release"));
C("forward.original_pending_history",proposal.remaining.independent_root_binding_review==="PENDING"&&proposal.remaining.custody_reference_publication==="PENDING");
const subjects=m.subjects.map(r=>r.module),olds=[...m.foundation_bundle.selected,...m.original_objects].map(r=>r.module),all=[...subjects,...olds];
C("graph.counts",subjects.length===11&&olds.length===31&&new Set(all).size===42);
E("graph.projection",m.imports,p.imports);E("graph.external",m.external,p.external);E("build_order",m.stage_needs.compile_order,p.compile_order);
const done=new Set(),active=new Set(),order=[];
function visit(n){if(m.external.includes(n))return;if(done.has(n))return;C("graph.present."+n,Array.isArray(m.imports[n]));C("graph.acyclic."+n,!active.has(n));if(!Array.isArray(m.imports[n])||active.has(n))return;active.add(n);for(const i of m.imports[n])visit(i);active.delete(n);done.add(n);order.push(n);}
subjects.forEach(visit);E("graph.exact_reach",[...done].sort(),[...all].sort());E("graph.subject_order",order.filter(n=>subjects.includes(n)),m.stage_needs.compile_order);
let printCount=0;
for(const s of m.subjects){const old=p.subjects.find(x=>x.module===s.module);for(const k of ["source","imports","axiom_commands","source_peer","source_peer_handoff"])E(s.module+"."+k,s[k],old[k]);C(s.module+".first_invocation",s.status==="NOT_INVOKED"&&s.prior_status==="NOT_INVOKED");printCount+=s.axiom_commands.length;}
E("print_count",printCount,38);C("no_direct_context",!subjects.some(n=>n.endsWith("Fresh18Through58Context")));
C("selected_five",api.selected_modules.length===5&&new Set(api.selected_modules).size===5&&api.selected_modules.every(n=>olds.includes(n)&&!subjects.includes(n)));
E("selection_manifest",m.selected_recent_modules,api.selected_modules);E("metadata_manifest",m.recent_metadata_bindings,api.metadata_bindings);E("rows_manifest",m.recent_originals,api.original_objects);
for(const [file,key] of Object.entries(d.metadata_file_keys)){E("file."+file,api.metadata_bindings[file],P(key));C("file_readback."+file,load(key).remote_full_readback===true);C("bounded_filename."+file,/^[A-Z0-9_]+\.json$/.test(file));}
let total=0,prints=0,selectedPrints=0;
for(const [key,s] of Object.entries(d.batch_specs)){
 const b=api.batches[key],contract=ct.recent_batch_contract[key],r=V(s.result),a=V(s.auth),l=V(s.objects),pub=V(s.publication),identity=key==="forest7"?a:a.identity;
 total+=r.subjects.length;prints+=r.subjects.reduce((n,x)=>n+x.axioms.length,0);
 for(const f of ct.recent_api_required_batch_fields)C(key+".required."+f,Object.hasOwn(b,f));
 for(const f of ct.recent_api_required_custody_fields)C(key+".custody_required."+f,Object.hasOwn(b.custody,f));
 E(key+".modules",b.modules,contract.modules);E(key+".original_subjects",b.original_subjects,r.subjects);E(key+".original_toolchain",b.original_toolchain,r.toolchain);E(key+".original_run",b.original_run,l.original_run);E(key+".run_contract",b.original_run,contract.original_run);
 E(key+".result_schema",r.schema,contract.result_schema);E(key+".result_status",r.status,contract.result_status);E(key+".auth_schema",a.schema,contract.authentication_schema);E(key+".auth_status",a.status,contract.authentication_status);
 E(key+".activation",r.activation,contract.original_activation);
 C(key+".counts",r.subjects.length===contract.subject_count&&r.native_invocations===contract.subject_count&&r.official_subjects===contract.subject_count&&r.restored_original_count===contract.restored_original_count);
 C(key+".identity",identity.run_id===contract.run_id&&identity.job_id===contract.job_id&&identity.run_attempt===1&&identity.head_sha===r.activation.commit);
 C(key+".locator_identity",l.original_run.run_id===contract.run_id&&l.original_run.job_id===contract.job_id&&(l.original_run.run_attempt||l.original_run.attempt)===1&&l.original_run.head_sha===r.activation.commit);
 E(key+".locator_result",l[key==="forest7"?"original_result":"source_result"],P(s.result));E(key+".locator_auth",l[key==="forest7"?"metadata_authentication":"source_authentication"],P(s.auth));
 C(key+".no_replay",r.old_source_compiles===0&&r.old_proof_replays===0&&r.old_kernel_object_keys_recomputed===0&&r.original_actions_artifact_downloads===0&&r.canonical_acceptance===false&&r.ledger_changed===false);
 const tc=r.toolchain;
 C(key+".toolchain",tc.asset_id===250981932&&tc.bytes===343842845&&tc.observed_archive_sha256==="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"&&tc.version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n"&&tc.version_process.returncode===0&&tc.decompression.returncode===0);
 const full=r.subjects.map(x=>x.module),ar=key==="forest7"?a.successful_originals:key==="local2"?a.subjects:[a.subject];
 E(key+".all_successes",[...r.successful_subjects].sort(),[...full].sort());E(key+".all_verified",[...r.verified_original_cohort].sort(),[...full].sort());E(key+".all_auth",ar.map(x=>x.module).sort(),[...full].sort());E(key+".all_locators",l.objects.map(x=>x.module).sort(),[...full].sort());
 for(const sub of r.subjects){const id=key+"."+sub.module,rec=ar.find(x=>x.module===sub.module),loc=l.objects.find(x=>x.module===sub.module),pr=sub.execution,axioms=sub.axioms;
 C(id+".PASS",sub.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&sub.source_changed===false&&sub.source_git_blob===sub.source.git_blob);E(id+".object",sub.object,sub.retained_original_object);
 C(id+".process",pr.returncode===0&&pr.termination===null&&pr.wall_limit_seconds===1200&&pr.address_space_limit_bytes===6442450944&&pr.elapsed_seconds>=0&&pr.elapsed_seconds<=1200&&pr.peak_rss_kib>0&&pr.command[1]==="-j1"&&pr.command.at(-1)===sub.module.replaceAll(".","/")+".lean");
 C(id+".axioms",new Set(axioms.map(x=>x.declaration)).size===axioms.length&&axioms.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
 E(id+".auth_status",rec[key==="forward_official"?"current_status":"original_status"],sub.status);E(id+".prior_status",rec.prior_status,sub.prior_status);
 E(id+".auth_source",rec.source,sub.source);E(id+".auth_raw",rec[key==="forward_official"?"raw_object_declared":"raw_object"],sub.object);E(id+".auth_process",rec[key==="forward_official"?"original_execution":"execution"],pr);E(id+".auth_axioms",rec[key==="forward_official"?"printed_axioms":"axioms"],axioms);E(id+".stdout",rec.stdout,pr.stdout);E(id+".stderr",rec.stderr,pr.stderr);
 E(id+".locator_source",loc.source,sub.source);E(id+".locator_raw",loc.raw_object,sub.object);E(id+".locator_process",loc.original_execution,pr);E(id+".locator_axioms",loc.printed_axioms,axioms);E(id+".locator_gzip",loc.compressed,rec.compressed);C(id+".no_adoption",loc.canonical_acceptance===false&&loc.ledger_adoption===false);
 if(b.modules.includes(sub.module)){const row=api.original_objects.find(x=>x.module===sub.module);selectedPrints+=axioms.length;E(id+".selected_source",row.source,sub.source);E(id+".selected_raw",row.object,sub.object);E(id+".selected_process",row.original_execution,pr);E(id+".selected_axioms",row.printed_axioms,axioms);E(id+".selected_gzip",row.transport.pin,loc.compressed);E(id+".selected_path",row.transport.retained_path,loc.retained_path||loc.compressed_path);E(id+".selected_commit",row.transport.retained_commit,b.custody.commit);C(id+".selected_qualification",row.qualification==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&row.transport.kind==="gzip");}}
 for(const k of ["commit","reference","tree","sole_parent"])E(key+".published."+k,pub[k],b.custody[k]);
 E(key+".post_reference",pub.post_reference.object.sha,b.custody.commit);E(key+".publication_status",pub.status,contract.publication_status);
}
E("full_histories_count",total,10);E("full_histories_prints",prints,32);E("selected_prints",selectedPrints,16);C("staged_unique",new Set(m.stage_needs.required_gate_metadata).size===m.stage_needs.required_gate_metadata.length);
return {schema:"p196-fresh18-eleven-metadata-author-comparison-v1",status:records.every(x=>x.pass)?"PASS":"FAIL",checks:records.length,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,records,execution:{metadata_only:true,controller_or_fixture_invocations:0,parser_invocations:0,raw_decode_or_install:0,original_endpoint_requests:0,native_invocations:0,predicate_evaluations:0}};
}

function finishSmall11Checks(out,d){
const C=(id,pass)=>out.records.push({id,pass:!!pass}),norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
const fa=load("small11_meta_RECENT_FOREST7_AUTH.json").value,la=load("small11_local2_auth").value,fw=load("small11_forward_auth").value;
C("forest7.retained113_checks",fa.checks_total===113&&fa.checks.length===113&&fa.checks.every(x=>x.pass===true));
C("forest7.no_actions",fa.raw_installations===0&&fa.new_native_invocations===0&&fa.old_proof_replays===0&&fa.canonical_acceptance===false&&fa.ledger_adoption===false);
C("local2.retained915_checks",la.checks===915&&la.failures===0&&la.original_native_invocations===2);
C("local2.no_actions",la.authentication_subject_invocations===0&&la.authentication_fixture_invocations===0&&la.authentication_parser_reinvocations===0&&la.qualification.new_raw_objects_installed===false);
C("forward.retained576_checks",fw.checks.total===576&&fw.checks.passed===576&&fw.checks.failed===0);
C("forward.no_global_adoption",fw.qualification.automatic_downstream_adoption===false&&fw.qualification.accepted_dependency_recompiles===0&&fw.qualification.canonical_acceptance===false&&fw.qualification.ledger_changed===false);
C("forward.historical_record",eq(fw.historical_diagnostic.history.original_row,d.restoration.historical_forward_original_row));
C("forward.historical_descriptor",eq(fw.historical_diagnostic.history.qualified_forward_original,d.restoration.qualified_forward_original));
C("forward.original_MATCH",fw.historical_object_comparison.status==="MATCH"&&eq(fw.historical_object_comparison,load("small11_forward_result").value.historical_object_comparison));
const inv=load("small11_whole_inverse"),baseline=load("small11_baseline"),currentText=load("small11_restoration_text"),H=eval("("+load("fresh18_integrity_typed_source")+")")();
function apply(value,direction,order){const x=JSON.parse(JSON.stringify(value));for(const op of inv.operations){if(op[direction+"_present"])x[op.field]=op[direction];else delete x[op.field];}return Object.fromEntries(order.map(k=>[k,x[k]]));}
const forward=JSON.stringify(apply(baseline.value,"after",inv.current_field_order),null,2)+"\n",back=JSON.stringify(apply(d.restoration,"before",inv.baseline_field_order),null,2)+"\n";
C("inverse.whole_forward",forward===currentText);C("inverse.whole_reverse",back===baseline.text);
C("api.exact_pin",JSON.stringify(d.restoration.recent_originals_api)===JSON.stringify(H.pin(load("small11_api_text"))));
C("inverse.original_key_order",JSON.stringify(Object.keys(apply(d.restoration,"before",inv.baseline_field_order)))===JSON.stringify(Object.keys(baseline.value)));
out.checks=out.records.length;out.passed=out.records.filter(r=>r.pass).length;out.failed=out.checks-out.passed;out.status=out.failed?"FAIL":"PASS";return out;
}
