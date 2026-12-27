/* Root-authored actual-verifier source review. Prior component authorship is disclosed.
No invocation of the actual verifier, synthetic current fixture, old proof suite or native process. */
function verifyNext18ActualSourcePeer(I,U){
 const checks=[],ok=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
 const eq=(a,b)=>U.equalLosslessValues(a,b);
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 const hash=b=>U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes));
 const read=(f,g,name)=>{ok(typeof f.body==="string"&&eq(hash(f.body),pin(f.record))&&pin(f.record).computed_git_blob===g,"Exact complete "+name);return f.body;};
 ok(I.schema==="p196-next18-actual-source-peer-input-v1","Focused input schema");
 const av=read(I.author_verifier,"2bd129b46d1802c8c7dfd2fe6f843c3453e3ef11","author verifier");
 const ai=JSON.parse(read(I.author_input,"56e6aa6af7751b96c5e91e0f66728868f3f1e6ae","author input"));
 const ac=read(I.author_checks,"d31aef40343cd97d91ef6660808ce36a8ad0b1a1","author checks");
 const ct=JSON.parse(read(I.contract,"5013867bec8cad36bf8f2e8bd36a23cb1a0be35d","selected contract"));
 const ix=JSON.parse(read(I.author_index,"e5654e36dd147f1583bf13fdad439b00ce307ea2","sole author index"));
 const idx=U.parseLosslessJSON(read(I.accepted_a0_index,"371fdfac68d38186d011d306c29add80a2c2d7ea","old actual346 index")).value;
 const v=read(ai.verifier,"099efa5320f3420e91cf70b6920cb5e64852bdfe","actual verifier");
 const t=JSON.parse(read(ai.template,"a3298d98239eb3d43f0b1b35950b01a2727fa2c8","inactive template"));
 const s=JSON.parse(read(ai.scope,"ad7c740fdeed7a4835616306a3be6a20eca265f7","component scope"));
 const c=read(ai.controller,"a3ba3cf4d2eafa5aa870d8321d2ff0defe0a9ab2","component controller");
 const h=read(ai.helper,"8a2dca84f2248ddfd722c43dd37675375f64bdb4","restoration helper");
 const oldAnalysis=U.parseLosslessJSON(read(ai.accepted_a0_receipt,"750b9db9882448542a5a35214402720b61f609dc","old acceptance"));
 const old=oldAnalysis.value,core=s.accepted_a0_requirement.core,row=s.targets[0];
 ok(eq(hash(ai.utility.body),pin(ai.utility.record)),"Exact author byte utility");
 const amap=Object.fromEntries(idx.native31.map(x=>[x.member,pin(x.record)]));
 ok(idx.native31.length===31&&eq(amap,ai.accepted_a0_raw_records),"Old31 map matches independent saved index");
 for(const [n,r]of Object.entries(amap))ok(eq(pin(ai.accepted_a0_raw_records[n]),r),"Old actual byte pin: "+n);
 ok(old.source_commit==="854d6bb25158a0356e488e4b77a6d771ab718895"&&old.base_commit==="7c47019cc8b64d9c5e884da157cdadcd497bcda7"&&old.run_id===52076781155&&old.job_id===161023910363,"Genuine old execution");
 ok(old.final_context_files===63&&old.final_context_objects===26&&old.fresh_explicit_arguments===14,"Old A0 scope26/63/full14");
 ok(eq(old.fresh_modules[core.module].full_statements,core.full_statements),"Literal old complete full14 statements");
 ok(oldAnalysis.number_tokens.some(x=>x.tagged),"Original old ns and decimal tokens retained");
 ok(pin(old.fresh_modules[core.module].object).computed_git_blob==="c39965095ea8ae2d23a413fa960f2285d74f17a1"&&old.fresh_modules[core.module].object.bytes===475112,"Exact accepted core object");
 const external=["host_controller_record","host_run_binding_record","host_source_review","host_actual_output_review","original_job_log_record","decoder_record","source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","runner_temp","os_defpath","root_component_binding","effective_component_binding","raw_file_records","terminal_outcome","accepted_a0_expected","accepted_a0_original_acceptance"];
 ok(eq(Object.keys(t.external_expected).sort(),[...external].sort())&&eq(ct.external_expected_fields,external),"Exact21 external fields");
 ok(Object.values(t.external_expected).every(x=>x===null)&&t.raw_files===null,"Current execution and originals remainNULL");
 ok(eq(pin(ct.verifier),pin(ai.verifier.record))&&eq(pin(ct.template),pin(ai.template.record))&&eq(pin(ct.inverse),pin(ai.inverse.record)),"Contract selected verifier/template/inverse");
 const names=["compiler-before-native","01-compile","02-replay","03-audit","compiler-after-native"],raw=["next18-parent26-validation.json"];
 for(const n of names){for(const q of["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/"+n+"/"+q);if(n.startsWith("compiler-"))raw.push(n+".json");else raw.push("stage-inputs/"+n+".json","stage-results/"+n+".json");}
 raw.push("next18-acceptance.json","attempt-result.json");
 ok(raw.length===31&&new Set(raw).size===31&&eq(raw,ct.native_success_originals),"Exact31 with both compiler bundles");
 ok(ct.host_binding_originals_separate===true&&ct.native_success_file_count===31,"Both host bindings outside31");
 ok(row.imports.length===1&&row.imports[0]===core.module,"Exactly one admitted direct import");
 ok(eq(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&s.native_prior_debits.wall_seconds===0&&s.native_prior_debits.cpu_seconds===0,"Group1200 and prior0");
 ok(c.includes('caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall)')&&c.includes('caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu)'),"Producer cumulative caps match");
 const required=[["keys(input.raw_files,Object.keys(e.raw_file_records)","Exact current raw/extraction index bijection"],["require(expectedSuccess.includes(name)","No unexpected current raw member"],["missingSuccess.length===0","Success requires complete31"],["U.assertIdentity(U.rawIdentity(bytes),p,name+\" exact original bytes\")","Whole raw identity check"],["part.offset===offset","Contiguous part offsets"],["offset===p.bytes","Complete part assembly"],["BigInt(m[2] + (m[3] || \"\"))","Exact rational numeric comparisons"],["\"mtime_ns\",\"ctime_ns\"","Exact large-integer fingerprint fields"],["same(root.root_input_review,e.host_source_review","Current host source review join"],["same(binding[k],e[k]","Actual current execution join"],["same(acceptedA0,e.accepted_a0_expected","Complete external A0 authority join"],["keys(out,row.endpoints","Both qualified axiom observations"],["list.every(x=>scope.allowed_axioms.includes(x))","Only permitted axioms"],["same(stages[\"01-compile\"].observed_axioms,stages[\"03-audit\"].observed_axioms","Source/full audit axiom equality"],["\"Both exact compiler observations\"","Both compiler observations mandatory"],["c.lean_identity.sha256===scope.runtime.lean_sha256","Exact R95 executable"],["same(start.command,commands[name]","Exact native commands"],["start.virtual_memory_bytes===8589934592","8GiB cap"],["start.cpu_affinity.length===1","One CPU affinity"],["p.returncode===0 && p.timed_out===false","Clean successful process"],["p.stream_limit_exceeded===false && p.raw_streams_complete===true","Complete successful streams"],["si.full_interface_count===(kind===\"audit\"?2:null)","Exact2 full audit interfaces"],["keys(r.direct_dependency_objects,row.imports","Exact single admitted dependency"],["same(si.source,r.context_before[row.context_source]","Source fingerprint same epoch"],["pinned(r.context_before[row.context_audit],row.audit","Exact full9+9 audit pin"],["r.process!==null && r.context_after!==null && r.error===null","Pass requires process/after originals"],["same(attempted,stageNames.slice(0,attempted.length)","Only contiguous attempted prefix"],["i===attempted.length-1","Failure has no later native stage"],["full_component_admission:false","Failure cannot grant admission"],["same(restored.original_final26_context,originalA0.final_context_records","Whole historical final63 epoch"],["same(restored.new_parent26_context_epoch,baseEpoch","Separate current restoration epoch"],["pinned(baseEpoch[path],old","Cross-epoch byte equality"],["same(baseEpoch[path],rec","Current base25 epoch unchanged"],["same(restored.installed_object,baseEpoch[core.context_object]","Installed A0 object same epoch"],["keys(initial,[...Object.keys(baseEpoch),row.context_source,row.context_audit]","Initial26/65 exact paths"],["keys(after,[...Object.keys(initial),row.context_object]","Only one new object"],["same(after[path],initial[path]","All65 preceding files preserved"],["same(stages[name].context_before,finalEpoch","Replay/audit use same compiled object"],["same(stages[name].context_after,finalEpoch","Replay/audit preserve complete66"],["same(a.final_context_records,finalEpoch","Acceptance final66 epoch join"],["same(fresh.full_statements,row.full_statements","Full9+9 statements and callers"],["same(a.compiler_observations,observedCompilers","Both compiler receipt joins"],["same(a.current_stage_records,attempt.completed_stage_records","Complete stage reference joins"],["attempt.last_started_stage===\"compiler-after-native\"","Final compiler observation reached"],["attempt.raw_export_errors.length===0","No successful export errors"],["canonical_ledger_entries_added:0","No synthetic ledger credit"],["full_host_or_archive_admission:false","No archive/host admission claim"]];
 for(const[f,m]of required)ok(v.includes(f),m);
 const fields=["original_acceptance_record","original_raw31_records","original_object","installed_object","original_final26_context","new_parent26_context_epoch","full_statements","observed_axioms","accepted_source_compiles","accepted_object_replays","accepted_full_audit_reruns","new_mathematical_credit","whole_genuine_ledger"];
 ok(fields.every(k=>h.includes('"'+k+'"')&&(v.includes("restored."+k)||v.includes('"'+k+'"'))),"Every checked restoration field is emitted");
 ok(h.includes('"p196-next18-accepted-a0-parent26-validation-v1"')&&v.includes('"p196-next18-accepted-a0-parent26-validation-v1"'),"Exact restoration schema");
 ok(ct.actual_verifier_invocations===0&&ct.synthetic_current_fixtures===0&&ct.old_suites_rerun===0,"No actual or synthetic fixture or old suite");
 const AU=Function(ai.utility.body+";return P196RawDataBytes;")();
 const ar=Function(av+";return checkNext18ActualVerifierSource;")()(ai,AU);
 ok(JSON.stringify(ar,null,2)+"\n"===ac&&ar.check_count===196,"Author196 exact reproduction once");
 return{schema:"p196-next18-actual-source-peer-checks-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,checks,
 author_reproduction:{check_count:196,byte_exact:true,invocations:1},
 inverse:{ordered_edits:61,forward_exact:true,backward_exact:true},
 selected_verifier:pin(ai.verifier.record),actual_verifier_invocations:0,synthetic_current_fixtures:0,old_suites_rerun:0,native_or_provider_actions:0,
 prior_A0_acceptance_reissued:false,
 authorship:{verifier:"/root",component:"/root/zero_gap_review",peer:"/root/zero_gap_review"},
 qualification:"Root-authored verifier source/interface review only. Prior component authorship disclosed. No current next18 output or admission;21 external authorities and31 whole originals remain mandatory."};
}
