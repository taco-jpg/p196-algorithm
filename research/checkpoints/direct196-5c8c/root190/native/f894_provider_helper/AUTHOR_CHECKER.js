const checks=[];
const canon=v=>Array.isArray(v)?v.map(canon):(v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v);
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const C=(name,condition)=>checks.push({name,pass:!!condition});
const B=path=>I.files[path].body, J=path=>JSON.parse(B(path)), P=path=>H.pin(B(path));
const M=I.intake_packet.value,F=J("input/f894_original/PROVIDER.json"),
 A=J("input/f894_original/ACCEPTANCE.json"),R=J("input/f894_original/LEAN_VERIFICATION.json"),
 E=J("input/f894_original/export.json"),K=J("input/f894_original/COMPLETION.json"),
 T=J("INTAKE.disabled.json"),fixed=J("input/old124/PLAN.json").providers;
for(const key of ["helper","interface","original_driver","tests"])C("complete "+key,eq(H.pin(I[key].body),I[key].pin));
C("intake map exact",eq(H.pin(I.intake_packet.body),I.intake_packet.pin));
C("map actual object",eq(JSON.parse(I.intake_packet.body),M));
C("selected intake",M.root==="/workspace/scratch/5c8c105226cc/f894_consumers_intake"&&M.status==="DISABLED_INTAKE_ACTUAL384_METADATA_CUSTODY_CHECKS_PASS_NATIVE_NOT_ENTERED");
C("52 paths/49 bodies",M.files.length===52&&new Set(M.files.map(x=>x.path)).size===52&&new Set(M.files.map(x=>x.git_blob)).size===49);
for(const row of M.files){C("exact text "+row.path,eq(P(row.path),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob})&&I.files[row.path].physical&&I.files[row.path].whole_readback);C("bounded metadata path "+row.path,!row.path.startsWith("/")&&!row.path.split("/").includes("..")&&!row.path.endsWith(".olean"));}
C("disabled no-entry intake",T.enabled===false&&T.source_entries===0&&T.original_native_action_repetition===0&&T.canonical_pool_admission===false);
C("counts124+1",T.original_provider_count===124&&T.local_verified_provider_count===1&&T.effective_provider_count===125);
C("own expected historical authority",F.status==="LOCAL_FOUR_GATE_VERIFIED"&&A.status==="LEAN_VERIFIED_LOCAL_FOUR_GATES"&&F.module==="P196.Direct196Overflow.BFiveNineTenFifteenFourSixth");
C("whole original acceptance",eq(F.authority.original_acceptance_record,A));
C("canonical qualification",F.authority.canonical_pool_admission===false&&A.canonical_pool_admission===false&&F.authority.current1073_registry_modified===false&&A.current1073_registry_modified===false);
C("original20 membership",E.files.length===20&&new Set(E.files.map(x=>x.path)).size===20&&E.session===61243&&E.source===F.source.git_blob&&E.no_reconstruction===true);
for(const row of E.files){const path="input/f894_original/"+row.path+(row.path.endsWith(".lean")?".txt":"");C("original20 "+row.path,eq(P(path),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob}));}
for(const [key,file] of [["original_text_export","export.json"],["outcome","LEAN_VERIFICATION.json"],["completion","COMPLETION.json"],["source_entry","source_consumption.json"],["original_session","ROOT_ORIGINAL_SESSION.json"],["object_custody","OBJECT_PACKET.json"]])C("original acceptance joins "+key,eq(A[key],P("input/f894_original/"+file)));
const entry=J("input/f894_original/source_consumption.json"),session=J("input/f894_original/ROOT_ORIGINAL_SESSION.json");
C("actual session61243",session.session_id===61243&&session.original_invocation_return.session_id===61243&&session.original_completion_return.exit_code===0&&session.status==="PASS_LOCAL_ALL_FOUR_GATES"&&eq(session.outcome,A.outcome));
C("one source entry",entry.module===F.module&&entry.source===F.source.git_blob&&entry.automatic_reentry_allowed===false&&entry.entered_monotonic_ns<=R.stages[0].launch_monotonic_ns);
C("completion all4",K.accepted===true&&K.status==="PASS_LOCAL_ALL_FOUR_GATES"&&K.actual_stages===4&&K.started_stages===4&&K.not_run_stages.length===0&&K.provider_executions===0);
C("entry/completion/outcome joins",eq(K.source_consumption,A.source_entry)&&eq(K.source_consumption,R.source_consumption.pin)&&eq(K.result,A.outcome)&&eq(E.outcome,A.outcome)&&eq(E.source_entry,A.source_entry));
for(const name of ["accepted_modules","component_verified_prefix","target_order"])C("single "+name,eq(R[name],[F.module]));
for(const key of ["accepted_provider_replays_started","accepted_provider_stage_reruns_started","accepted_source_recompilations_started","provider_reconstruction_attempts"])C("zero "+key,R[key]===0);
C("actual controlled4",R.controlled_subprocesses_started===4&&R.p196_verification_subprocesses_started===4);
C("same result status",R.status==="PASS_LOCAL_ALL_FOUR_GATES"&&R.canonical_pool_admission===false&&R.private_task_or_github_actions_identity_claimed===false);
C("integrity preserved",R.runtime_inputs_unchanged===true&&R.final_input_integrity_errors.length===0&&R.local_final_integrity_errors.length===0&&R.not_run_required_stages.length===0);
const limits={memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1};
C("original limits exact",eq(R.limits,limits)&&R.runner_budget_seconds===750&&R.finalization_reserve_seconds===30&&R.current_runner_charge_ns<=750e9&&R.runtime_inputs===1497);
const kinds=["compile","default_replay","imported_axiom_audit","full_literal_audit"],counts=[0,0,2,2],allowed=["propext","Classical.choice","Quot.sound"];
C("ordered stages",eq(R.required_stages,kinds)&&eq(R.stages.map(s=>s.kind),kinds)&&R.stages.length===4&&A.ordered_original_stages.length===4);
C("whole stage authority",eq(F.authority.ordered_original_stages,A.ordered_original_stages)&&eq(A.original_query_counts,counts)&&eq(F.authority.original_query_counts,counts));
C("allowed axioms",eq(F.authority.allowed_axioms,allowed)&&eq(A.allowed_axioms,allowed));
const comp=R.modules[0],obj=R.generated_objects_preserved[0],sourcepath=F.observed_original_source_path,objpath=F.object_transport.observed_original_path;
C("one component/raw object",R.modules.length===1&&R.generated_objects_preserved.length===1&&comp.module===F.module&&obj.module===F.module&&comp.accepted===true&&obj.component_accepted===true);
C("compiled/preserved/logical raw join",eq(comp.compiled_object,{bytes:obj.bytes,sha256:obj.sha256,permissions:obj.permissions})&&eq(F.object,A.object)&&eq(F.object,{bytes:obj.bytes,sha256:obj.sha256,git_blob:obj.logical_git_blob}));
C("source/full/imported exact",eq(P("input/f894_original/source/"+F.module.replaceAll(".","/")+".lean.txt"),F.source)&&eq(F.source,A.source)&&eq(P("input/f894_original/source/audits/BFiveNineTenFifteenFourSixthFullAudit.lean.txt"),F.audit)&&eq(F.audit,A.predicate_audit)&&eq(P("input/f894_original/source/audits/BFiveNineTenFifteenFourSixthImportedAxioms.lean.txt"),F.imported_audit)&&eq(F.imported_audit,A.imported_audit));
C("original endpoints unchanged",eq(F.theorem_endpoints,A.theorem_endpoints)&&F.theorem_endpoints.length===2&&F.definition_endpoints.length===0&&F.predicate_bodies===0&&F.full_theorem_count===2);
for(let i=0;i<4;i++){
 const s=R.stages[i],a=A.ordered_original_stages[i],rp="input/f894_original/resources/"+s.label+".json",lp="input/f894_original/"+s.log.path;
 C("whole resource "+i,eq(J(rp),s)&&eq(P(rp),a.original_resource));
 C("whole actual log "+i,eq(P(lp),a.original_log)&&s.log.bytes===H.utf8(B(lp)).length&&s.log.sha256===P(lp).sha256);
 C("stage pass "+i,s.kind===kinds[i]&&a.kind===kinds[i]&&s.role==="leaf"&&s.started===true&&s.status===a.status&&s.status==="PASS"&&s.returncode===a.returncode&&s.returncode===0);
 C("stage runtime safety "+i,s.timed_out===false&&s.measured_cpu_overrun===false&&s.measured_wall_overrun===false&&s.output_limit_exceeded===false&&s.stage_elapsed_seconds===a.stage_elapsed_seconds&&s.stage_elapsed_ns>=0&&s.stage_elapsed_ns<=600e9);
 C("whole protected inputs "+i,s.protected_unchanged===true&&a.protected_unchanged===true&&eq(s.protected_before,s.protected_after));
 C("source preserved "+i,eq(s.protected_before[sourcepath],{bytes:F.source.bytes,sha256:F.source.sha256,permissions:292}));
 C("original resource envelope "+i,Object.entries(limits).every(([k,v])=>k==="wall_seconds"||(s.effective_limits[k]===v))&&Number(s.effective_limits.wall_seconds)>0&&Number(s.effective_limits.wall_seconds)<=600&&s.selected_cpu===R.selected_cpu&&s.environment.LEAN_NUM_THREADS==="1"&&s.environment.MAKEFLAGS==="-j1");
 if(i)C("same compiled object protected "+i,eq(s.protected_before[objpath],comp.compiled_object)&&eq(s.protected_after[objpath],comp.compiled_object));
 if(i!==1){
  C("strict source/audit compiler flags "+i,["-j1","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"].every(x=>s.command.includes(x)));
  const qp="input/f894_original/queries/"+s.label+".json",q=J(qp),txt=B(lp),matches=[...txt.matchAll(/^'([A-Za-z0-9_.]+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$/gm)];
  C("query whole pin "+i,eq(P(qp),a.original_query));
  C("query ordered count "+i,q.status==="PASS_ALL_ORDERED_QUERIES"&&s.query_status===q.status&&a.query_status===q.status&&q.expected_output_count===counts[i]&&q.events.length===counts[i]&&s.query_outputs===counts[i]&&a.query_outputs===counts[i]);
  C("query actual raw binding "+i,q.raw_log_bytes===H.utf8(txt).length&&q.raw_log_sha256===P(lp).sha256&&matches.length===counts[i]&&txt.replace(/^'([A-Za-z0-9_.]+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$/gm,"").trim()==="");
  for(let j=0;j<matches.length;j++){const m=matches[j],e=q.events[j];C("exact axiom name/order/span "+i+"/"+j,e.kind==="axioms"&&e.name===F.theorem_endpoints[j]&&e.name===m[1]&&e.start===m.index&&e.end===m.index+m[0].length&&eq(e.axioms,m[2].split(",").map(x=>x.trim()))&&eq(e.axioms,allowed));}
 } else C("replay separate no-query gate",a.original_query===null&&s.query_status==="NOT_EVALUATED"&&B(lp)==="");
}
C("compile/replay targets",R.stages[0].command.at(-2)===objpath&&R.stages[0].command.at(-1)===F.module.replaceAll(".","/")+".lean"&&R.stages[1].command.at(-1)===F.module);
C("restored original124 membership",R.restored_accepted_objects.length===124&&eq(R.restored_accepted_objects.map(x=>x.module).sort(),Object.keys(fixed).sort()));
for(const r of R.restored_accepted_objects){const p=fixed[r.module];C("original preserved provider "+r.module,!!p&&r.source_git_blob===p.source.git_blob&&r.object_git_blob===p.object.git_blob&&r.bytes===p.object.bytes&&r.sha256===p.object.sha256&&r.permissions===292&&r.provider_compilation_or_replay===false&&eq(r.source_identity,{bytes:p.source.bytes,sha256:p.source.sha256,permissions:292}));}
const custody=J("input/f894_original/OBJECT_CUSTODY.json"),packet=J("input/f894_original/OBJECT_PACKET.json"),copy=J("input/f894_original/LOCAL_COPY_RECEIPT.json"),copymap=J("input/f894_original/LOCAL_COPY_PACKET.json");
C("full object custody pin",eq(F.authority.raw_object_custody,P("input/f894_original/OBJECT_CUSTODY.json")));
C("same original4 object authority",custody.actual_original_session===61243&&eq(custody.actual_gate_statuses,["PASS","PASS","PASS","PASS"])&&custody.same_object_equality===true&&custody.local_four_gate_verification===true&&custody.compression_round_trip===true&&eq(custody.raw,F.object));
C("logical not physical raw",F.object_transport.raw_blob_physical===false&&F.object_transport.raw_git_blob===F.object.git_blob&&custody.raw_git_id_kind==="LOGICAL_GIT_ID_OF_ORIGINAL_BYTES_NOT_A_CLAIM_OF_RAW_GIT_PUBLICATION"&&packet.raw_git_id_kind===custody.raw_git_id_kind&&eq(F.object_transport.lossless_carrier,custody.carrier));
for(const [k,p] of [["original_outcome",A.outcome],["original_completion",A.completion],["original_source_entry",A.source_entry]])C("custody evidence "+k,eq(custody[k],p)&&eq(packet[k],p));
const members=Object.fromEntries(packet.files.map(x=>[x.path,x.pin])),cm=Object.fromEntries(copymap.files.map(x=>[x.path,x.pin]));
C("object packet carrier metadata only",packet.count===4&&packet.files.length===4&&Object.keys(members).length===4&&eq(members["RAW_OBJECT_CUSTODY.json"],P("input/f894_original/OBJECT_CUSTODY.json"))&&eq(members["TARGET_OBJECT.zlib.base64.json"],custody.carrier));
C("copy exact authority",copy.module===F.module&&eq(copy.provider_row,P("input/f894_original/PROVIDER.json"))&&eq(copy.component_authority,P("input/f894_original/ACCEPTANCE.json"))&&eq(copy.provider_row,T.whole_local_provider)&&eq(copy.component_authority,T.original_acceptance));
C("copy zero execution/noncanonical",copy.original_stage_reexecution===0&&copy.native_actions===0&&copy.provider_builds===0&&copy.provider_replays===0&&copy.canonical_pool_admission===false&&copy.historical124_cache_modified===false);
C("copy packet exact receipt joins",copymap.count===5&&copymap.files.length===5&&Object.keys(cm).length===5&&eq(cm["COPY_RECEIPT.json"],P("input/f894_original/LOCAL_COPY_RECEIPT.json"))&&eq(cm["authority/PROVIDER.json"],copy.provider_row)&&eq(cm["authority/ACCEPTANCE.json"],copy.component_authority)&&eq(copymap.original_object_custody,P("input/f894_original/OBJECT_PACKET.json")));
C("copy no promotion",copymap.provider_proof_execution===0&&copymap.consumer_native_actions===0&&copymap.source_consumption===0&&copymap.canonical_registry_modified===false&&copymap.historical124_cache_modified===false);
C("pair2 exact order",eq(copy.copied.map(x=>x.kind),["source","object"]));
for(const [i,kind,folder,suffix,orig] of [[0,"source","sources",".lean",sourcepath],[1,"object","lib",".olean",objpath]]){const r=copy.copied[i],relative=F.module.replaceAll(".","/")+suffix;C("exact cached descriptor "+kind,r.original_path===orig&&r.destination_path===copymap.local_cache+"/"+folder+"/"+relative&&copymap.local_cache===T.local_verified_cache&&r.copy_equal===true&&r.mode===292&&eq(r.pin,F[kind]));}
C("case-specific candidate list",eq(T.candidates.map(x=>x.id),["646137","41e334"]));
for(const t of T.candidates){
 const label=t.id,prefix="targets/"+label+"/",o=J(prefix+"ORIGINAL_PLAN.json"),p=J(prefix+"EFFECTIVE_125_PLAN.json"),j=J(prefix+"JOIN.json");
 C("exact original/effective/join "+label,eq(t.original_plan,P(prefix+"ORIGINAL_PLAN.json"))&&eq(j.source_plan,t.original_plan)&&eq(p.original_source_plan,t.original_plan)&&eq(t.effective_plan,P(prefix+"EFFECTIVE_125_PLAN.json"))&&eq(j.effective_plan,t.effective_plan)&&eq(t.join,P(prefix+"JOIN.json")));
 C("original sole pending "+label,eq(o.pending_providers,{[F.module]:F.original_frozen_record})&&eq(p.pending_providers,{})&&eq(p.providers[F.module],F));
 for(const [module,row] of Object.entries(fixed))C("literal124 row "+label+"/"+module,eq(o.providers[module],row)&&eq(p.providers[module],row));
 C("125/126/194 counts "+label,p.historical_provider_count===124&&p.accepted_provider_count===125&&p.local_four_gate_provider_count===1&&p.pending_provider_count===0&&p.target_count===1&&p.node_count===126&&p.project_import_edges===194&&Object.keys(p.providers).length===125&&Object.keys(o.providers).length===124);
 C("targets and old graph literal "+label,eq(o.targets,p.targets)&&eq(p.targets,[t.target])&&eq(o.graph,p.graph)&&eq(o.topological_order,p.topological_order)&&eq(o.standard_roots,p.standard_roots)&&eq(p.standard_roots,["Lean","Std"]));
 C("root graph projection "+label,eq(p.graph[t.target.module],label==="41e334"?[F.module]:["Lean",F.module])&&eq(p.graph[F.module],F.imports));
 const positions=Object.fromEntries(p.topological_order.map((m,i)=>[m,i]));
 C("minimal graph topology "+label,p.topological_order.length===126&&Object.keys(positions).length===126&&Object.keys(p.graph).length===126&&Object.entries(p.graph).every(([m,ds])=>ds.every(d=>["Lean","Std"].includes(d)||(d in positions&&positions[d]<positions[m])))&&Object.values(p.graph).reduce((n,ds)=>n+ds.filter(d=>d in p.graph).length,0)===194);
 const a=p.authority_resolution;
 C("promotion authority all exact "+label,a.module===F.module&&eq(a.original_pending_record,F.original_frozen_record)&&eq(a.original_pending_record,j.original_pending_record)&&eq(a.whole_selected_provider,T.whole_local_provider)&&eq(j.selected_provider_pin,T.whole_local_provider)&&eq(a.original_acceptance,T.original_acceptance)&&eq(j.authority_pin,T.original_acceptance)&&eq(a.original_four_stage_outcome,A.outcome)&&a.canonical_pool_admission===false);
 C("no promotion of consumer "+label,t.target.status==="SOURCE_ONLY_UNCOMPILED"&&t.target.object===null&&j.actual_entry===false&&j.canonical_pool_admission===false&&p.native_actions===0&&p.provider_replays===0&&p.source_entries===0);
 C("consumer exact text and queries "+label,eq([P(prefix+"SOURCE.lean.txt"),P(prefix+"FULL.lean.txt"),P(prefix+"IMPORTED.lean.txt")],[t.target.source,t.target.audit,t.target.imported_audit])&&eq(j.source_full_imported,[t.target.source,t.target.audit,t.target.imported_audit])&&eq(j.stage_query_counts,t.ordered_queries)&&eq(t.ordered_queries,[0,0,t.target.full_theorem_count,t.target.full_theorem_count]));
}
const S=I.helper.body;
for(const part of ["def verify_local_provider(I, original_providers, original_plan, need, pin, exact, safe, read):","return row, pairs","packet == json.loads(packet_raw)","original_providers == before_providers and original_plan == before_plan","raw_blob_physical","expected_root = [MODULE] if label == \"41e334\" else [\"Lean\", MODULE]","stage[\"protected_before\"][original_object]","original_source_plan_preserved","canonical_pool_admission"])C("source contract "+part,S.includes(part));
C("no process/network/provider payload APIs",!/\b(?:import (?:os|sys|subprocess|urllib|requests|socket|gzip|zlib)|from (?:os|sys|subprocess|urllib|requests|socket|gzip|zlib)|Popen\(|os\.system|exec\(|eval\(|write_bytes\(|write_text\(|unlink\(|chmod\(|mkdir\()/.test(S));
C("metadata-only bytes reads",(S.match(/\.read_bytes\(\)/g)||[]).length===2);
C("one public entry",/def verify_local_provider\(/.test(S)&&S.split("\n").filter(x=>/^def /.test(x)&&!/^def _/.test(x)).length===1);
C("callback/return interface",JSON.parse(I.interface.body).return_contract==="(normalized_row, pair_descriptors)"&&eq(JSON.parse(I.interface.body).descriptor_exact_keys,["module","kind","path","relative","pin"]));
C("16 explicit pure fixture methods",(I.tests.body.match(/    def test_/g)||[]).length===16&&!/subprocess|urllib|requests|socket|Popen/.test(I.tests.body));
C("author original driver preserved",I.original_driver.pin.git_blob==="a0c243df19181b5181d8979930b752c1b494b375"&&I.original_driver.body.includes("def validate_closed_manifest(closure, custody):")&&I.original_driver.body.includes('return indexed'));
const failed=checks.filter(x=>!x.pass);
return {schema:"p196.f894-provider-helper.actual-source-metadata-checks.v1",status:failed.length?"FAIL":"PASS_SOURCE_AND_METADATA_CHECKS_PYTHON_NOT_RUN",passed:checks.length-failed.length,failed:failed.length,checks,qualifications:{execution:"V8 source and exact metadata checking only",python:"NOT_RUN",native:0,provider_payload_reads:0,provider_replays:0,canonical_pool_admission:false,fixtures:"16 Python pure metadata test sources; not executed here",prepublication_parser_boundary:"Original anchored multiline parser semantics preserved, including last event terminal newline"}};
