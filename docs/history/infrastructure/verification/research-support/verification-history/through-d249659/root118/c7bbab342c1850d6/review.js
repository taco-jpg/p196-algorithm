function reviewHosted(I,pin){
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const n=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.git_blob_sha1||p.blob});
const chk=(name,pass)=>checks.push({name,passed:!!pass});
const exact=(b,p)=>typeof b==="string"&&eq(n(pin(b)),n(p));
const F=I.files,M=JSON.parse(I.capsule),P=JSON.parse(F["hosted/activation_policy.json"]),S=JSON.parse(F["hosted/payload_manifest.json"]);
const C=JSON.parse(F["controls/config.json"]),OC=JSON.parse(I.native_files["controls/config.json"]);
chk("selected capsule identity",pin(I.capsule).blob==="93732c79fa7a4f773bdea2b8f4a1176176c3221e");
chk("192 unique packet paths",M.files.length===192&&new Set(M.files.map(x=>x.relative_path)).size===192);
for(const r of M.files)chk("whole body/mode/path: "+r.relative_path,exact(F[r.relative_path],r)&&r.mode==="100644"&&r.type==="blob"&&r.repository_path===M.packet_path+"/"+r.relative_path&&!r.relative_path.endsWith(".lean"));
chk("raw workflow pins",exact(I.workflow,M.workflow));
chk("policy full pins",exact(F["hosted/activation_policy.json"],M.policy));
chk("policy covers all packet files",eq(Object.keys(P.repository_files).sort(),Object.keys(F).sort()));
for(const[k,r]of Object.entries(P.repository_files))if(k!=="hosted/activation_policy.json")chk("policy identity: "+k,exact(F[k],r));
const T=F["hosted/workflow.template.yml"];
chk("single policy slot",T.split("__POLICY_SHA256__").length===2);
chk("raw workflow equals template with exact policy hash",I.workflow===T.replace("__POLICY_SHA256__",pin(F["hosted/activation_policy.json"]).sha256));
chk("only corrected289 then1510",eq(P.new_targets,["P196.Direct196Overflow.BTwoEightNineFourthBound","P196.Direct196Overflow.BOneFiveTenFourthLowerBound"])&&eq(C.targets.map(t=>t.module),P.new_targets));
chk("five full/no predicate/eight actions",P.full_theorem_assertions===5&&P.predicate_signatures===0&&P.predicate_body_assertions===0&&P.axiom_endpoints===5&&P.new_actions===8);
chk("124 suppliers and fixed caps",P.old124.accepted_provider_count===124&&eq(P.limits,{seconds_per_action:1200,address_space_bytes:8589934592,threads:1,cpu_count:1}));
chk("config only five declared fields differ",eq(Object.keys(C).filter(k=>!eq(C[k],OC[k])).sort(),["utility","ram_stage","persistent_evidence_root","preparation_cpu","local_recovery"].sort()));
for(const k of Object.keys(C))if(!["utility","ram_stage","persistent_evidence_root","preparation_cpu","local_recovery"].includes(k))chk("literal native config field: "+k,eq(C[k],OC[k]));
chk("new owned stage and CPU location",C.ram_stage===P.ram_stage&&C.persistent_evidence_root===P.workspace+"/stage"&&C.utility.path===P.workspace+"/controls/reference_gate_utility.py"&&C.preparation_cpu==="ACTUAL_HOSTED_SELECTED_CPU_RECORDED_BEFORE_PREPARATION");
chk("common exact config-hash substitution",F["controls/common.py"]===I.native_files["controls/common.py"].replace(pin(I.native_files["controls/config.json"]).sha256,pin(F["controls/config.json"]).sha256));
chk("RAM guard exact location substitution",F["controls/ram_guard.py"]===I.native_files["controls/ram_guard.py"].replace(OC.ram_stage,C.ram_stage));

const before="assert os.sched_getaffinity(0)=={C['preparation_cpu']} and cpu['cpu_count']==1";
const after="assert C['preparation_cpu']=='ACTUAL_HOSTED_SELECTED_CPU_RECORDED_BEFORE_PREPARATION'\nassert os.sched_getaffinity(0)=={cpu['selected_cpu']} and cpu['cpu_count']==1\nassert cpu['location_delta_only'] is True and cpu['gate_limits_unchanged'] is True";
chk("RAM preparer exact actual-affinity substitution",F["prepare_ram.py"]===I.native_files["prepare_ram.py"].replace(before,after));
for(const k of ["controls/run_pair.py","controls/reference_gate_utility.py","controls/source_peer.py","controls/provider_authority.py","preflight.py","seal_controls.py"])chk("literal reviewed native control: "+k,typeof F[k]==="string"&&F[k]===I.native_files[k]);
for(const t of C.targets){chk("literal source: "+t.short,F[t.source_path+".txt"]===I.native_files[t.source_path]&&exact(F[t.source_path+".txt"],t.source));chk("literal audit: "+t.short,F[t.audit_path+".txt"]===I.native_files[t.audit_path]&&exact(F[t.audit_path+".txt"],t.audit));}
chk("supported schema1 with157 unique entries",S.schema===1&&S.entries.length===157&&new Set(S.entries.map(x=>x.path)).size===157&&new Set(S.entries.map(x=>x.staged_relative_path)).size===157);
const stage={};
for(const e of S.entries){const q=e.path.slice(P.packet_path.length+1);stage[e.staged_relative_path]=q;chk("exact archived-to-stage mapping: "+e.staged_relative_path,e.path.startsWith(P.packet_path+"/")&&exact(F[q],e)&&!q.endsWith(".lean")&&!e.staged_relative_path.startsWith("/")&&!e.staged_relative_path.split("/").includes(".."));}
chk("no fresh receipts pre-staged",["input/hosted_cpu.json","input/runtime_readiness.json","input/runtime_local_check.json","readiness.json","controls/manifest.json","stage/accepted.json","stage/completion.json"].every(k=>!Object.hasOwn(stage,k)));
chk("no manifest self cycle or unstaged remote references",S.original_referenced_files.length===0&&!S.entries.some(e=>/hosted\/(payload_manifest|activation_policy)\.json$/.test(e.path)));
for(const r of C.authority_inputs)chk("staged current authority: "+r.relative_path,Object.hasOwn(stage,r.relative_path)&&exact(F[stage[r.relative_path]],r));
const oldNames="BTwoFourteenTwelveSixReturn|BTenFifteenZeroFourth",newNames="BTwoEightNineFourthBound|BOneFiveTenFourthLowerBound";
const oldDecoder=F["reference/hosted_candidate_v1/decode_job_logs.original.js"],dec=F["hosted/decode_job_logs.js"];
chk("H116-01 original preserved",pin(oldDecoder).blob==="05e7a8bbf3639f05f5dfff425220fc79ad555f64");
chk("H116-01 exact two replacements plus6 bytes",oldDecoder.split(oldNames).length===3&&dec===oldDecoder.split(oldNames).join(newNames)&&pin(dec).bytes===pin(oldDecoder).bytes+6);
chk("H116-01 whole inverse",dec.split(newNames).join(oldNames)===oldDecoder);
chk("selected decoder identity",pin(dec).blob==="ca7b81a6f3005f779f1d624c541cff54272be3e7");
chk("distinct19 synthetic transport tests",I.fixtures.passed===19&&I.fixtures.failed===0&&I.fixtures.synthetic_only===true&&I.fixtures.checks.length===19&&I.fixtures.checks.every(c=>c.passed));

const OM=JSON.parse(I.old_hosted_capsule),orows=Object.fromEntries(OM.files.map(r=>[r.relative_path,r]));
for(const k of ["hosted/maintenance_check.py","hosted/run_stage.py","hosted/collect_evidence.py","hosted/restore_runtime.py","hosted/runtime_artifact_restore.py","hosted/restore_providers.py","hosted/io_exact.py","hosted/log_frames.py","hosted/export_maintenance_logs.py","hosted/metadata_inventory.json","hosted/provider_custody_inventory.json"])chk("literal previously reviewed hosted component: "+k,exact(F[k],orows[k]));
for(const k of ["hosted/guard_activation.py","hosted/export_new_evidence_logs.py"])chk("exact target-only adaptation: "+k,F[k]===I.old_hosted[k].split("BTwoFourteenTwelveSixReturn").join("BTwoEightNineFourthBound").split("BTenFifteenZeroFourth").join("BOneFiveTenFourthLowerBound"));
chk("materializer exact fresh owned root",F["hosted/materialize.py"]===I.old_hosted["hosted/materialize.py"].replace(/assert W==Path\('[^']*'\)/,"assert W==Path('"+P.workspace+"')"));
const guard=F["hosted/guard_activation.py"],maint=F["hosted/maintenance_check.py"],wf=I.workflow,run=F["hosted/run_stage.py"];
for(const s of ["event['before']==p['expected_branch_head']","event['after']==os.environ['GITHUB_SHA']","event.get('forced') is False","event.get('deleted') is False","GITHUB_RUN_ATTEMPT']=='1'","--format=%P","assert changed==set(expected)","git('status','--porcelain')==b''","git('ls-tree','-rz','--full-tree'","assert observed==expected","read_bytes()==workflow"])chk("activation guard retains "+s,guard.includes(s));
chk("branch fixed to current reviewed lease",P.branch==="research/direct196-overflow-binary-code"&&P.expected_branch_head==="4bb2223d006877f6ac1d9606794b74b68b7701f9"&&I.observations.branch.object.sha===P.expected_branch_head);
chk("push-only exact branch with readonly token",wf.includes("branches: [research/direct196-overflow-binary-code]")&&!wf.includes("workflow_dispatch")&&wf.includes("permissions:\n  contents: read\n  actions: read"));
chk("full maintenance gates sparse native",wf.includes("  exact-two:\n    needs: maintenance\n    if: \u0024{{ needs.maintenance.result == 'success' }}")&&!wf.slice(wf.indexOf("  maintenance:"),wf.indexOf("  exact-two:")).includes("sparse-checkout")&&wf.includes("sparse-checkout-cone-mode: false"));
chk("pinned action implementations",wf.match(/uses: actions\/checkout@11d5960a326750d5838078e36cf38b85af677262/g)?.length===2&&wf.match(/uses: actions\/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02/g)?.length===2);
chk("no persisted token; assertions enabled; single thread",wf.match(/persist-credentials: false/g)?.length===2&&wf.includes("PYTHONOPTIMIZE: '0'")&&wf.includes("LEAN_NUM_THREADS: '1'")&&wf.match(/GITHUB_TOKEN:/g)?.length===1);
chk("native time budget contains eight fixed20min gates",P.job_budget.native_step_minutes===170&&P.job_budget.native_actions_max_minutes===160&&P.job_budget.native_job_minutes===240&&P.job_budget.restoration_minutes===35);
for(const s of ["tuple(research_catalog.OUTPUTS)","'--no-tags','--depth=1'","'--write'","'check_references'","'audit_checkpoints'","'audit_preservation'","'check_documentation_language'","'test_*.py'","'--changed',base","[axioms] 0 endpoints checked","FAILED_MAINTENANCE_PRESERVED_NO_NATIVE","'generated.diff'","'--binary','--full-index'"])chk("mandatory maintenance and exact diagnostics: "+s,maint.includes(s));
chk("changed verifier no unsupported report flag or accepted proof command",!maint.includes("--report-json")&&!maint.includes("lean4checker")&&!maint.includes("lake build"));
chk("no silent git staging/publication",![maint,run].some(s=>/['"](?:push|commit|add)['"]/.test(s)));

const runtime=F["hosted/restore_runtime.py"],mat=F["hosted/materialize.py"],exp=F["hosted/export_new_evidence_logs.py"],frame=F["hosted/log_frames.py"];
chk("fresh runtime readiness follows full4617 verification",runtime.includes("assert len(wanted)==len(manifest['files'])==4617")&&runtime.includes("assert observed==set(wanted)")&&runtime.indexOf("input/runtime_readiness.json")>runtime.indexOf("assert pin(checker.read_bytes())")&&!runtime.includes("--version"));
chk("fresh actual-affinity CPU receipt",mat.includes("cpu=sorted(os.sched_getaffinity(0))")&&mat.includes("selected_cpu=cpu[0]")&&mat.includes("assert not W.exists() and not H.exists()"));
chk("sequential pure then fresh native invocation",run.includes("['prepare_ram.py','preflight.py','seal_controls.py']")&&run.includes("ready['status']=='PASS_NO_NATIVE'")&&run.includes("ready['failed']==0")&&run.includes("assert not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists()"));
chk("bounded new evidence only",exp.includes("assert len(files)<=22")&&exp.includes("for module in p['new_targets']")&&exp.includes("no_provider_binary_or_runtime_or_tokens=True")&&exp.includes("acceptance_requires_original_four_actual_passes=True"));
chk("raw framing exact bounds",frame.includes("CHUNK=12000")&&frame.includes("MAX_RAW=18*1024*1024")&&frame.includes("MAX_ENCODED=24*1024*1024")&&frame.includes("MAX_FILES=128"));
for(const[k,a]of[["runtime",P.runtime_artifact],["providers",{id:17973092001,run_id:52100455722,bytes:472674181,sha256:"37e63e87654d43afbbe8aca517ea96f6b974f16fd799321ea52e5460935013dc"}]]){
 const o=I.observations[k];chk("fresh artifact metadata exact/unexpired: "+k,o.id===a.id&&o.workflow_run.id===a.run_id&&o.size_in_bytes===a.bytes&&o.digest==="sha256:"+a.sha256&&o.expired===false);
}
const dc=I.observations.detached_commit,dr=JSON.parse(I.observations.detached_receipt);
chk("detached sole-parent commit independently fetched",dc.sha==="700c74fea62921d0a3d4a1d1893c6f7323ad3722"&&dc.parents.length===1&&dc.parents[0].sha===P.expected_branch_head&&dc.tree.sha==="defc0870fca10ea9759e68ff705bed05c25559fb");
chk("detached receipt full identity",pin(I.observations.detached_receipt).blob==="d618dd5894a5aac753634052f646b289bd6e6ff0"&&exact(I.capsule,dr.capsule)&&exact(I.workflow,dr.workflow)&&exact(F["hosted/activation_policy.json"],dr.policy));
chk("author's193-addition tree receipt remains distinct from this static review",dr.tree_verification.changed_paths===193&&dr.tree_verification.packet_leaves===192&&dr.tree_verification.refs_mutated===0&&dr.actual_native===null&&dr.actual_maintenance===null);
chk("prior original capsule and unactivated finding preserved",pin(F["reference/hosted_candidate_v1/capsule.json.txt"]).blob==="c66d3a3227075be37317e7d2878d047221a41c3b"&&P.pre_activation_decoder_finding.prior_unactivated.commit==="f3a8fa18b659d707815205c1c59e4471a6bd04f9");
chk("Env sole owner with no review-side execution",P.execution_owner==="/root/lean_environment"&&M.refs_mutated===0&&P.native_actions_by_preparer===0&&P.ref_mutations_by_preparer===0);
const failed=checks.filter(c=>!c.passed);
return{schema:"p196.root116.hosted-successor.distinct-static-checks.v1",status:failed.length?"STATIC_FINDINGS":"PASS_STATIC_READY_FOR_FIRST_MAINTENANCE",passed:checks.length-failed.length,failed:failed.length,checks,synthetic_fixture_checks:19,python_execution:0,workflow_execution:0,actual_maintenance:"NOT_RUN",native_actions:0,provider_rebuilds:0,provider_replays:0,ref_mutations:0};
}
