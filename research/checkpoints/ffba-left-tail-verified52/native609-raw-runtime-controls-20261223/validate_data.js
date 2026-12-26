
const checks=[];
function check(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const F=inputs.current,O=inputs.original,D=JSON.parse(F["control_delta.json"]),P=JSON.parse(F["target_plan.json"]),OP=JSON.parse(O["target_plan.json"]);
const M=JSON.parse(F["controls_manifest.json"]);
for(const row of M.files){
 check("input bytes "+row.path,H.utf8(F[row.path]).length===row.bytes);
 check("input SHA256 "+row.path,H.sha256(F[row.path])===row.sha256);
 check("input Git blob "+row.path,H.gitBlobOfText(F[row.path],H.utf8)===row.git_blob);
}
check("fifteen explicit execution inputs",M.files.length===15);
for(const path of ["validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py"])
 check("unchanged complete execution source "+path,F[path]===O[path]);
let inverse=F["run_raw_target.py"];
for(const row of [...D.harness].reverse()){
 check("one exact harness successor span "+row.before.split("\n")[0],inverse.split(row.after).length-1===1);
 inverse=inverse.replace(row.after,row.before);
}
check("complete harness inverse",inverse===O["run_raw_target.py"]);
check("seven harness substitutions only",D.harness.length===7);
check("explicit current plan pin",F["run_raw_target.py"].includes('PLAN_SHA = "'+H.sha256(F["target_plan.json"])+'"'));
check("explicit current608 core pin",F["run_raw_target.py"].includes('CORE_SHA = "'+P.authority.core_sha256+'"'));
check("explicit historical provider core pin",F["run_raw_target.py"].includes('COPY_CORE_SHA = "cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"'));
let rinverse=F["restore_runtime36.py"];
for(const row of [...D.runtime_wrapper].reverse()){
 check("one runtime metadata replacement",rinverse.split(row.after).length-1===1);
 rinverse=rinverse.replace(row.after,row.before);
}
check("complete runtime inverse",rinverse===O["restore_runtime36.py"]);
let winverse=F["workflow.yml.txt"];
for(const row of [...D.workflow].reverse()){
 check("exact workflow substitution count "+row.before,winverse.split(row.after).length-1===row.occurrences);
 winverse=winverse.replaceAll(row.after,row.before);
}
check("complete workflow inverse",winverse===O["workflow.yml.txt"]);
check("workflow exact current manifest pin",F["workflow.yml.txt"].includes(H.sha256(F["controls_manifest.json"])));
check("fresh reserved609 branch",P.activation_branch==="ci/ffba-phase48-nine-052c-20261223"&&F["workflow.yml.txt"].includes("refs/heads/"+P.activation_branch));
check("inactive workflow file only",!Object.keys(F).some(p=>p.startsWith(".github/")));
for(const key of ["copy_input","runtime","builder","resources","acceptance"])check("unchanged complete plan section "+key,same(P[key],OP[key]));
check("same direct imports",same(P.target.direct_imports,OP.target.direct_imports));
check("same original result protections",same(P.result_rules,OP.result_rules));
check("current catalog608",P.accepted_catalog_unchanged===608);
check("new target exact source",H.sha256(F[P.target.source_file])===P.target.source_sha256&&H.utf8(F[P.target.source_file]).length===5851);
check("new target only public audit",same(P.target.expected_audits,["UniformCapLeftTailDynamics.PhaseFortyEightNineExclusionRaw.phase48_nine_one_impossible"]));
check("new full extraction peer pin",H.sha256(F[P.target.source_review.path])===P.target.source_review.sha256);
check("exact current core bytes",H.sha256(F["core608.json"])===P.authority.core_sha256);
check("exact closure bytes",H.sha256(F["accepted81_closure.json"])===P.authority.closure_sha256);
check("same81 ordered tuples",same(JSON.parse(F["accepted81_closure.json"]).pairs,JSON.parse(O["accepted81_closure.json"]).pairs));
check("same copy input manifest",M.copy_input_manifest_sha256===P.copy_input.input_manifest_sha256);
check("unchanged AST source list",same(M.python_asts,JSON.parse(O["controls_manifest.json"]).python_asts));
check("current608 authority adopted",H.sha256(F["adopted_authority/native608_acceptance.json"])===P.authority.original608_acceptance_sha256);
check("current608 full controls peer adopted",H.sha256(F["adopted_peers/native608_controls_tail_peer.json"])===P.reuse_history.independent_controls_peer_sha256);
const wf=F["workflow.yml.txt"],timeouts=[...wf.matchAll(/^        timeout-minutes: (\d+)$/gm)].map(x=>Number(x[1]));
check("six step timeouts exact",same(timeouts,[10,5,10,25,45,15]));
check("110 minutes within120",timeouts.reduce((a,b)=>a+b,0)===110&&wf.includes("    timeout-minutes: 120\n"));
check("always-run originals retention",wf.includes("        if: always()\n"));
check("single attempt guard",wf.includes("github.run_attempt == 1"));
check("read-only workflow permissions",wf.includes("permissions:\n  contents: read\n  actions: read\n"));
check("credential persistence false",wf.includes("persist-credentials: false"));
check("pinned checkout",wf.includes("actions/checkout@11d5960a326750d5838078e36cf38b85af677262"));
check("pinned upload",wf.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
for(const path of ["p196_native609_preflight",P.paths.copy_work_child,P.paths.runtime_work_child,P.paths.new_target_work_child])
 check("retained fresh work directory "+path,wf.includes("$"+"{{ runner.temp }}/"+path));
check("fixed installer root unchanged",P.runtime.root==="/dev/shm/p196-native-runtime36");
check("no unresolved plan placeholder",!F["run_raw_target.py"].includes("PENDING_ROOT_FIXED_SOURCE_PLAN"));
check("historical copy directory unchanged",P.copy_input.packet_directory==="native608-retained-byte-transport-20261223");
return {schema:"p196-native609-control-author-data-validation/v1",status:"PASS_SOURCE_DATA_ONLY",checks_count:checks.length,checks,python_asts_executed:false,native_calls:0,payload_calls:0,workflow_or_ref_activation:false};
