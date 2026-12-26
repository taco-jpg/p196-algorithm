function validateNative610(files, copyFiles, workflows, parent) {
  const checks=[];
  function check(name,ok){checks.push({name,pass:Boolean(ok)});if(!ok)throw Error(name);}
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const parse=p=>JSON.parse(files[p]);
  const pin=t=>({bytes:utf8(t).length,sha256:sha256(t),git_blob:gitBlobOfText(t,utf8)});
  const plan=parse("target_plan.json"),delta=parse("control_delta.json"),core=parse("core609.json"),closure=parse("accepted82_closure.json");
  const authority=new Map(core.pairs.map((r,i)=>[r.module,{row:r,ordinal:i+1}]));
  const spec=JSON.parse(copyFiles["copy226_spec.json"]),selected=new Map(spec.pairs.map(r=>[r.module,r]));
  check("exact current609 core",sha256(files["core609.json"])==="e918f9369ffbe3dbfcf2fe690f8ca42876780e941760404566bc251055589245");
  check("current609 cardinality",core.accepted_count===609&&core.pairs.length===609&&authority.size===609);
  check("Root exact closure82",sha256(files["accepted82_closure.json"])==="6b917af100050b4db457e102bd869a6862650cc72b58ab32a0e37d7e750401ef"&&closure.pairs.length===82);
  check("current609 closure authority",closure.authority.accepted_count===609&&closure.authority.core_sha256===sha256(files["core609.json"]));
  check("old81 ordered tuples literal",equal(closure.pairs.filter(r=>r.accepted_ordinal!==300),parse("history/native609_accepted81_closure.json").pairs));
  check("only one added300",closure.pairs.filter(r=>r.accepted_ordinal===300).length===1);
  const emitted=new Set();let topological=true;
  for(const r of closure.pairs){
    const a=authority.get(r.module),c=selected.get(r.module);
    check("current and copied tuple "+r.module,a&&c&&r.accepted_ordinal===a.ordinal&&["source_sha256","object_sha256","imports"].every(k=>equal(r[k],a.row[k])&&equal(r[k],c[k])));
    topological=topological&&!emitted.has(r.module)&&r.imports.every(n=>!n.startsWith("P196.")||emitted.has(n));emitted.add(r.module);
  }
  check("complete topological order",topological);
  const reachable=new Set(),pending=[...plan.target.direct_imports];let unknown=false;
  while(pending.length){const n=pending.pop();if(!n.startsWith("P196.")||reachable.has(n))continue;const a=authority.get(n);if(!a){unknown=true;break;}reachable.add(n);pending.push(...a.row.imports);}
  check("exact82 project closure",!unknown&&reachable.size===82&&[...reachable].every(n=>emitted.has(n)));
  check("maximum ordinal445",Math.max(...closure.pairs.map(r=>r.accepted_ordinal))===445);
  check("new target absent",!authority.has(plan.target.module));
  check("prior raw608 and609 objects unused",closure.pairs.every(r=>r.accepted_ordinal<608));
  const source=files[plan.target.source_file];
  check("exact raw source4912",sha256(source)==="0ae0c9f91eb55dce113518ff088fdf2dbb13520752afa4ca5ca68c9b02fa1fdf"&&utf8(source).length===4912);
  const imports=[...source.matchAll(/^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/gm)].map(m=>m[1]);
  const auditNames=[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  check("literal audit namespaces",source.includes("namespace UniformCapLeftTailDynamics\n")&&source.includes("namespace PhaseFortySixNineObstructionRaw\n"));
  const audits=auditNames.map(n=>n.includes(".")?n:"UniformCapLeftTailDynamics.PhaseFortySixNineObstructionRaw."+n);
  check("exact direct imports",equal(imports,plan.target.direct_imports)&&equal(imports,closure.subject.direct_imports));
  check("one expected audit",audits.length===1&&equal(audits,plan.target.expected_audits)&&equal(audits,closure.subject.expected_audits));
  check("4M heartbeat option",source.includes("set_option maxHeartbeats 4000000"));
  const adopted={
    "adopted_peers/raw_env_extraction_peer.json":"ccec751bf2271185c2559ba9abdeaddbf3a70aee6cecb911ffb4b090b1618dff",
    "adopted_peers/copy226_root_peer.json":"269c979cb048cf246bdeb4ab4a9553fb0f50299334a3bc03e1ad24f1af34197e",
    "adopted_peers/native609_root_control_delta_review.json":"02472b46980c04081d20c956d94a5db4749ecefb19ea09b3748f310e38a6fa6f",
    "adopted_authority/native609_acceptance.json":"0e282925a7c7a4702fabdb0c75a36cb1184a838e2df5d10e906f10ff0fdc8d2c"
  };
  for(const [p,h]of Object.entries(adopted))check("literal adopted report "+p,sha256(files[p])===h);
  check("published609 acceptance",parse("adopted_authority/native609_acceptance.json").accepted_after===609);
  check("fixed copy226 inputs",sha256(copyFiles["copy_input_manifest.json"])===plan.copy_input.input_manifest_sha256&&sha256(copyFiles["copy_original38_226.py"])===plan.copy_input.script_sha256&&sha256(copyFiles["copy226_spec.json"])===plan.copy_input.spec_sha256);
  check("selected226 cardinality",spec.pair_count===226&&spec.pairs.length===226&&selected.size===226);
  check("historical607 copy core",sha256(copyFiles["core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
  check("unchanged original38 ZIP",spec.artifact.id===17868812239&&spec.artifact.sha256===plan.copy_input.zip_sha256&&spec.artifact.size_in_bytes===200608910);
  const binding=parse("copy226_publication_binding.json");
  check("fixed copy226 commit",binding.commit==="1ae27b7fbdabe435a4fce7c8d7f96bc664a88554");
  check("23 exact attachment files",Object.keys(copyFiles).length===23&&binding.files.length===23);
  for(const r of binding.files){const p=pin(copyFiles[r.path]);check("copy226 publication "+r.path,p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob);}
  function inverse(current,old,part){
    let s=current;
    for(const r of [...part.substitutions].reverse()){check("inverse occurrence "+r.to.slice(0,70),s.split(r.to).length-1===r.count);s=s.split(r.to).join(r.from);}
    check("whole source inverse "+part.baseline_sha256,s===old&&sha256(old)===part.baseline_sha256&&sha256(current)===part.current_sha256);
  }
  inverse(files["run_raw_target.py"],files["history/native609_harness.py.txt"],delta.harness);
  inverse(files["restore_runtime36.py"],files["history/native609_runtime_restore.py.txt"],delta.runtime);
  inverse(files["workflow.yml.txt"],files["history/native609_workflow.yml.txt"],delta.workflow);
  check("13 harness and1 runtime and8 workflow substitutions",delta.harness.substitutions.length===13&&delta.runtime.substitutions.length===1&&delta.workflow.substitutions.length===8);
  let f=files["history/native609_target_plan.json"].split("\n"),r=files["target_plan.json"].split("\n");
  for(const h of [...delta.plan.text_hunks].reverse()){f.splice(h.old_start_line,h.old_lines.length,...h.new_lines);r.splice(h.new_start_line,h.new_lines.length,...h.old_lines);}
  check("whole plan forward exact",f.join("\n")===files["target_plan.json"]);
  check("whole plan inverse exact",r.join("\n")===files["history/native609_target_plan.json"]);
  const oldPlan=parse("history/native609_target_plan.json");
  for(const n of ["runtime","resources","builder","acceptance"])check("unchanged operational plan "+n,equal(plan[n],oldPlan[n]));
  const mechanisms={
    "validate_static.py":"4926399191fbb2a352f0da4a96e5b65400cd5d481a6b59def3b78e61a22184bd",
    "trusted_build.py":"28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00",
    "install_runtime36.py":"90c197db9b646eca087f6818c67297eee556dbf9ba9eee346520de3dfd6e844d",
    "historical_inventory_downloader.py":"904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"
  };
  for(const [p,h]of Object.entries(mechanisms))check("unchanged mechanism "+p,sha256(files[p])===h);
  const manifest=parse("controls_manifest.json");
  check("19 execution inputs",manifest.files.length===19);
  for(const r of manifest.files){const p=pin(files[r.path]);check("execution input "+r.path,p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob);}
  const wf=files["workflow.yml.txt"];
  check("embedded current manifest",wf.includes("--manifest-sha "+sha256(files["controls_manifest.json"])));
  check("exact reserved branch",wf.includes("ci/ffba-phase46-nine-0ae0-20261223")&&plan.activation_branch==="ci/ffba-phase46-nine-0ae0-20261223");
  const times=[...wf.matchAll(/^        timeout-minutes: (\d+)$/gm)].map(m=>Number(m[1]));
  check("110 minutes within120",equal(times,[10,5,10,25,45,15])&&times.reduce((a,b)=>a+b,0)===110&&wf.includes("    timeout-minutes: 120"));
  check("always-run full retention",wf.includes("        if: always()")&&wf.includes("include-hidden-files: true")&&wf.includes("compression-level: 0")&&wf.includes("retention-days: 90"));
  check("fixed official actions",wf.includes("actions/checkout@11d5960a326750d5838078e36cf38b85af677262")&&wf.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
  check("attempt1 exact checkout",wf.includes("github.run_attempt == 1")&&wf.includes("ref: \u0024{{ github.sha }}")&&wf.includes("persist-credentials: false"));
  check("actual new sparse siblings",wf.includes("native610-raw-runtime-controls-20261223")&&wf.includes("native610-retained-byte-transport-20261223")&&plan.copy_input.packet_directory==="native610-retained-byte-transport-20261223");
  check("fresh610 work names",Object.values(plan.paths).filter(v=>typeof v==="string"&&v.startsWith("p196_")).every(v=>v.startsWith("p196_native610_")));
  check("new copy226 consumer",!files["run_raw_target.py"].includes("copy_original38_225.py")&&!wf.includes("copy_original38_225.py"));
  check("COPY_CORE_SHA607 unchanged",files["run_raw_target.py"].includes('COPY_CORE_SHA = "cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"'));
  const inv=parse("inherited_workflow_inventory.json");
  check("successful609 actual parent",parent.sha===inv.parent_commit&&parent.commit.tree.sha===inv.parent_tree);
  check("all48 workflow identities",inv.files.length===48&&workflows.length===48&&inv.files.every(r=>workflows.some(w=>w.path===r.path&&w.sha===r.git_blob&&w.size===r.bytes)));
  check("old609 active workflow exact",inv.files.some(r=>r.path===".github/workflows/ffba-phase48-nine-native609.yml"&&r.git_blob===gitBlobOfText(files["history/native609_workflow.yml.txt"],utf8)));
  check("inactive publication paths",Object.keys(files).every(p=>!p.startsWith(".github/"))&&Object.keys(copyFiles).every(p=>!p.startsWith(".github/")));
  return {schema:"p196-native610-source-delta-data-validation/v1",status:"PASS",checks:checks.length,all_pass:true,items:checks,
    current_catalog:609,closure_pairs:82,provider_catalog:607,provider_pairs:226,source_sha256:sha256(source),plan_sha256:sha256(files["target_plan.json"]),harness_sha256:sha256(files["run_raw_target.py"]),runtime_wrapper_sha256:sha256(files["restore_runtime36.py"]),execution_manifest_sha256:sha256(files["controls_manifest.json"]),workflow_sha256:sha256(wf),inherited_workflows:48,
    python_imports:0,python_asts_executed:0,compiler_calls:0,checker_calls:0,payload_calls:0,original_log_reads:0,active_workflow_or_ref_actions:0,
    scope:"Exact new data and complete baseline inverses only. Prior source reviews and original609 acceptance are adopted without rerunning them."};
}
