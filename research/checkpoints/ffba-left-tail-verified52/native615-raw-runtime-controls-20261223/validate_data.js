function validateNative615(data,H) {
 const checks=[], eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),json=x=>JSON.stringify(x,null,2)+"\n",git=t=>H.gitBlobOfText(t,H.utf8);
 const ok=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error(name);};
 const f=data.files,b=data.baseline,plan=JSON.parse(f["target_plan.json"]),oldPlan=JSON.parse(b["target_plan.json"]),core=JSON.parse(f["core614.json"]),closure=JSON.parse(f["accepted83_closure.json"]),delta=JSON.parse(f["control_delta.json"]);
 ok("current614 exact bytes",H.sha256(f["core614.json"])==="ede0911ecb003507b62ee6627c3d29216ddc7d3d0d6c121e70ef7adadd76c7bf"&&H.utf8(f["core614.json"]).length===262239);
 ok("current614 authority count",core.accepted_count===614&&core.pairs.length===614);
 ok("current614 full original intake exact",H.sha256(f["adopted_authority/current_native_acceptance.json"])==="825ad418e0e1d6507d372a0217a167a0c477545297f50492fa8a7f32ecabefc1");
 ok("raw source exact pin",H.sha256(f[plan.target.source_file])==="fcf0223ffbedee2ff13a526750386060cb1d6c30c404cbdcf06fdafb9aff4728"&&git(f[plan.target.source_file])==="3a6dacc97f37d6d5a1a050cb0abf2a572488fd01"&&H.utf8(f[plan.target.source_file]).length===7928);
 ok("three exact audits",eq(plan.target.expected_audits,["UniformCapLeftTailDynamics.PhaseFiftyTwoSeventeenHeadRaw.wordOne_cons_factor","UniformCapLeftTailDynamics.PhaseFiftyTwoSeventeenHeadRaw.phase52_head_rows","UniformCapLeftTailDynamics.PhaseFiftyTwoSeventeenHeadRaw.phase52_five_tail"]));
 ok("three source audit commands",(f[plan.target.source_file].match(/^#print axioms /gm)||[]).length===3);
 ok("raw source unchanged from adopted author",f[plan.target.source_file]===data.source);
 ok("raw direct imports literal",eq(plan.target.direct_imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond","P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts","Lean.PrivateName"]));
 ok("target absent from current catalog",!core.pairs.some(x=>x.module===plan.target.module));
 ok("tail full source math API peer exact",H.sha256(f["adopted_peers/seventeen_head_raw_tail_peer.json"])==="2fa298ca367628787e9fe13b1d1654c35c7a16ba85ebcb65f00371c64ebde1a2");
 ok("root17 authentication adopted",plan.target.source_review.root_authentication.root_authentication_checks===17&&plan.target.source_review.root_authentication.root_full_peer_files===8);
 ok("source review no native credit",plan.target.source_review.native_executed===false);
 ok("eightythree pairs literal to author",closure.pairs.length===83&&eq(closure.pairs,data.authorClosure.pairs));
 const byModule=new Map(core.pairs.map((x,i)=>[x.module,{...x,ordinal:i+1}]));
 const selected=new Map(JSON.parse(data.copyFiles["copy227_spec.json"]).pairs.map(x=>[x.module,x]));
 let max=0;
 for(const pair of closure.pairs){
  const c=byModule.get(pair.module),s=selected.get(pair.module);
  ok("current tuple "+pair.module,!!c&&["module","imports","source_sha256","object_sha256"].every(k=>eq(pair[k],c[k])));
  ok("copy227 tuple "+pair.module,!!s&&s.source_sha256===pair.source_sha256&&s.object_sha256===pair.object_sha256);
  max=Math.max(max,c.ordinal);
 }
 ok("maximum accepted ordinal445",max===445);
 const needed=new Set();function visit(m){if(!m.startsWith("P196."))return;ok("accepted reachable import "+m,byModule.has(m));if(needed.has(m))return;needed.add(m);for(const x of byModule.get(m).imports)visit(x);}
 for(const m of plan.target.direct_imports)visit(m);
 ok("complete project import closure",needed.size===83&&closure.pairs.every(x=>needed.has(x.module)));
 ok("source current614 author context retained",closure.authority.accepted_count===614&&closure.authority.acceptance_commit==="0e0cced1c4187a368dc22d7c8f779457e7f69860");
 ok("current closure authority",closure.authority.accepted_count===614&&closure.authority.sha256===H.sha256(f["core614.json"]));
 ok("closure plan pin",plan.authority.closure_sha256===H.sha256(f["accepted83_closure.json"])&&plan.authority.closure_git_blob===git(f["accepted83_closure.json"]));
 for(const key of ["owner","copy_input","runtime","builder","resources","acceptance"])ok("unchanged protected plan "+key,eq(plan[key],oldPlan[key]));
 ok("historical607 provider core fixed",plan.reuse_history.historical_copy_provider_core_sha256==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
 ok("provider selection unchanged227",plan.copy_input.selected_pairs===227&&plan.reuse_history.copy_selection_expansion===0);
 for(const row of data.copyRows){
  const t=data.copyFiles[row.path];
  ok("copy227 byte pin "+row.path,typeof t==="string"&&git(t)===row.git_blob&&H.sha256(t)===row.sha256&&H.utf8(t).length===row.bytes);
  ok("copy227 actual current sibling "+row.path,data.actualCopyRows.some(x=>x.path.endsWith("/native611-retained-byte-transport-20261223/"+row.path)&&x.git_blob===row.git_blob&&x.bytes===row.bytes));
 }
 ok("exact19 provider files",data.copyRows.length===19&&data.actualCopyRows.length===19);
 for(const row of data.workflowRows)ok("inherited workflow "+row.path,data.actualWorkflows.some(x=>x.path===row.path&&x.sha===row.git_blob&&x.size===row.bytes));
 ok("all55 workflows unchanged",data.workflowRows.length===55&&data.actualWorkflows.length===55);
 ok("no active workflow in packet",Object.keys(f).every(x=>!x.startsWith(".github/")));
 for(const mapping of delta.whole_file_code_mappings){
  let fw=b[mapping.path];
  for(const x of mapping.replacements){ok("mapping count "+mapping.path+" "+x.from.slice(0,30),fw.split(x.from).length-1===x.occurrences);fw=fw.split(x.from).join(x.to);}
  ok("whole forward "+mapping.path,fw===f[mapping.path]);
  let inv=f[mapping.path];for(const x of [...mapping.replacements].reverse())inv=inv.split(x.to).join(x.from);
  ok("whole inverse "+mapping.path,inv===b[mapping.path]);
  ok("line forward "+mapping.path,data.applyHunks(b[mapping.path],mapping.line_hunks,false)===f[mapping.path]);
  ok("line inverse "+mapping.path,data.applyHunks(f[mapping.path],mapping.line_hunks,true)===b[mapping.path]);
 }
 ok("exact mapping counts6/1/7",eq(delta.whole_file_code_mappings.map(x=>x.replacements.length),[6,1,7]));
 for(const x of delta.unchanged_files)ok("unchanged file "+x.path,f[x.path]===b[x.path]&&H.sha256(f[x.path])===x.sha256);
 for(const x of delta.changed_files)ok("changed exact pin "+x.path,H.sha256(b[x.path])===x.old.sha256&&H.sha256(f[x.path])===x.current.sha256);
 ok("README explicitly changed",delta.changed_files.some(x=>x.path==="README.md")&&!delta.unchanged_files.some(x=>x.path==="README.md"));
 const manifest=JSON.parse(f["controls_manifest.json"]);
 for(const x of manifest.files)ok("execution pin "+x.path,H.sha256(f[x.path])===x.sha256&&git(f[x.path])===x.git_blob&&H.utf8(f[x.path]).length===x.bytes);
 ok("AST preflight list literal",eq(manifest.python_asts,JSON.parse(b["controls_manifest.json"]).python_asts));
 ok("preflight script unchanged",f["validate_static.py"]===b["validate_static.py"]);
 ok("trusted builder unchanged",f["trusted_build.py"]===b["trusted_build.py"]);
 ok("installer unchanged",f["install_runtime36.py"]===b["install_runtime36.py"]);
 ok("downloader unchanged",f["historical_inventory_downloader.py"]===b["historical_inventory_downloader.py"]);
 const wf=f["workflow.yml.txt"];
 ok("workflow exact preflight manifest",wf.includes("--manifest-sha "+H.sha256(f["controls_manifest.json"])));
 ok("actual always-run retention",wf.includes("if: always()")&&wf.includes("include-hidden-files: true")&&wf.includes("retention-days: 90"));
 ok("exact branch guard",wf.includes("github.ref == 'refs/heads/"+plan.activation_branch+"'")&&wf.includes("github.run_attempt == 1"));
 ok("runtime/work/provider retained",["p196_native615_preflight","p196_native615_original38_copy227","p196_native615_runtime36_restore","p196_native615_raw_target","native611-retained-byte-transport-20261223"].every(x=>wf.includes(x)));
 ok("exact workflow permissions",wf.includes("  contents: read\n  actions: read")&&wf.includes("persist-credentials: false"));
 ok("no provider expansion",!Object.keys(f).some(x=>x.startsWith("provider/")));
 ok("no changed source during authority advance",JSON.parse(f["preparation_history.json"]).source_unchanged_during_authority_update===true);
 ok("authority outcome confirmed",JSON.parse(f["preparation_history.json"]).authority_outcome_confirmed===true);
 ok("local resource distinction preserved",f["README.md"].includes("memory does not meet")&&f["README.md"].includes("unchanged"));
 return {schema:"p196-native615-control-data-validation/v1",status:"PASS",checks:checks.length,all_passed:true,accepted_count:614,target:plan.target.module,source_sha256:plan.target.source_sha256,accepted_inputs:83,copy227_unchanged:true,inherited_workflows:55,scope:"Static data and exact byte/forward-inverse binding only; no compiler, checker or ref action.",checks_detail:checks};
}
