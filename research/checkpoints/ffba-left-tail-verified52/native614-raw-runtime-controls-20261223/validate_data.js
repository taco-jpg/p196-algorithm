function validateNative614(data,H) {
 const checks=[], eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),json=x=>JSON.stringify(x,null,2)+"\n",git=t=>H.gitBlobOfText(t,H.utf8);
 const ok=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error(name);};
 const f=data.files,b=data.baseline,plan=JSON.parse(f["target_plan.json"]),oldPlan=JSON.parse(b["target_plan.json"]),core=JSON.parse(f["core613.json"]),closure=JSON.parse(f["accepted81_closure.json"]),delta=JSON.parse(f["control_delta.json"]);
 ok("current613 exact bytes",H.sha256(f["core613.json"])==="4d286d3013aa950c3b2a2e217248abc7c050cf6c0533a47100cfc328ff19d6bd"&&H.utf8(f["core613.json"]).length===261816);
 ok("current613 authority count",core.accepted_count===613&&core.pairs.length===613);
 ok("current613 full original intake exact",H.sha256(f["adopted_authority/current_native_acceptance.json"])==="3768d67f41af487cd010c4fe6707def333d9aaf2af8e106fa788c63eb8c940f1");
 ok("raw source exact pin",H.sha256(f[plan.target.source_file])==="bbfcbba5b7b369b35201898854077778178090c68dd07c3bca94b05c2b20a71f"&&git(f[plan.target.source_file])==="6c0423aae750c809614b88bf01bc7d1047c7579a"&&H.utf8(f[plan.target.source_file]).length===7137);
 ok("one exact audit",eq(plan.target.expected_audits,["UniformCapLeftTailDynamics.PhaseFiftyThreeSevenSmallThirdRaw.phase53_seven_small_third_impossible"]));
 ok("one source audit command",(f[plan.target.source_file].match(/^#print axioms /gm)||[]).length===1);
 ok("raw source unchanged from adopted author",f[plan.target.source_file]===data.source);
 ok("raw direct imports literal",eq(plan.target.direct_imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond","Lean.PrivateName"]));
 ok("target absent from current catalog",!core.pairs.some(x=>x.module===plan.target.module));
 ok("tail full extraction peer exact",H.sha256(f["adopted_peers/k7_small_third_raw_tail_peer.json"])==="30fd22a72c6650c606c87f7f71f813dbe4e20152348e90254f5626cad9b9e46a");
 ok("root original independent peer exact",H.sha256(f["adopted_peers/original_k7_two_root_peer.json"])==="a724ed252bbc3ef47d7ccb52a41ca830fb9865933c523d99b9737a3640218265");
 ok("root27 authentication adopted",plan.target.source_review.root_authentication.root_authentication_checks===27&&plan.target.source_review.root_authentication.root_full_peer_files===17);
 ok("source review no native credit",plan.target.source_review.native_executed===false);
 ok("eightyone pairs literal to author",closure.pairs.length===81&&eq(closure.pairs,data.authorClosure.pairs));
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
 ok("complete project import closure",needed.size===81&&closure.pairs.every(x=>needed.has(x.module)));
 ok("source author context retained",closure.source_authority_history.original_author_context===612);
 ok("current closure authority",closure.authority.accepted_count===613&&closure.authority.core_sha256===H.sha256(f["core613.json"]));
 ok("closure plan pin",plan.authority.closure_sha256===H.sha256(f["accepted81_closure.json"])&&plan.authority.closure_git_blob===git(f["accepted81_closure.json"]));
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
 ok("all54 workflows unchanged",data.workflowRows.length===54&&data.actualWorkflows.length===54);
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
 ok("runtime/work/provider retained",["p196_native614_preflight","p196_native614_original38_copy227","p196_native614_runtime36_restore","p196_native614_raw_target","native611-retained-byte-transport-20261223"].every(x=>wf.includes(x)));
 ok("exact workflow permissions",wf.includes("  contents: read\n  actions: read")&&wf.includes("persist-credentials: false"));
 ok("no provider expansion",!Object.keys(f).some(x=>x.startsWith("provider/")));
 ok("no changed source during authority advance",JSON.parse(f["preparation_history.json"]).source_unchanged_during_authority_update===true);
 ok("authority outcome confirmed",JSON.parse(f["preparation_history.json"]).authority_outcome_confirmed===true);
 ok("local resource distinction preserved",f["README.md"].includes("memory does not meet")&&f["README.md"].includes("unchanged"));
 return {schema:"p196-native614-control-data-validation/v1",status:"PASS",checks:checks.length,all_passed:true,accepted_count:613,target:plan.target.module,source_sha256:plan.target.source_sha256,accepted_inputs:81,copy227_unchanged:true,inherited_workflows:54,scope:"Static data and exact byte/forward-inverse binding only; no compiler, checker or ref action.",checks_detail:checks};
}
