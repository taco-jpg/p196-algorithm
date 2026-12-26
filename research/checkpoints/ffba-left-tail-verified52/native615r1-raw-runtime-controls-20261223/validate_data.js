function validateNative615r1(data,H) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),git=t=>H.gitBlobOfText(t,H.utf8);
 const ok=(name,v)=>{checks.push({name,pass:!!v});if(!v)throw Error(name);};
 const pin=(t,p)=>typeof t==="string"&&H.sha256(t)===p.sha256&&git(t)===p.git_blob&&H.utf8(t).length===p.bytes;
 const f=data.files,b=data.baseline,p=JSON.parse(f["target_plan.json"]),old=JSON.parse(b["target_plan.json"]),d=JSON.parse(f["control_delta.json"]);
 const core=JSON.parse(f["core614.json"]),closure=JSON.parse(f["accepted83_closure.json"]),repair=JSON.parse(f["source_repair_delta.json"]),failure=JSON.parse(f["history/native615_original_failure_intake.json"]);
 const source=f[p.target.source_file];
 ok("exact corrected source",pin(source,{sha256:"fefd9e86707e82b5cc25c4cb975d07f45417e2e240b97d8b9328ef8dc66543e6",git_blob:"4f77780ff8cbc49eee13356b4e58fb3add1df50c",bytes:7874}));
 ok("current614 core literal to executed baseline",f["core614.json"]===b["core614.json"]&&H.sha256(f["core614.json"])==="ede0911ecb003507b62ee6627c3d29216ddc7d3d0d6c121e70ef7adadd76c7bf");
 ok("accepted count unchanged614",core.accepted_count===614&&core.pairs.length===614&&p.accepted_catalog_unchanged===614);
 ok("same83 closure bytes and plan pin",f["accepted83_closure.json"]===b["accepted83_closure.json"]&&closure.pairs.length===83&&H.sha256(f["accepted83_closure.json"])===p.authority.closure_sha256);
 ok("same current native authority",f["adopted_authority/current_native_acceptance.json"]===b["adopted_authority/current_native_acceptance.json"]);
 ok("new source not accepted",!core.pairs.some(x=>x.module===p.target.module));
 ok("same complete expected audits",eq(p.target.expected_audits,old.target.expected_audits)&&(source.match(/^#print axioms /gm)||[]).length===3);
 ok("same exact three direct imports",eq(source.split("\n").filter(x=>x.startsWith("import ")),b[p.target.source_file].split("\n").filter(x=>x.startsWith("import "))));
 ok("two precise source replacements",repair.replacements.length===2);
 let fw=b[p.target.source_file];
 for(const r of repair.replacements){ok("source replacement unique "+r.from.slice(0,30),fw.split(r.from).length===2);fw=fw.replace(r.from,r.to);}
 ok("complete source forward",fw===source);
 let inv=source;for(const r of [...repair.replacements].reverse()){ok("source inverse unique "+r.to.slice(0,30),inv.split(r.to).length===2);inv=inv.replace(r.to,r.from);}
 ok("complete source inverse",inv===b[p.target.source_file]);
 ok("four unchanged headers recorded",repair.full_headers.length===4&&repair.full_headers.every(x=>x.unchanged&&source.includes(x.header)&&b[p.target.source_file].includes(x.header)));
 ok("HeadRows and all other source bytes inherited",repair.definition_unchanged===true&&repair.public_audits_unchanged===true&&repair.new_imports===0);
 ok("complete original source retained",f["history/native615_source_fcf0223f.lean.txt"]===b[p.target.source_file]);
 ok("repair peer exact55",H.sha256(f["adopted_peers/seventeen_head_membership_tail_peer.json"])==="cdbfac569a3647cc5c80cd9f8e198ebc8ff4c45eb367173c045486878dc44893");
 const rp=JSON.parse(f["adopted_peers/seventeen_head_membership_tail_peer.json"]);
 ok("independent repair peer no correction",rp.validation.independent_checks===55&&rp.corrections.length===0&&rp.subject.sha256===p.target.source_sha256);
 ok("Root13 authentication adopted",p.target.source_review.root_authentication.root_authentication_checks===13&&p.target.source_review.root_authentication.root_full_peer_files===8);
 ok("prior full204 peer retained",f["adopted_peers/seventeen_head_raw_tail_peer.json"]===b["adopted_peers/seventeen_head_raw_tail_peer.json"]);
 ok("failed original not accepted",failure.status==="COMPILE_FAILED_CHECKER_UNSTARTED_NO_ACCEPTANCE"&&failure.accepted_count_unchanged===614&&failure.run===51965679698&&failure.job===160668773910);
 ok("actual failure compile1 checker unstarted",failure.compile.exit_code===1&&failure.diagnosis.lines.join(",")==="112,116"&&failure.original_result.builder_call_attempts===1&&failure.raw_or_physical_acceptance===false);
 ok("failure intake exact existing custody",H.sha256(f["history/native615_original_failure_intake.json"])===data.failureIntakeSha);
 ok("original console body absent",!Object.keys(f).some(x=>/original615_console|original615.*\.log$/.test(x)));
 const rb=JSON.parse(f["adopted_peers/native615_root_control_review.json"]),cb=JSON.parse(f["history/native615_actual_candidate_binding.json"]);
 ok("executed baseline controls authority623",rb.controls.commit==="d02b931b4647007d8193d1f7d7a58bf7200a9cba"&&rb.controls.total_checks===623);
 ok("actual failed candidate bound",cb.candidate==="65d500acb1821d7251e6a12b2226a8e31be147e7"&&failure.candidate===cb.candidate&&cb.parent===rb.controls.commit);
 ok("actual workflow literal to baseline",data.actualBaselineWorkflow===b["workflow.yml.txt"]);
 for(const r of rb.execution_pins?Object.entries(rb.execution_pins):[])ok("adopted exact baseline pin "+r[0],pin(b[r[0]],r[1]));
 for(const k of d.protected_plan_fields)ok("protected plan "+k,eq(p[k],old[k]));
 for(const k of d.target_unchanged_fields)ok("target fixed interface "+k,eq(p.target[k],old.target[k]));
 ok("exact new branch and owner",p.activation_branch==="ci/ffba-u17-head-r1-fefd-20261223"&&p.owner==="Root");
 ok("fresh work identities",["copy_work_child","runtime_work_child","new_target_work_child"].every(k=>p.paths[k]===old.paths[k].replace("native615","native615r1")));
 ok("plan complete forward",data.applyHunks(b["target_plan.json"],d.plan_line_hunks,false)===f["target_plan.json"]);
 ok("plan complete inverse",data.applyHunks(f["target_plan.json"],d.plan_line_hunks,true)===b["target_plan.json"]);
 ok("only harness2/runtime0/workflow3 mapping groups",eq(d.whole_file_code_mappings.map(x=>x.replacements.length),[2,0,3]));
 for(const m of d.whole_file_code_mappings){
  let x=b[m.path];for(const r of m.replacements){ok("mapping multiplicity "+m.path+" "+r.from.slice(0,20),x.split(r.from).length-1===r.occurrences);x=x.split(r.from).join(r.to);}
  ok("whole forward "+m.path,x===f[m.path]);x=f[m.path];for(const r of [...m.replacements].reverse())x=x.split(r.to).join(r.from);
  ok("whole inverse "+m.path,x===b[m.path]);
  ok("complete line forward "+m.path,data.applyHunks(b[m.path],m.line_hunks,false)===f[m.path]);
  ok("complete line inverse "+m.path,data.applyHunks(f[m.path],m.line_hunks,true)===b[m.path]);
 }
 for(const r of d.unchanged_files)ok("unchanged file "+r.path,f[r.path]===b[r.path]&&pin(f[r.path],r));
 for(const r of d.changed_files)ok("changed pins "+r.path,pin(b[r.path],r.old)&&pin(f[r.path],r.current));
 for(const r of d.new_files)ok("new metadata pin "+r.path,pin(f[r.path],r));
 ok("README changed before validation",d.changed_files.some(x=>x.path==="README.md")&&!d.unchanged_files.some(x=>x.path==="README.md")&&f["README.md"]===data.frozenREADME);
 for(const n of ["restore_runtime36.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py","validate_static.py"])ok("execution mechanism unchanged "+n,f[n]===b[n]);
 const manifest=JSON.parse(f["controls_manifest.json"]);
 for(const r of manifest.files)ok("execution manifest "+r.path,pin(f[r.path],r));
 ok("unchanged Python syntax preflight list",eq(manifest.python_asts,JSON.parse(b["controls_manifest.json"]).python_asts));
 const cp=JSON.parse(f["copy227_attachment.json"]);
 ok("provider still227/historical607",p.copy_input.selected_pairs===227&&p.reuse_history.copy_selection_expansion===0&&cp.historical_core_sha256==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
 ok("same19 provider files",cp.files.length===19&&data.actualCopyRows.length===19);
 for(const r of cp.files)ok("actual sibling "+r.path,pin(data.copyFiles[r.path],r)&&data.actualCopyRows.some(x=>x.path.endsWith("/native611-retained-byte-transport-20261223/"+r.path)&&x.git_blob===r.git_blob&&x.bytes===r.bytes));
 const wi=JSON.parse(f["inherited_workflow_inventory.json"]),oi=JSON.parse(b["inherited_workflow_inventory.json"]);
 ok("actual56 workflows",wi.files.length===56&&data.actualWorkflows.length===56&&oi.files.length===55);
 for(const r of wi.files)ok("actual inherited workflow "+r.path,data.actualWorkflows.some(x=>x.path===r.path&&x.sha===r.git_blob&&x.size===r.bytes));
 ok("old55 workflow identities literal",oi.files.every(r=>wi.files.some(x=>eq(x,r))));
 ok("only original615 active workflow was added",wi.files.filter(r=>!oi.files.some(x=>x.path===r.path)).length===1&&wi.files.some(r=>r.path===".github/workflows/ffba-u17-head-native615.yml"&&r.git_blob===git(b["workflow.yml.txt"])));
 ok("added-only control lineage",data.lineage.status==="ahead"&&data.lineage.total_commits===4&&data.lineage.files.every(x=>x.status==="added")&&!data.lineage.too_large);
 ok("all executable baseline paths preserved by lineage",!data.lineage.files.some(x=>x.filename.startsWith("research/checkpoints/ffba-left-tail-verified52/native615-raw-runtime-controls-20261223/")));
 const wf=f["workflow.yml.txt"];
 ok("exact retry manifest pin",wf.includes("--manifest-sha "+H.sha256(f["controls_manifest.json"])));
 ok("single-attempt retry branch guard",wf.includes("github.ref == 'refs/heads/"+p.activation_branch+"'")&&wf.includes("github.run_attempt == 1"));
 ok("actual always-run retention",wf.includes("if: always()")&&wf.includes("include-hidden-files: true")&&wf.includes("retention-days: 90"));
 ok("retained sparse sibling and controls",wf.includes("native615r1-raw-runtime-controls-20261223")&&wf.includes("native611-retained-byte-transport-20261223"));
 ok("exact read-only workflow permissions",wf.includes("  contents: read\n  actions: read")&&wf.includes("persist-credentials: false"));
 ok("complete new work retention",["p196_native615r1_preflight","p196_native615r1_original38_copy227","p196_native615r1_runtime36_restore","p196_native615r1_raw_target"].every(x=>wf.includes(x)));
 ok("no active file or new provider",Object.keys(f).every(x=>!x.startsWith(".github/")&&!x.startsWith("provider/")));
 ok("local guard remains intact",f["README.md"].includes("memory does not meet")&&p.resources.guards_changed===false);
 const hist=JSON.parse(f["preparation_history.json"]);
 ok("no native ref or old log actions",Object.values(hist.execution).every(x=>x===0));
 return {schema:"p196-native615r1-control-data-validation/v1",status:"PASS",checks:checks.length,all_passed:true,
 current_accepted_count:614,source_sha256:p.target.source_sha256,accepted_inputs:83,inherited_workflows:56,
 scope:"Exact source repair, strict executable delta and current path/authority bindings only. No native, accepted replay, original log or ref action.",
 checks_detail:checks};
}
