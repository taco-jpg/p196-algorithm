
function verifyRootFence2Control(data,H){
 const F=data.files,old=data.priorFiles,raw=data.raw,tree=data.tree,diff=data.diff;
 const records=[],C=(check,passed,detail)=>{const row={check,passed:!!passed};if(!passed)row.detail=detail;records.push(row);};
 const J=n=>JSON.parse(F[n]),eq=(a,b)=>H.canon(a)===H.canon(b),fp=(p)=>H.fingerprint(F[p]);
 const map=J("BODY_BINDINGS.json"),pins=J("gate_pins.json"),oldPins=JSON.parse(old["gate_pins.json"]),req=J("CONTROL_REVIEW_REQUIREMENTS.json"),am=J("FENCE2_AUTHORITY_AMENDMENT.json");
 const rows=[...map.files,...map.exclusions.map(path=>({path,...fp(path)}))].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0),by=Object.fromEntries(rows.map(r=>[r.path,r])),actual=Object.fromEntries(tree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
 C("raw.current",raw.sha==="0068b11efcc18411b5d5deb28f9e1ac8768a1d1e"&&raw.tree.sha==="276590c3771097a825ee378db146550ed18a89d7"&&raw.parents.length===1&&raw.parents[0].sha==="e4ceea272325852030c5e89caaa782996021c181");
 C("actual.packet",tree.sha==="7452cdebd82221de9523ffe6899254ddbc42298c"&&!tree.truncated);
 C("actual.complete.rows",rows.length===2813&&Object.keys(actual).length===2813&&new Set(rows.map(r=>r.path)).size===2813);
 C("exact.map.exclusions",eq(map.exclusions,["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"]));
 for(const r of rows){const g=actual[r.path];C("actual.git."+r.path,g&&g.mode===r.mode&&g.sha===r.git_blob_sha1&&g.size===r.bytes);}
 for(const [p,text]of Object.entries(F)){const f=H.fingerprint(text),r=by[p];C("whole.current."+p,r&&f.bytes===r.bytes&&f.sha256===r.sha256&&f.git_blob_sha1===r.git_blob_sha1);}
 C("current.packet.reconstruction",H.buildGitTree(rows,H).sha===tree.sha);
 const expectedChanges=[...am.modified_paths.map(p=>[am.root+"/"+p,"modified"]),...am.added_paths.map(p=>[am.root+"/"+p,"added"])].sort();
 C("exact.actual.delta",eq(diff.files.map(r=>[r.filename,r.status]).sort(),expectedChanges));
 C("bounded.delta.count",am.modified_paths.length===16&&am.added_paths.length===27&&diff.files.length===43);
 const allowed=new Set(am.modified_paths),added=new Set(am.added_paths);
 for(const r of data.priorRows){if(!allowed.has(r.path))C("unchanged.prior."+r.path,eq(by[r.path],r));}
 for(const item of am.overwrite_inverse){C("whole.overwrite.history."+item.path,F[item.prior_body]===old[item.path]&&fp(item.prior_body).sha256===item.before.sha256);}
 const inverse=rows.filter(r=>!added.has(r.path)).map(r=>{const item=am.overwrite_inverse.find(x=>x.path===r.path);return item?{path:r.path,...item.before}:r;});
 C("complete.prior.inverse.rows",eq(inverse,data.priorRows));
 C("complete.prior.inverse.tree",H.buildGitTree(inverse,H).sha==="9c73f72f4ddf3019927ef0e81b9b4bc4a1ff725d");
 const d=J("FENCE2_AUTHORITY_DELTA.json"),group=d.groups[0],before=old["run_gate.py"],after=F["run_gate.py"];
 C("controller.one.span",d.groups.length===1&&d.changed_literals===2&&before.split(group.before).length===2&&after.split(group.after).length===2);
 C("controller.forward",before.replace(group.before,group.after)===after);
 C("controller.inverse",after.replace(group.after,group.before)===before);
 C("controller.literal.scope",group.before==='         and type(claim.get("fence")) is int and claim["fence"] == 1\n         and type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 1\n'&&group.after===group.before.replaceAll("== 1","== 2"));
 C("unchanged.workflow.whole",F["WORKFLOW.yml"]===old["WORKFLOW.yml"]);
 for(const n of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json","accepted_imports.json","ACCEPTED56_HANDOFF.json","ENDPOINTS.json","TARGET_CONTRACTS.json","EXACT_SOURCE_CLOSURE.json","SOURCE_CURRENT_BINDINGS.json"])C("unchanged.authority."+n,F[n]===old[n]);
 const e=J("FENCE2_CHECKER_SELECTOR_DELTA.json");let checkCode=old["DATA_CHECKER.js"];
 C("checker.selector.count",e.groups.length===3);
 for(let i=0;i<e.groups.length;i++){const g=e.groups[i];C("checker.selector.unique."+i,checkCode.split(g.before).length===2);checkCode=checkCode.replace(g.before,g.after);}
 C("checker.whole.forward",checkCode===F["DATA_CHECKER.js"]);
 const oldReview=JSON.parse(F["prior/fence1_full_control_review/INDEPENDENT_CONTROL_REVIEW.json"]);
 C("genuine.prior.review.whole",F["prior/fence1_full_control_review/INDEPENDENT_CONTROL_REVIEW.json"]===data.genuinePriorReview);
 C("genuine.prior.review.identity",oldReview.candidate.commit==="4b9575319214a196799d3ef19ab6870873f24773"&&oldReview.independent_data_verification.check_count===26033&&oldReview.author_data_reproduction.checks===19587);
 C("root.prior.full.independent.reproduction",data.priorIndependent.complete_report_exact===true&&data.priorIndependent.checks===26033&&data.priorIndependent.failed===0&&data.priorIndependent.initial_report_inverse&&data.priorIndependent.initial_checker_inverse);
 C("root.prior.full.author.reproduction",data.priorAuthor.whole_report_exact===true&&data.priorAuthor.checks===19587);
 C("root.current.author.reproduction",data.currentAuthor.exact===true&&data.currentAuthor.checks===226&&data.currentAuthor.failed===0);
 const claim=J("ACTUAL_NATIVE_CLAIM.json").task||J("ACTUAL_NATIVE_CLAIM.json");
 const issuance=J("FENCE2_NATIVE_TASK_ISSUANCE.json").task||J("FENCE2_NATIVE_TASK_ISSUANCE.json");
 C("current.frozen.claim",claim.taskId==="p196-r64-fourteen-three-fifteenth-seventeenth-native-56-2-2"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===2&&claim.status==="active");
 C("current.issuance.exact",eq(claim,issuance)&&eq(claim,req.current_claim));
 C("disabled.current",pins.enabled===false&&pins.activation_blockers.length>0&&pins.native_task_fence===2);
 C("scope.unchanged",eq(pins.new_scope,oldPins.new_scope)&&eq(pins.new_scope,{accepted_inputs:56,new_modules:2,new_endpoints:2,native_stages:6}));
 C("limits.unchanged",eq(pins.limits,oldPins.limits)&&eq(pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
 C("runtime.contract.unchanged",eq(pins.runtime,oldPins.runtime));
 const fileKeys=Object.keys(pins.files).sort();
 C("complete.pin.domain",eq(fileKeys,rows.filter(r=>r.path!=="gate_pins.json").map(r=>r.path).sort())&&fileKeys.length===2812);
 for(const p of fileKeys)C("pin."+p,pins.files[p]===by[p]?.sha256);
 C("control.descriptor",eq(Object.keys(pins.control_review).sort(),["file","sha256"])&&pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&pins.control_review.sha256===pins.files["INDEPENDENT_CONTROL_REVIEW.json"]);
 C("complete.code.domain",req.code_files.length===7&&eq(req.code_files,Object.keys(oldReview.approved_code_sha256)));
 for(const p of req.code_files)C("current.code."+p,req.approved_code_sha256[p]===pins.files[p]&&pins.files[p]===fp(p).sha256);
 C("same.sources.authorities",eq(req.source_authorities,JSON.parse(old["CONTROL_REVIEW_REQUIREMENTS.json"]).source_authorities));
 C("current.review.independence",J("AUTHORITY_AND_ROLES.json").current_controls_author==="cap_continuation"&&J("AUTHORITY_AND_ROLES.json").current_controls_independent_reviewer==="root");
 C("route.unchanged",pins.proposed_branch===oldPins.proposed_branch&&pins.proposed_workflow===oldPins.proposed_workflow);
 C("native.unit.unchanged",req.whole_native_body_bytes===3921&&req.whole_native_body_sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 const failed=records.filter(r=>!r.passed);
 return {schema:1,status:failed.length?"FAIL_ROOT_INDEPENDENT_FENCE2_CONTROLS":"PASS_ROOT_INDEPENDENT_FENCE2_CONTROLS",checks:records.length,failed:failed.length,records,current_rows:rows.length,whole_texts:Object.keys(F).length,complete_inverse_tree:"9c73f72f4ddf3019927ef0e81b9b4bc4a1ff725d",candidate:raw.sha,native_execution:false,live_lease_checked_in_this_deterministic_report:false};
}
