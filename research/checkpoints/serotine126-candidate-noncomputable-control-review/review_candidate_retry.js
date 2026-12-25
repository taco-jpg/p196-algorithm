function reviewCandidateRetry(I,H) {
 const out=[], blocks=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(name,pass,details)=>out.push({name,pass:!!pass,...(details===undefined?{}:{details})});
 const pin=(s)=>H.pin(s), S=JSON.parse(I.scope), B=JSON.parse(I.baseline_scope), M=JSON.parse(I.manifest), R=JSON.parse(I.source_review), D=JSON.parse(I.delta), N=JSON.parse(I.readiness);
 const before='SOURCE_PACKET_COMMIT="c7ecde8a9bf52254ec522a98ec205ad06bf0ccf0"', after='SOURCE_PACKET_COMMIT="89d374df908070e8d42bd3c03f2037ec87e10dd5"';
 ck("controller has exactly one original literal",I.baseline_controller.split(before).length===2);
 ck("controller forward whole bytes",I.baseline_controller.replace(before,after)===I.controller);
 ck("controller inverse whole bytes",I.controller.split(after).length===2&&I.controller.replace(after,before)===I.baseline_controller);
 ck("controller exact original SHA",pin(I.baseline_controller).sha256==="a3079af2d3d8c944ba6ea222b85419d54ea4b3a89411f517d7a6063bc2ba70f1");
 ck("controller exact revised SHA",pin(I.controller).sha256==="e88aa06a80b725d294b64c6bef44fe38f685b887c10b029a08e227a41bd68174");
 ck("controller length preserved",pin(I.controller).bytes===76284&&pin(I.baseline_controller).bytes===76284);
 const split=s=>{const a=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)];return a.map((m,j)=>({name:m[1],body:s.slice(m.index,j+1<a.length?a[j+1].index:s.length)}));};
 const old=split(I.baseline_controller),cur=split(I.controller);
 ck("32 top-level block names preserved",old.length===32&&same(old.map(x=>x.name),cur.map(x=>x.name)));
 for(let i=0;i<old.length;i++){const x=old[i],y=cur[i],p=pin(y.body);ck("whole block unchanged: "+x.name,x.body===y.body);blocks.push({name:x.name,...p});}
 const ng=cur.find(x=>x.name==="NativeGate").body,ong=old.find(x=>x.name==="NativeGate").body;
 const ms=[...ng.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)].map(x=>x[1]);
 ck("seven NativeGate methods unchanged",same(ms,["__init__","sources","objects","require_integrity","direct_dependencies","stage","execute"])&&ng===ong);
 for(const x of D.protected_top_level_blocks){const a=blocks.find(b=>b.name===x.name);ck("protected block declaration pin: "+x.name,!!a&&["bytes","sha256","git_blob_sha1"].every(k=>a[k]===x[k]));}
 ck("workflow complete bytes unchanged",I.workflow===I.baseline_workflow&&pin(I.workflow).sha256==="f6d34bd6528746270e3a31a3981e60d50d7e80c06e42dd05c3f3549221d122f9");
 ck("scope actual unbound activation",S.status==="UNFROZEN"&&S.activation_base===null&&S.root_control_review===null);
 ck("source snapshot exact",S.source_commit==="89d374df908070e8d42bd3c03f2037ec87e10dd5"&&S.source_snapshot_commit===S.source_commit);
 ck("actual snapshot manifest identical",I.snapshot_manifest===I.manifest);
 ck("four modules/four endpoints/twelve stages/seven old",S.new_module_count===4&&S.new_endpoint_count===4&&S.new_native_stage_count===12&&S.old_module_count===7);
 ck("old module order preserved",same(S.selected_old_modules,B.selected_old_modules)&&S.selected_old_modules.length===7);
 ck("target endpoint order preserved",same(S.targets.map(x=>[x.module,x.endpoints]),B.targets.map(x=>[x.module,x.endpoints])));
 ck("other three complete target records unchanged",same(S.targets.slice(1),B.targets.slice(1)));
 ck("manifest target records identical to scope",same(M.targets,S.targets));
 ck("zero old/native tool/trace/ledger operations",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>S[k]===0));
 ck("canonical checker mode unchanged",S.canonical_verifier_invoked===false&&S.mode===B.mode);
 ck("strict flags + resource caps unchanged",I.controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&I.controller.includes("CAP=8*1024**3\nBUDGET=1200"));
 ck("distinct preparation branch",I.preparation_branch!==S.activation_branch&&S.activation_branch===B.activation_branch);
 for(const k of ["alignment_intake_sha256","additional_intakes_sha256","original_two_intake_sha256","full_closure_sha256"])ck("unchanged old descriptor: "+k,S[k]===B[k]);
 const t=S.targets[0],ps=pin(I.source),pa=pin(I.audit),pr=pin(I.source_review);
 ck("source forward 14-byte modifier",I.prior_source.replace("def candidate (x code : Nat)","noncomputable def candidate (x code : Nat)")===I.source);
 ck("source inverse 14-byte modifier",I.source.replace("noncomputable def candidate (x code : Nat)","def candidate (x code : Nat)")===I.prior_source&&ps.bytes-pin(I.prior_source).bytes===14);
 for(const [label,p,prefix] of [["source",ps,"source"],["audit",pa,"audit"]])ck("actual "+label+" matches scope",p.bytes===t[prefix+"_bytes"]&&p.sha256===t[prefix+"_sha256"]&&p.git_blob_sha1===t[prefix+"_git_blob"]);
 ck("full audit original identity",pa.bytes===639&&pa.git_blob_sha1==="67fc343c43cbe7a074062fa330e27af5f0d950eb");
 ck("genuine source review identity",pr.bytes===t.review.bytes&&pr.sha256===t.review.sha256&&pr.git_blob_sha1===t.review.git_blob&&t.review.commit==="b98a9bbf1763b8892a0d62af358b7db8bce08b18");
 ck("existing source-review parser compatible",t.review.format==="expanded-reviewed-commit"&&R.schema==="p196-independent-source-api-review-v1"&&R.status===t.review.status&&R.checks_failed===0&&same(R.blockers,[])&&R.full_expanded_audit_matches_public_type_byte_for_byte===true);
 ck("actual source review origin + endpoints",R.reviewed_commit===t.source_origin_commit&&R.module===t.module&&same(R.endpoints,t.endpoints));
 for(const role of ["source","audit"])ck("source review "+role+" full origin",R[role].commit===t[role+"_origin_commit"]&&R[role].path===t[role+"_origin_path"]&&R[role].bytes===t[role+"_bytes"]&&R[role].sha256===t[role+"_sha256"]&&R[role].git_blob_sha1===t[role+"_git_blob"]);
 const start=I.source.indexOf("theorem candidate_support\n")+"theorem candidate_support\n".length;
 const typ=I.source.slice(start,I.source.indexOf(" := by",start)).trim();
 const ex=/^example(?=\s|\()/m.exec(I.audit),as=ex.index+ex[0].length,at=I.audit.slice(as,I.audit.indexOf(" :=",as)).trim();
 ck("complete public type equals expanded audit + review",typ===at&&typ===R.full_public_type.trim()&&pin(typ).bytes===213);
 ck("public statement unchanged in scope",t.public_source_type===B.targets[0].public_source_type);
 ck("source import inventory unchanged",same([...I.source.matchAll(/^import (.+)$/gm)].map(x=>x[1].trim()),t.source_imports));
 ck("source axiom query unchanged",same([...I.source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.source_axiom_commands));
 ck("complete audit inventory one example + one endpoint",([...I.audit.matchAll(/^example\b/gm)].length===1)&&same([...I.audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));

 const applyPatches=(text,patches,reverse=false)=>{const obj=JSON.parse(text);for(const p of reverse?[...patches].reverse():patches){const seg=p.path.split("/").slice(1).map(x=>x.replace(/~1/g,"/").replace(/~0/g,"~"));let a=obj;for(const s of seg.slice(0,-1))a=a[s];const k=seg.at(-1),exists=reverse?p.before_exists:p.after_exists;if(exists)a[k]=JSON.parse(JSON.stringify(reverse?p.before:p.after));else delete a[k];}return JSON.stringify(obj,null,2)+"\n";};
 for(const [label,oldText,newText,patches,n] of [["scope",I.baseline_scope,I.scope,D.scope_forward_inverse_patches,17],["manifest",I.baseline_manifest,I.manifest,D.source_manifest_forward_inverse_patches,19]]){ck(label+" exact patch count",patches.length===n);ck(label+" complete forward reconstruction",applyPatches(oldText,patches)===newText);ck(label+" complete inverse reconstruction",applyPatches(newText,patches,true)===oldText);}
 const find=(xs,p)=>xs.find(x=>x.path===p), tuple=e=>e?{name:e.name,sha:e.sha,size:e.size,type:e.type}:null;
 for(const f of I.unchanged.unchanged_top_level_files){const a=find(I.current_directory,f.path),b=find(I.baseline_directory,f.path);ck("retained original input: "+f.path.split("/").at(-1),a&&b&&a.sha===b.sha&&a.size===b.size&&a.sha===f.git_blob_sha1&&a.size===f.bytes);}
 for(const f of I.unchanged.unchanged_complete_subtrees){const a=find(I.current_directory,f.path),b=find(I.baseline_directory,f.path);ck("retained complete original subtree: "+f.path.split("/").at(-1),a&&b&&a.sha===b.sha&&a.sha===f.git_tree);}
 ck("four original intake descriptor entries unchanged",same(I.current_intakes.map(tuple),I.baseline_intakes.map(tuple))&&I.current_intakes.length===4);
 for(const f of I.unchanged.original_archives){const a=find(I.current_directory,f.path),b=find(I.baseline_directory,f.path);ck("original archive Git-only binding: "+f.path.split("/").at(-1),a&&b&&a.sha===b.sha&&a.sha===f.git_blob_sha1&&a.size===f.bytes);}
 ck("exactly five inherited archives",I.unchanged.original_archives.length===5);
 for(const t of S.targets){
  for(const role of ["source","audit"]){const p=t[role+"_path"],a=find(I.current_sources,p),b=find(I.snapshot_sources,p);ck("actual current + snapshot "+role+": "+t.module,a&&b&&a.sha===b.sha&&a.size===b.size&&a.sha===t[role+"_git_blob"]&&a.size===t[role+"_bytes"]);}
  const p=I.prefix+"/"+t.review.local_file,a=find(I.current_reviews,p),b=find(I.snapshot_reviews,p);
  ck("actual current + snapshot review: "+t.module,a&&b&&a.sha===b.sha&&a.sha===t.review.git_blob&&a.size===t.review.bytes);
 }
 for(const t of S.targets.slice(1)){for(const role of ["source","audit"]){const a=find(I.current_sources,t[role+"_path"]),b=find(I.baseline_sources,t[role+"_path"]);ck("unchanged downstream "+role+": "+t.module,a&&b&&a.sha===b.sha&&a.size===b.size);}const p=I.prefix+"/"+t.review.local_file,a=find(I.current_reviews,p),b=find(I.baseline_reviews,p);ck("unchanged downstream review: "+t.module,a&&b&&a.sha===b.sha&&a.size===b.size);}
 ck("new result bindings honest nulls",N.new_target_native_acceptance.length===4&&N.new_target_native_acceptance.every(x=>["object","original_receipt","compile","replay","expanded_audit"].every(k=>x[k]===null)));
 ck("readiness run/root/base bindings honest nulls",["activation_base","activation_head","root_control_review","run_id","job_id"].every(k=>N[k]===null));
 ck("preparation no native/payload/original-validator activity",N.native_commands===0&&N.old_native_reexecutions===0&&N.original_validator_invocations===0&&N.artifact_payload_downloads===0);
 ck("source-only edit count correct",N.source_changes===1&&N.audit_changes===0&&N.other_three_source_audit_review_changes===0);
 ck("measured diagnostic no inferred internal cause",N.measured_diagnostic.internal_phase_or_cause===null&&N.measured_diagnostic.measured_performance_improvement===null);
 const F=I.failure,st=F.original_receipts.filter(x=>x.marker==="R95_FOURTH_PRODUCERS4_STAGE");
 ck("authentic failed-run identity",F.status==="FAILED_NO_NEW_ACCEPTANCE"&&F.run.id===51781628547&&F.run.head_sha==="1e22eaca642e3922b4e740a4547b5f1cb73355d1"&&F.run.conclusion==="failure");
 ck("only original first compile attempted",st.length===1&&st[0].value.name==="01-compile"&&st[0].value.kind==="compile");
 ck("original interrupted failure no diagnostics",st.length===1&&st[0].value.returncode===-9&&st[0].value.interrupted===true&&st[0].value.timed_out===false&&st[0].value.log_sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
 ck("zero original target acceptance",F.interpretation.accepted_new_modules===0&&F.interpretation.downstream_stages_started===0&&F.interpretation.all_four_target_objects_null===true);
 ck("all original object hashes null",["object_hashes_before","object_hashes_after"].every(k=>Object.values(st[0].value[k]).length===4&&Object.values(st[0].value[k]).every(x=>x===null)));
 ck("actual candidate commit + tree",I.commit.sha==="cd60dc79d9fbdc7f4789bdf11cf040e4e15e2631"&&I.commit.tree.sha==="04308ecbece4865502f6b89f16fe4e2dcdcbc831");
 ck("actual 14-path inactive delta",I.diff.files.length===14&&I.diff.files.every(x=>x.filename.startsWith(I.prefix+"/"))&&I.diff.files.every(x=>!x.filename.startsWith(".github/")&&!x.filename.startsWith("lean/")&&!x.filename.startsWith("tools/")));
 ck("no new executable stage entrypoint",I.workflow.indexOf("NONCOMPUTABLE_VALIDATE_CONTROLS")===-1&&I.controller.indexOf("NONCOMPUTABLE_VALIDATE_CONTROLS")===-1);
 ck("future activation still fails closed",I.controller.includes('assert scope["status"]=="FROZEN"')&&I.controller.includes('assert is_hex(scope["activation_base"],40)')&&I.controller.includes('assert isinstance(scope["root_control_review"],dict)'));
 ck("actual same-object and full-audit receipt counts retained",ng.includes('"strict_compilations":4')&&ng.includes('"official_same_object_replays":4')&&ng.includes('"native_processes":12')&&ng.includes('"old_source_object_files_unchanged":14'));
 return {schema:"p196-independent-candidate-modifier-control-checks-v1",checks:out,checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,protected_blocks:blocks,native_gate_methods:ms};
}
