function reviewRepairThreeCore(i,U,G,P) {
 const F=i.files,checks=[],j=n=>JSON.parse(F[n].content),t=n=>F[n].content;
 const c=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const pin=s=>({bytes:U.utf8encode(s).length,sha256:U.sha256(U.utf8encode(s)),git_blob:G(U.utf8encode(s),U)});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
 for(const [path,f] of Object.entries(F))c("complete actual blob "+path,pin(f.content).git_blob===f.sha);
 for(const [path,p] of Object.entries(i.generatedPins))c("generated pin "+path,eq(pin(t(path)),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 const s=j("scope.json"),old=j("three-ten-decide-retry-baseline/scope.json"),d=j("CONTROL_DELTA.json"),fb=j("FUNCTION_BINDINGS.json"),contract=j("CONTROL_REVIEW_CONTRACT.json"),line=j("NATIVE_ATTEMPT_LINEAGE.json");
 c("core actual SHA",i.core.sha==="99fe4fd06d7f738705829e4bf91de960c0fe16f7");
 c("core actual tree",i.core.tree.sha==="20f82d6c4a3c0aa9116ba7687147bae3cf56e59e");
 c("actual amended core parents",eq(i.core.parents.map(p=>p.sha),["ec5b4c462a4aaefc6d65ede86edd4fb12a6dacde","991d779aefe7b87dc7dc07b18a762fe1de7a5cb4"]));
 c("fixed three scope",s.new_module_count===3&&s.new_endpoint_count===3&&s.new_native_stages===9&&s.old_module_count===6);
 c("three target modules unchanged",eq(s.targets.map(x=>x.module),old.targets.map(x=>x.module)));
 c("descriptor binds actual targets",U.sha256(U.utf8encode(canon(s.targets)))===contract.target_descriptor_sha256);
 c("one controller substitution",d.controller.patches.length===1);
 let forward=d.controller.complete_before,inverse=d.controller.complete_after;
 for(const p of d.controller.patches){c("unique old descriptor",forward.split(p.before).length===2);c("unique new descriptor",inverse.split(p.after).length===2);forward=forward.replace(p.before,p.after);inverse=inverse.replace(p.after,p.before);}
 c("complete forward controller",forward===t("prepare_affine_nine_consumers_gate.py"));
 c("complete inverse controller",inverse===t("three-ten-decide-retry-baseline/prepare_affine_nine_consumers_gate.py"));
 c("descriptor-only controller delta",d.controller.patches[0].before.startsWith("TARGET_DESCRIPTOR_SHA=")&&d.controller.patches[0].after.startsWith("TARGET_DESCRIPTOR_SHA="));
 c("zero workflow substitutions",d.workflow.patches.length===0);
 c("whole workflow unchanged",t("research-serotine95-affine-nine-consumers.yml.txt")===t("three-ten-decide-retry-baseline/research-serotine95-affine-nine-consumers.yml.txt"));
 c("whole restorer unchanged",t("restore_original_members.py")===t("three-ten-decide-retry-baseline/restore_original_members.py"));
 c("whole original provider unchanged",t("original_provider.py")===t("three-ten-decide-retry-baseline/original_provider.py"));
 const currentRegions=P(t("prepare_affine_nine_consumers_gate.py")),oldRegions=P(t("three-ten-decide-retry-baseline/prepare_affine_nine_consumers_gate.py"));
 c("thirty-five complete regions",currentRegions.length===35&&oldRegions.length===35&&fb.controller.regions.length===35);
 for(const r of currentRegions){const o=oldRegions.find(x=>x.name===r.name),b=fb.controller.regions.find(x=>x.name===r.name);c("unchanged full region "+r.name,o?.body===r.body&&b?.unchanged===true&&eq(pin(r.body),b.after)&&eq(pin(o.body),b.before));}
 c("thirty-two callable bodies",currentRegions.filter(x=>x.kind==="def"&&x.name.split(".").length<3).length===32);
 c("two nested signal closures",currentRegions.filter(x=>x.name.split(".").length===3).length===2);
 for(const [role,p] of Object.entries(contract.roles)){const path=p.path.replace(i.prefix+"/","");c("current complete role "+role,eq(pin(t(path)),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));}
 for(const path of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","ORIGINAL_GIT_BINDINGS.json","ADDITIONAL_ORIGINAL_IMPORTS.json","INTAKE.json"])c("unchanged dependency/API "+path,t(path)===t("three-ten-decide-retry-baseline/"+path));
 c("same111 original grafts",j("ORIGINAL_GIT_BINDINGS.json").grafts.length===111);
 c("zero new original payload reads",j("ORIGINAL_GIT_BINDINGS.json").original_payload_downloads===0);
 c("six original modules import only",j("PROJECT_CLOSURE.json").old_module_count===6&&j("PROJECT_CLOSURE.json").native_reexecution_of_old===0);
 c("thirty-nine accepted exclusions",line.known_accepted_targets_excluded.length===39);
 c("failed run no accepted modules",line.prior.accepted_module_count===0&&line.prior.accepted_endpoint_count===0&&line.prior.identity.run_id===52015548580);
 c("failed run exact original partition",eq(j("three-ten-decide-retry-baseline/ORIGINAL_RESULT.json").partition,line.prior.partition));
 c("no old replay permission",s.old_builds===0&&s.old_replays===0&&s.new_tool_builds===0&&s.new_trace_files===0&&s.new_ledger_entries===0&&!s.canonical_verifier_invoked);
 c("no pending119 imports",s.pending119_dependencies.length===0);
 for(let n=0;n<s.targets.length;n++){const x=s.targets[n];
   for(const role of ["source","audit"]){const path=x[role+"_path"].replace(i.prefix+"/","");c(x.module+" exact "+role,eq(pin(t(path)),{bytes:x[role+"_bytes"],sha256:x[role+"_sha256"],git_blob:x[role+"_git_blob"]}));}
   const rp=x.original_source_review,r=j(rp.local_file);c(x.module+" genuine report pin",eq(pin(t(rp.local_file)),{bytes:rp.bytes,sha256:rp.sha256,git_blob:rp.git_blob}));
   c(x.module+" current genuine source pass",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===x.source_origin_commit&&r.checks_failed===0&&r.blockers.length===0&&r.source.sha256===x.source_sha256);
   c(x.module+" no holes or native bypasses",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|\bsorryAx\b|^axiom\s|^unsafe\s)/m.test(t(x.source_path.replace(i.prefix+"/",""))));
   if(n>0)c(x.module+" descriptor wholly unchanged",eq(x,old.targets[n]));
   c(x.module+" audit bytes unchanged",x.audit_bytes===old.targets[n].audit_bytes&&x.audit_sha256===old.targets[n].audit_sha256&&x.audit_git_blob===old.targets[n].audit_git_blob);
 }
 const before=i.failedTenSource,after=t("sources/TenFourFiveAffineIncomingProfile.lean.txt"),removed=[234,249,254,259];
 const expected=before.split("\n").filter((_,n)=>!removed.includes(n+1)).join("\n");
 c("exact measured four-line source deletion",after===expected&&U.utf8encode(before).length-U.utf8encode(after).length===50);
 const declarations=body=>{const ms=[...body.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)\b/gm)];return Object.fromEntries(ms.map((m,n)=>[m[1],body.slice(m.index,ms[n+1]?.index??body.indexOf("#print axioms",m.index)).trimEnd()]));};
 const a=declarations(after),b=declarations(before);c("all seventeen declarations retained",eq(Object.keys(a),Object.keys(b))&&Object.keys(a).length===17);
 for(const name of Object.keys(a))if(name!=="growing_ten_four_five")c("unchanged complete Lean declaration "+name,a[name]===b[name]);
 for(const path of ["ROOT_CONTROL_REVIEW.json","COMBINED_CONTROL_REVIEW.json"]){const r=j("three-ten-decide-retry-baseline/"+path);c("accepted control baseline "+path,r.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&r.reviewed_commit==="280f4a527161fb41d599ad8e437e87901a23a3e4"&&r.checks_failed===0);}
 c("current genuine reviewer independent of preparer",i.reviewer!==i.preparer);
 return {schema:"p196-repair-three-root-core-review/v1",status:checks.every(x=>x.pass)?"CORE_PASS_FINAL_BINDING_PENDING":"CORE_BLOCKED",reviewed_commit:i.core.sha,target_descriptor_sha256:contract.target_descriptor_sha256,checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,source_api_reviews_preserved:true,source_audit_changed:false,source_repair:"Only the four measured redundant decide lines; all public/API/audit bytes preserved",native_runs:0,original_endpoint_requests:0,accepted_proof_replays:0,reviewer:i.reviewer,preparer:i.preparer,roles:contract.roles,original196_status:"UNDECIDED"};
}
