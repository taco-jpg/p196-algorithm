function reviewFourCurrent(i,U,G,P){
const F=i.files,B=i.bindingFiles,t=n=>F[n].content,j=n=>JSON.parse(t(n)),jb=n=>JSON.parse(B[n].content),checks=[],c=(name,ok)=>checks.push({name,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=s=>({bytes:U.utf8encode(s).length,sha256:U.sha256(U.utf8encode(s)),git_blob:G(U.utf8encode(s),U)});
const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
const base="four-affine-incoming-baseline/",scope=j("scope.json"),contract=jb("CONTROL_REVIEW_CONTRACT.json"),delta=j("CONTROL_DELTA.json"),tree=new Map(i.gateTree.tree.map(x=>[x.path,x]));
c("gate tree untruncated",i.gateTree.truncated===false);
for(const[path,f]of Object.entries(F))c("complete core "+path,pin(f.content).git_blob===f.sha&&tree.get(path)?.sha===f.sha);
for(const[path,f]of Object.entries(B))c("complete binding "+path,pin(f.content).git_blob===f.sha);
for(const p of j("preparation/GENERATED_CORE_FILE_PINS.json").files)c("generated output "+p.path,eq(pin(t(p.path)),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
c("actual selected core",i.core.sha==="4a58c954f3fcb80d7365d97f8240b01b2bebf831"&&i.core.tree.sha==="abecdec2890b332e3313e4cacdcc121ef6152499");
c("four full4 stages12 old6",scope.targets.length===4&&scope.targets.flatMap(x=>x.endpoints).length===4&&scope.new_module_count===4&&scope.new_endpoint_count===4&&scope.new_native_stages===12&&scope.old_module_count===6);
c("descriptor exact",U.sha256(U.utf8encode(canon(scope.targets)))===contract.target_descriptor_sha256&&contract.target_descriptor_sha256==="87b8cefb98a4e926ac94647a886bf28de195679ba31538e0cf81cddd665fc86f");
for(const[role,file,n]of [["controller","prepare_affine_nine_consumers_gate.py",19],["workflow","research-serotine95-affine-nine-consumers.yml.txt",3]]){const d=delta[role];let a=d.complete_before,b=d.complete_after;c(role+" full frames",a===t(base+file)&&b===t(file));c(role+" exact count",d.patches.length===n);for(const[k,p]of d.patches.entries()){c(role+" unique inverse "+k,a.split(p.before).length===2&&b.split(p.after).length===2);a=a.replace(p.before,p.after);b=b.replace(p.after,p.before);}c(role+" exact reconstruction",a===t(file)&&b===t(base+file));}
c("workflow display changes only",delta.workflow.patches.every(x=>/^(name: |      - name: )/.test(x.before)&&/^(name: |      - name: )/.test(x.after)));
const current=P(t("prepare_affine_nine_consumers_gate.py")),old=P(t(base+"prepare_affine_nine_consumers_gate.py")),regions=j("FUNCTION_BINDINGS.json").controller.regions;
c("35 complete regions",current.length===35&&old.length===35&&regions.length===35);
for(const r of current){const a=old.find(x=>x.name===r.name),p=regions.find(x=>x.name===r.name);c("whole callable "+r.name,!!a&&!!p&&eq(pin(a.body),p.before)&&eq(pin(r.body),p.after)&&p.unchanged===(a.body===r.body)&&(p.unchanged||["load_scope","bind_control_review","preflight","NativeGate","NativeGate.execute","collect"].includes(r.name)));}
c("27 of32 whole callables unchanged",current.filter(x=>x.kind==="def"&&x.name.split(".").length<3).length===32&&current.filter(x=>x.kind==="def"&&x.name.split(".").length<3&&x.body===old.find(y=>y.name===x.name)?.body).length===27);
c("two nested closures unchanged",current.filter(x=>x.name.split(".").length===3).length===2&&current.filter(x=>x.name.split(".").length===3).every(x=>x.body===old.find(y=>y.name===x.name)?.body));
for(const path of ["original_provider.py","restore_original_members.py","ORIGINAL_GIT_BINDINGS.json","INTAKE.json","ADDITIONAL_ORIGINAL_IMPORTS.json","RESTORATION_CONTRACT.json","minimal-dependency-closure.json"])c("original input unchanged "+path,t(path)===t(base+path));
for(const[role,p]of Object.entries(contract.roles))c("complete native role "+role,eq(pin(t(p.path.slice(i.prefix.length+1))),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
const project=j("PROJECT_CLOSURE.json"),line=j("NATIVE_ATTEMPT_LINEAGE.json"),grafts=j("ORIGINAL_GIT_BINDINGS.json").grafts,excluded=line.known_accepted_targets_excluded.map(x=>typeof x==="string"?x:x.module);
c("six exact original modules",project.old_modules.length===6&&eq(project.old_modules,j(base+"PROJECT_CLOSURE.json").old_modules)&&project.native_reexecution_of_old===0);
c("111 original grafts",grafts.length===111&&grafts.every(x=>tree.get(x.path)?.sha===x.git_blob));
c("48 accepted targets excluded",excluded.length===48&&new Set(excluded).size===48&&scope.targets.every(x=>!excluded.includes(x.module)));
c("saved633 acceptance whole bytes",eq(pin(t(base+"ORIGINAL_RESULT.json")),{bytes:175584,sha256:"79c579316c65aff37624e7f1508edcdd675c1a4fe13757abad1848fe552da9cf",git_blob:"6149a0896c2f18ce6b2e03ea9e735d0434cde0ce"}));
c("accepted SIX exact partition",line.prior.checks_passed===633&&line.prior.checks_failed===0&&line.prior.accepted_module_count===6&&line.prior.accepted_endpoint_count===7&&line.prior.native_stage_count===18&&eq(line.prior.partition,j(base+"ORIGINAL_RESULT.json").partition));
c("zero old execution or original parser",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&!scope.canonical_verifier_invoked&&line.accepted_proof_reexecutions===0&&line.original_requests===0&&line.native_actions===0&&line.original_transcript_reparsed===false);
const types=j("FULL_TYPE_INVENTORY.json"),api=j("SOURCE_API_BINDINGS.json");
c("full inventory4/4",types.new_module_count===4&&types.new_endpoint_count===4&&types.modules.length===4);
for(let n=0;n<scope.targets.length;n++){
const x=scope.targets[n],a=api.targets[n],m=types.modules[n],src=t(x.source_path.slice(i.prefix.length+1)),audit=t(x.audit_path.slice(i.prefix.length+1)),rp=x.original_source_review,r=j(rp.local_file);
c(x.module+" complete genuine report",eq(pin(t(rp.local_file)),{bytes:rp.bytes,sha256:rp.sha256,git_blob:rp.git_blob}));
c(x.module+" genuine report contract",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===x.source_origin_commit&&r.checks_failed===0&&r.blockers.length===0&&eq(r.endpoints,x.endpoints));
for(const role of ["source","audit"]){const p=pin(role==="source"?src:audit);c(x.module+" exact "+role,p.bytes===x[role+"_bytes"]&&p.sha256===x[role+"_sha256"]&&p.git_blob===x[role+"_git_blob"]&&r[role].bytes===p.bytes&&r[role].sha256===p.sha256&&r[role].git_blob_sha1===p.git_blob);}
c(x.module+" complete expanded type agreement",m.module===x.module&&a.module===x.module&&eq(m.endpoints,x.endpoints)&&eq(a.full_public_types,m.full_public_types)&&eq(r.full_public_types,m.full_public_types)&&eq(a.full_expanded_types,m.full_expanded_types)&&eq(r.full_expanded_types,m.full_expanded_types));
c(x.module+" Foundation only no holes",eq([...src.matchAll(/^import (.+)$/gm)].map(z=>z[1]),["P196.Foundations.LychrelDigitSums"])&&!/\bsorry\b|\badmit\b|\bnative_decide\b|\bsorryAx\b|^axiom\s|^unsafe\s/m.test(src));
const examples=[...audit.matchAll(/^example\b/gm)];c(x.module+" full examples",examples.length===x.endpoints.length&&examples.length===x.explicit_imported_types);
for(let k=0;k<x.endpoints.length;k++){const ep=x.endpoints[k],name=ep.split(".").at(-1),start=src.indexOf("theorem "+name)+("theorem "+name).length,raw=src.slice(start,src.indexOf(":=",start)),as=examples[k].index+7,ar=audit.slice(as,audit.indexOf(":=",as));
c(ep+" full raw source/audit interval",raw===ar&&m.raw_public_types[ep]===raw&&m.raw_expanded_types[ep]===ar);
c(ep+" full trimmed types",raw.trim()===m.full_public_types[ep]&&ar.trim()===m.full_expanded_types[ep]);
c(ep+" genuine raw interval convention",r.raw_public_types[ep]===raw);
c(ep+" full axiom commands",x.source_axiom_resolved_endpoints.includes(ep)&&x.audit_axiom_commands.includes(ep)&&audit.includes("#print axioms "+ep));
c(ep+" SAME actual history join",raw.includes("orbit 196 k")&&raw.includes("orbit 196 (k-1)")&&raw.includes("nextColumns")&&raw.includes("columnSum"));
}c(x.module+" unchanged by preparer",x.source_or_audit_edited===false);
}
for(const f of j("METADATA_DELTA.json").frames)c("metadata frame "+f.path,f.complete_before===t(base+f.path)&&f.complete_after===t(f.path)&&eq(pin(f.complete_before),f.before)&&eq(pin(f.complete_after),f.after));
const im=j("preparation/FOUR_AFFINE_INCOMING_INPUTS_MANIFEST.json");
for(const p of im.parts)c("serialized preparation shard "+p.path,eq(pin(t(p.path)),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
c("complete serialized input",eq(pin(im.parts.map(p=>t(p.path)).join("")),im.whole));
c("preparer243 checks64 files",j("AUTHOR_CHECKS.json").checks_passed===243&&j("AUTHOR_CHECKS.json").checks_failed===0&&j("preparation/REPRODUCTION.json").generated_file_count===64&&j("preparation/REPRODUCTION.json").all_generated_texts_and_pins_match===true);
const bd=jb("FINAL_BINDING_DELTA.json");let leaves=0;
c("actual core parent plan",eq(i.core.parents.map(x=>x.sha),["8f890395e2d699a5a74602965b9b3e01ef4cfba3","c9c9ba21e6b8ef802afff28f98171cb63d08744f","aa41ed374846bcd41520c31f63b724127720d99d","009750318ab570df8593fbb486383622223c880b"]));
c("actual binding sole core",eq(i.binding.parents.map(x=>x.sha),[i.core.sha]));
c("actual prepared final sole binding parent",eq(i.final.parents.map(x=>x.sha),[i.binding.sha])&&i.finalParentAmendment.original_plan_fulfilled===true);
c("four binding frames six leaves",bd.frames.length===4&&bd.changed_json_leaves.length===6&&eq(bd.changed_json_leaves,bd.frames.flatMap(f=>f.changes.map(x=>({file:f.path,...x})))));
for(const f of bd.frames){c("whole binding before "+f.path,t(f.path)===f.complete_before&&eq(pin(f.complete_before),f.before));c("whole binding after "+f.path,B[f.path].content===f.complete_after&&eq(pin(f.complete_after),f.after));const a=JSON.parse(f.complete_before),b=JSON.parse(f.complete_after),keys=Object.keys(a).filter(k=>!eq(a[k],b[k]));leaves+=keys.length;c("only null-to-core leaves "+f.path,eq(keys.sort(),f.changes.map(x=>x.path[0]).sort())&&f.changes.every(x=>x.path.length===1&&a[x.path[0]]===null&&b[x.path[0]]===i.core.sha));}
c("actual six leaves",leaves===6);
c("six actual binding paths",i.bindingDelta.changes.length===6&&eq(i.bindingDelta.changes.map(x=>x.path.slice(i.prefix.length+1)).sort(),bd.expected_changed_paths.slice().sort()));
for(const x of i.bindingDelta.changes)c("binding Git blob "+x.path,x.current?.sha===B[x.path.slice(i.prefix.length+1)]?.sha);
c("control roles unchanged after binding",contract.reviewed_commit===i.core.sha&&contract.source_snapshot===i.core.sha&&jb("scope.json").source_commit===i.core.sha&&eq(contract.roles,j("CONTROL_REVIEW_CONTRACT.json").roles));
c("exact103 core changes",i.coreDelta.changes.length===103&&i.coreDelta.changes.filter(x=>!x.old).length===48&&i.coreDelta.changes.filter(x=>!x.current).length===30&&i.coreDelta.changes.filter(x=>x.old&&x.current).length===25&&i.coreDelta.changes.every(x=>x.path.startsWith(i.prefix+"/")));
c("all modified current paths exact",i.coreDelta.changes.filter(x=>x.current).every(x=>tree.get(x.path.slice(i.prefix.length+1))?.sha===x.current.sha));
c("original member subtree exact",tree.get("original-members")?.sha===i.originalMemberSubtree.inactive.sha&&i.originalMemberSubtree.inactive.sha===i.originalMemberSubtree.baseline.sha&&i.originalMemberSubtree.inactive.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
c("whole actual final receipt",eq(pin(i.finalReceipt),{bytes:94376,sha256:"9739ed21729e5fc350214b13931126709518d9d45bed45d5301d28a1c5bb6544",git_blob:"b5ee81fe3a2c84d17494ad654dd66b4465103654"}));
c("one replaced final receipt",i.finalDelta.changes.length===1&&i.finalDelta.changes[0].path===i.prefix+"/PUBLICATION_READBACK.json"&&i.finalDelta.changes[0].old?.sha==="5fceca8dc0dc58c435dd16f4f685ba91c580a832"&&i.finalDelta.changes[0].current.sha===pin(i.finalReceipt).git_blob);
const receipt=JSON.parse(i.finalReceipt);
c("requested final sole parent actually fulfilled",receipt.final_publication_plan.requested_parent===i.binding.sha&&i.finalParentAmendment.requested_sole_parent===i.binding.sha&&i.finalParentAmendment.original_plan_fulfilled===true);
c("scope unfrozen and control approvals pending",jb("scope.json").status==="UNFROZEN"&&jb("scope.json").activation_base===null&&jb("scope.json").root_control_review===null&&jb("scope.json").independent_control_review===null&&receipt.activation_allowed===false);
c("no source/runtime/audit edit after core",receipt.source_audit_peer_controller_workflow_unchanged_after_core===true&&bd.core_runtime_and_source_bytes_unchanged===true);
const graph=i.actualMetadata,reach=(from,to)=>{const stack=[from],seen=new Set();while(stack.length){const x=stack.pop();if(x===to)return true;if(seen.has(x))continue;seen.add(x);for(const p of graph[x]?.parents||[])stack.push(p.sha);}return false;};
for(const p of i.ancestryPaths)c("actual ancestor path "+p.role+" "+p.module,i.core.parents.some(x=>x.sha===p.path_from_intended_parent[0])&&p.path_from_intended_parent.at(-1)===p.sha&&p.path_from_intended_parent.every((x,k)=>k===p.path_from_intended_parent.length-1||graph[x]?.parents.some(y=>y.sha===p.path_from_intended_parent[k+1])));
for(const x of api.targets)c("complete source author genuine-review ancestry "+x.module,[x.source_origin.commit,x.audit_origin.commit,x.source_review.commit,x.author_final,x.genuine_source_review_final].every(p=>reach(i.final.sha,p)));
c("actual inactive accepted base ancestor",reach(i.final.sha,"8f890395e2d699a5a74602965b9b3e01ef4cfba3"));
c("both actual current control finals required",jb("READINESS.json").current_control_reviews_must_be_activation_ancestors===true);
c("no preparer native/original/ref action",Object.values(receipt.operations).every(x=>x===0));
return{schema:"p196-r95-affine-nine-consumers-control-review-v1",status:checks.every(x=>x.pass)?"CONTROL_SOURCE_PASS_NATIVE_PENDING":"CONTROL_SOURCE_BLOCKED",reviewed_commit:i.core.sha,source_snapshot:i.core.sha,prepared_final:i.final.sha,new_module_count:4,new_endpoint_count:4,new_native_stages:12,old_module_count:6,target_descriptor_sha256:contract.target_descriptor_sha256,source_api_reviews_preserved:true,source_audit_changed:false,blockers:checks.filter(x=>!x.pass).map(x=>x.name),...contract.roles,checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,reviewer:"Root95",preparer:"Incoming",independence:{current_control_author:false,TwoElevenThirteen_source_author:true,ElevenSixEight_source_reviewer:true,existing_genuine_source_reviews_consumed_without_proof_reexecution:true},complete_current_core_versions:Object.keys(F).length,complete_binding_versions:Object.keys(B).length,complete_final_receipts:1,actual_metadata_records:Object.keys(graph).length,final_parent_amendment:i.finalParentAmendment,runtime_recovery:i.runtimeRecovery,native_runs:0,original_endpoint_requests:0,accepted_proof_replays:0,scalar_census:0,original196_status:"UNDECIDED"};
}
