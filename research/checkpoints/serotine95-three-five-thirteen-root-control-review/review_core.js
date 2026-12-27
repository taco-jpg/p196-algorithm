function reviewThreeCore(i,U,G,P){
const F=i.files,B=i.bindingFiles,t=n=>F[n].content,j=n=>JSON.parse(t(n)),jb=n=>JSON.parse(B[n].content),checks=[],c=(name,ok)=>checks.push({name,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=s=>({bytes:U.utf8encode(s).length,sha256:U.sha256(U.utf8encode(s)),git_blob:G(U.utf8encode(s),U)});
const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
const base="three-five-thirteen-baseline/",scope=j("scope.json"),contract=j("CONTROL_REVIEW_CONTRACT.json"),delta=j("CONTROL_DELTA.json"),tree=new Map(i.gateTree.tree.map(x=>[x.path,x]));
c("gate tree untruncated",i.gateTree.truncated===false);
for(const[path,f]of Object.entries(F))c("complete core "+path,pin(f.content).git_blob===f.sha&&tree.get(path)?.sha===f.sha);
for(const[path,f]of Object.entries(B))c("complete binding "+path,pin(f.content).git_blob===f.sha);
for(const p of j("preparation/GENERATED_CORE_FILE_PINS.json").files)c("generated output "+p.path,eq(pin(t(p.path)),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
c("actual selected core",i.core.sha==="f6d5f23a18c9a70f199096531757a3a1c58b39e4"&&i.core.tree.sha==="60b04969f6072c4bad4d3c3b51f05fd79310d503");
c("three full4 stages9 old6",scope.targets.length===3&&scope.targets.flatMap(x=>x.endpoints).length===4&&scope.new_module_count===3&&scope.new_endpoint_count===4&&scope.new_native_stages===9&&scope.old_module_count===6);
c("descriptor exact",U.sha256(U.utf8encode(canon(scope.targets)))===contract.target_descriptor_sha256&&contract.target_descriptor_sha256==="3018a7665142fa2deecd4aef8586a964dde7523b87231138f6367ccd62c6256f");
for(const[role,file,n]of [["controller","prepare_affine_nine_consumers_gate.py",18],["workflow","research-serotine95-affine-nine-consumers.yml.txt",3]]){const d=delta[role];let a=d.complete_before,b=d.complete_after;c(role+" full frames",a===t(base+file)&&b===t(file));c(role+" exact count",d.patches.length===n);for(const[k,p]of d.patches.entries()){c(role+" unique inverse "+k,a.split(p.before).length===2&&b.split(p.after).length===2);a=a.replace(p.before,p.after);b=b.replace(p.after,p.before);}c(role+" exact reconstruction",a===t(file)&&b===t(base+file));}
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
c("52 accepted targets excluded",excluded.length===52&&new Set(excluded).size===52&&scope.targets.every(x=>!excluded.includes(x.module)));
c("saved429 acceptance whole bytes",eq(pin(t(base+"ORIGINAL_RESULT.json")),{bytes:103834,sha256:"32a6480f8ee7ba0584bf025d8a6178b49305f63acf018795122034820666e8b0",git_blob:"6df4710414373273db2c9995edae71502683e038"}));
c("accepted FOUR exact partition",line.prior.checks_passed===429&&line.prior.checks_failed===0&&line.prior.accepted_module_count===4&&line.prior.accepted_endpoint_count===4&&line.prior.native_stage_count===12&&eq(line.prior.partition,j(base+"ORIGINAL_RESULT.json").partition));
c("zero old execution or original parser",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&!scope.canonical_verifier_invoked&&line.accepted_proof_reexecutions===0&&line.original_requests===0&&line.native_actions===0&&line.original_transcript_reparsed===false);
const types=j("FULL_TYPE_INVENTORY.json"),api=j("SOURCE_API_BINDINGS.json");
c("full inventory3/4",types.new_module_count===3&&types.new_endpoint_count===4&&types.modules.length===3);
for(let n=0;n<scope.targets.length;n++){
const x=scope.targets[n],a=api.targets[n],m=types.modules[n],src=t(x.source_path.slice(i.prefix.length+1)),audit=t(x.audit_path.slice(i.prefix.length+1)),rp=x.original_source_review,r=j(rp.local_file);
c(x.module+" complete genuine report",eq(pin(t(rp.local_file)),{bytes:rp.bytes,sha256:rp.sha256,git_blob:rp.git_blob}));
c(x.module+" genuine report contract",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===x.source_origin_commit&&r.checks_failed===0&&r.blockers.length===0&&eq(r.endpoints,x.endpoints));
for(const role of ["source","audit"]){const p=pin(role==="source"?src:audit);c(x.module+" exact "+role,p.bytes===x[role+"_bytes"]&&p.sha256===x[role+"_sha256"]&&p.git_blob===x[role+"_git_blob"]&&r[role].bytes===p.bytes&&r[role].sha256===p.sha256&&r[role].git_blob_sha1===p.git_blob);}
c(x.module+" complete expanded type agreement",m.module===x.module&&a.module===x.module&&eq(m.endpoints,x.endpoints)&&eq(a.full_public_types,m.full_public_types)&&eq(r.full_public_types,m.full_public_types)&&eq(a.full_expanded_types,m.full_expanded_types)&&eq(r.full_expanded_types,m.full_expanded_types));
c(x.module+" exact original imports and no holes",eq([...src.matchAll(/^import (.+)$/gm)].map(z=>z[1]),x.module.endsWith(".FiveThirteenWidthFiveClosure")?["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.FiveThirteenThreeAffineIncomingProfile"]:["P196.Foundations.LychrelDigitSums"])&&!/\bsorry\b|\badmit\b|\bnative_decide\b|\bsorryAx\b|^axiom\s|^unsafe\s/m.test(src));
const examples=[...audit.matchAll(/^example\b/gm)];c(x.module+" full examples",examples.length===x.endpoints.length&&examples.length===x.explicit_imported_types);
for(let k=0;k<x.endpoints.length;k++){const ep=x.endpoints[k],name=ep.split(".").at(-1),start=src.indexOf("theorem "+name)+("theorem "+name).length,raw=src.slice(start,src.indexOf(":=",start)),as=examples[k].index+7,ar=audit.slice(as,audit.indexOf(":=",as));
c(ep+" full raw source/audit interval",raw===ar&&m.raw_public_types[ep]===raw&&m.raw_expanded_types[ep]===ar);
c(ep+" full trimmed types",raw.trim()===m.full_public_types[ep]&&ar.trim()===m.full_expanded_types[ep]);
c(ep+" genuine raw interval convention",r.raw_public_types[ep]===raw);
c(ep+" full axiom commands",x.source_axiom_resolved_endpoints.includes(ep)&&x.audit_axiom_commands.includes(ep)&&audit.includes("#print axioms "+ep));
c(ep+" actual canonical input retained",raw.includes("orbit 196 k")&&raw.includes("Canonical")&&raw.includes("columnSum")); if(!x.module.endsWith(".FiveThirteenWidthFiveClosure"))c(ep+" SAME actual history join",raw.includes("orbit 196 (k-1)")&&raw.includes("nextColumns"));
}c(x.module+" unchanged by preparer",x.source_or_audit_edited===false);
}
for(const f of j("METADATA_DELTA.json").frames)c("metadata frame "+f.path,f.complete_before===t(base+f.path)&&f.complete_after===t(f.path)&&eq(pin(f.complete_before),f.before)&&eq(pin(f.complete_after),f.after));
const im=j("preparation/THREE_FIVE_THIRTEEN_INPUTS_MANIFEST.json");
for(const p of im.parts)c("serialized preparation shard "+p.path,eq(pin(t(p.path)),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
c("complete serialized input",eq(pin(im.parts.map(p=>t(p.path)).join("")),im.whole));
c("preparer239 checks62 files",j("AUTHOR_CHECKS.json").checks_passed===239&&j("AUTHOR_CHECKS.json").checks_failed===0&&j("preparation/REPRODUCTION.json").generated_file_count===62&&j("preparation/REPRODUCTION.json").all_generated_texts_and_pins_match===true);

c("fixed new module order",eq(scope.targets.map(x=>x.module),["P196.Actual196NongrowthAdjacency.FiveThirteenThreeAffineIncomingProfile","P196.Actual196NongrowthAdjacency.NineTwoSevenEvenThirdIncomingProfile","P196.Actual196NongrowthAdjacency.FiveThirteenWidthFiveClosure"]));
c("provider audit precedes dependent consumer",scope.targets[2].imports.includes(scope.targets[0].module)&&!scope.targets[0].imports.includes(scope.targets[2].module));
c("same-batch expanded audit guard exact",t("prepare_affine_nine_consumers_gate.py").includes('assert module in self.accepted, "new import has not completed its own expanded audit"'));
const cs=types.modules[2].full_public_types;
c("width-five obstruction full positive-clock type",Object.values(cs)[0].includes("(hk : 0 < k)")&&Object.values(cs)[0].includes("(hW : W = 5)")&&Object.values(cs)[0].endsWith(": False"));
c("width-six caller retains stronger clock",Object.values(cs)[1].includes("(hk2 : 2 ≤ k)")&&Object.values(cs)[1].endsWith(": 6 ≤ W"));
c("actual joint core ordered parents",eq(i.core.parents.map(x=>x.sha),["e09fca033ce20096e13f9ce00076ee009ca77342","0741c8a97b381ff8d88547794052d6baea4ca96f","dd68b693821f79dc71fd6e292e33496f2a6d4b71"]));
c("old direct core plan unfulfilled",i.jointQualification.unfulfilled_original_plan.fulfilled===false&&i.jointQualification.unfulfilled_original_plan.result==="GitHub API404/no returned commit SHA");
c("joint source checkpoint excluded from native scope",!scope.targets.some(x=>x.module.endsWith("FourElevenEvenThirdIncomingProfile"))&&i.jointQualification.new_plan.extra_source_selection===false);
const gateChanges=i.coreDelta.changes.filter(x=>x.path.startsWith(i.prefix+"/")),extra=i.coreDelta.changes.filter(x=>!x.path.startsWith(i.prefix+"/"));
c("exact97 gate changes",gateChanges.length===97&&gateChanges.filter(x=>!x.old).length===50&&gateChanges.filter(x=>x.old&&x.current).length===24&&gateChanges.filter(x=>!x.current).length===23);
c("all modified gate paths exact",gateChanges.filter(x=>x.current).every(x=>tree.get(x.path.slice(i.prefix.length+1))?.sha===x.current.sha));
c("exact15 disjoint source checkpoint additions",extra.length===15&&extra.every(x=>!x.old&&x.path.startsWith("research/checkpoints/serotine95-four-eleven-even-third-incoming/")));
c("prepared gate subtree exact",i.gateTree.sha==="49724b309ce2de4fd30641d93a705109060b76ca"&&i.jointQualification.new_plan.unchanged_gate_subtree===i.gateTree.sha);
c("original member subtree exact",tree.get("original-members")?.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
const graph=i.actualMetadata,reach=(from,to)=>{const stack=[from],seen=new Set();while(stack.length){const x=stack.pop();if(x===to)return true;if(seen.has(x))continue;seen.add(x);for(const p of graph[x]?.parents||[])stack.push(p.sha);}return false;};
for(const p of i.ancestryPaths)c("actual ancestor path "+p.role+" "+p.module,i.core.parents.some(x=>x.sha===p.path_from_actual_parent[0])&&p.path_from_actual_parent.at(-1)===p.sha&&p.path_from_actual_parent.every((x,k)=>k===p.path_from_actual_parent.length-1||graph[x]?.parents.some(y=>y.sha===p.path_from_actual_parent[k+1])));
for(const x of api.targets)c("complete source author genuine-review ancestry "+x.module,[x.source_origin.commit,x.audit_origin.commit,x.source_review.commit,x.author_final,x.genuine_source_review_final].every(p=>reach(i.core.sha,p)));
c("actual accepted FOUR retirement ancestor",reach(i.core.sha,"7b306e7e3bb4f6fee122f43a09c56490e6e9e9d4"));
c("core scope and approvals unfrozen",scope.status==="UNFROZEN"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
c("complete saved source finals qualifications retained",Object.keys(j("SOURCE_REVIEW_PUBLICATION_QUALIFICATIONS.json")).join(",")==="main,closure");
return {schema:"p196-three-five-thirteen-root-core-review-v1",status:checks.every(x=>x.pass)?"CORE_SOURCE_PASS_DOCUMENTARY_BINDING_REVIEW_PENDING":"CORE_SOURCE_BLOCKED",reviewed_commit:i.core.sha,source_snapshot:i.core.sha,new_module_count:3,new_endpoint_count:4,new_native_stages:9,old_module_count:6,target_descriptor_sha256:contract.target_descriptor_sha256,source_api_reviews_preserved:true,source_audit_changed:false,blockers:checks.filter(x=>!x.pass).map(x=>x.name),...contract.roles,checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,reviewer:"Root95",preparer:"Incoming",independence:{current_control_author:false,selected_NineTwoSevenEvenThird_source_author:true,selected_FiveThirteenThree_source_reviewer:true,disjoint_FourElevenEvenThird_source_author:true,existing_genuine_source_reviews_consumed_without_proof_reexecution:true},complete_current_core_versions:Object.keys(F).length,actual_metadata_records:Object.keys(graph).length,native_runs:0,original_endpoint_requests:0,accepted_proof_replays:0,scalar_census:0,original196_status:"UNDECIDED"};
}
