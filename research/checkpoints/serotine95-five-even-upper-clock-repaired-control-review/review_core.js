function reviewRepairedFiveCore(i,U,G,PR,LP){
 const F=i.files,t=n=>F[n].content,j=n=>JSON.parse(t(n)),checks=[],c=(name,ok)=>checks.push({name,pass:!!ok}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=s=>{const b=U.utf8encode(s);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
 const base="five-even-upper-clock-baseline/",scope=j("scope.json"),ct=j("CONTROL_REVIEW_CONTRACT.json"),dt=j("CONTROL_DELTA.json"),tree=new Map(i.gateTree.tree.map(x=>[x.path,x]));
 c("actual repaired core identity",i.core.sha==="806577e44244a0d8109f6cbb6f941a6d847b2b9b"&&i.core.tree.sha==="fcff1106c1a476a5d7ddd53285137c8841cbb2a3");
 c("actual ordered core parents",eq(i.core.parents.map(x=>x.sha),["eefe07e6ab34c097d440bbf875cad86a4a5f7ec1","514638717c1ebc5ed34dd1bb7975a2e5a1c923ed"]));
 let gs=i.core.tree.sha;for(const name of i.prefix.split("/")){const x=i.coreDelta.observed[gs];gs=x?.tree.find(e=>e.path===name&&e.type==="tree")?.sha;}
 c("actual current gate root binding",gs===i.gateTree.sha&&gs==="d55cbf57698b98a7314fcbf7ba95dca45e9c7c81"&&i.gateTree.truncated===false);
 c("107 complete immutable file versions",Object.keys(F).length===107);
 for(const[path,f]of Object.entries(F)){const p=pin(f.content),e=tree.get(path);c("complete current file "+path,e?.sha===p.git_blob&&f.sha===p.git_blob&&e.size===p.bytes);}
 const generated=j("preparation/GENERATED_CORE_FILE_PINS.json");
 c("75 exact generated files",generated.generated_file_count===75&&generated.files.length===75);
 for(const p of generated.files)c("exact generated output "+p.path,eq(pin(t(p.path)),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 c("fixed five full5 stages15 old6",scope.targets.length===5&&scope.targets.flatMap(x=>x.endpoints).length===5&&scope.new_module_count===5&&scope.new_endpoint_count===5&&scope.new_native_stages===15&&scope.old_module_count===6);
 const names=["FourElevenEvenThirdIncomingProfile","TwoFiveUpperEvenIncomingProfile","TwoSixteenElevenObstruction","Actual196WidthPositiveClock","ElevenThreeNineIncomingProfile"].map(x=>"P196.Actual196NongrowthAdjacency."+x);
 c("exact selected module order",eq(scope.targets.map(x=>x.module),names));
 c("exact current descriptor",U.sha256(U.utf8encode(canon(scope.targets)))===ct.target_descriptor_sha256&&ct.target_descriptor_sha256==="8a744f99fafc45ddd16b13325634f4b99ae7f8360663ea86304f4b40143eb303");
 for(const[role,file,n]of [["controller","prepare_affine_nine_consumers_gate.py",19],["workflow","research-serotine95-affine-nine-consumers.yml.txt",3]]){const d=dt[role];let a=d.complete_before,b=d.complete_after;c(role+" whole baseline frames",a===t(base+file)&&b===t(file));c(role+" bounded substitutions",d.patches.length===n);for(const[k,p]of d.patches.entries()){c(role+" unique exact inverse "+k,a.split(p.before).length===2&&b.split(p.after).length===2);a=a.replace(p.before,p.after);b=b.replace(p.after,p.before);}c(role+" entire reconstruction",a===t(file)&&b===t(base+file));}
 c("workflow label changes only",dt.workflow.patches.every(x=>/^(name: |      - name: )/.test(x.before)&&/^(name: |      - name: )/.test(x.after)));
 const current=PR(t("prepare_affine_nine_consumers_gate.py")),old=PR(t(base+"prepare_affine_nine_consumers_gate.py")),regions=j("FUNCTION_BINDINGS.json").controller.regions;
 c("35 complete controller regions",current.length===35&&old.length===35&&regions.length===35);
 for(const r of current){const a=old.find(x=>x.name===r.name),p=regions.find(x=>x.name===r.name);c("whole region "+r.name,!!a&&!!p&&eq(pin(a.body),p.before)&&eq(pin(r.body),p.after)&&p.unchanged===(a.body===r.body)&&(p.unchanged||["load_scope","bind_control_review","preflight","NativeGate","NativeGate.execute","collect"].includes(r.name)));}
 c("27 of32 whole callables unchanged",current.filter(x=>x.kind==="def"&&x.name.split(".").length<3).length===32&&current.filter(x=>x.kind==="def"&&x.name.split(".").length<3&&x.body===old.find(y=>y.name===x.name)?.body).length===27);
 c("both nested closures unchanged",current.filter(x=>x.name.split(".").length===3).length===2&&current.filter(x=>x.name.split(".").length===3).every(x=>x.body===old.find(y=>y.name===x.name)?.body));
 for(const path of ["original_provider.py","restore_original_members.py","ORIGINAL_GIT_BINDINGS.json","INTAKE.json","ADDITIONAL_ORIGINAL_IMPORTS.json","RESTORATION_CONTRACT.json","minimal-dependency-closure.json"])c("original dependency input unchanged "+path,t(path)===t(base+path));
 for(const[role,p]of Object.entries(ct.roles))c("full native role "+role,eq(pin(t(p.path.slice(i.prefix.length+1))),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));

 const project=j("PROJECT_CLOSURE.json"),line=j("NATIVE_ATTEMPT_LINEAGE.json"),grafts=j("ORIGINAL_GIT_BINDINGS.json").grafts,excluded=line.known_accepted_targets_excluded.map(x=>typeof x==="string"?x:x.module);
 c("six exact accepted original imports",project.old_modules.length===6&&eq(project.old_modules,j(base+"PROJECT_CLOSURE.json").old_modules)&&project.native_reexecution_of_old===0);
 c("111 immutable original grafts",grafts.length===111&&grafts.every(x=>tree.get(x.path)?.sha===x.git_blob));
 c("original-member subtree unchanged",tree.get("original-members")?.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
 c("55 distinct accepted exclusions",excluded.length===55&&new Set(excluded).size===55&&scope.targets.every(x=>!excluded.includes(x.module)));
 c("saved327 acceptance exact complete bytes",eq(pin(t(base+"ORIGINAL_RESULT.json")),{bytes:75069,sha256:"229f2de344588e0918af73a68cb3f37e70cd57d5a06ef0c8148b2ac168d55333",git_blob:"50e4a430aad145147c1c18b60d71e3f3019026d3"}));
 c("actual preceding THREE accepted partition",line.prior.checks_passed===327&&line.prior.checks_failed===0&&line.prior.accepted_module_count===3&&line.prior.accepted_endpoint_count===4&&line.prior.native_stage_count===9&&eq(line.prior.partition,j(base+"ORIGINAL_RESULT.json").partition));
 c("no prior proof original or parser replay",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&!scope.canonical_verifier_invoked&&line.accepted_proof_reexecutions===0&&line.original_requests===0&&line.native_actions===0&&line.original_transcript_reparsed===false);
 const types=j("FULL_TYPE_INVENTORY.json"),api=j("SOURCE_API_BINDINGS.json"),argCounts=[13,13,9,5,9],rawBytes=[2911,2818,209,105,833];
 c("complete five type inventory",types.new_module_count===5&&types.new_endpoint_count===5&&types.modules.length===5);
 for(let n=0;n<scope.targets.length;n++){
  const x=scope.targets[n],a=api.targets[n],m=types.modules[n],src=t(x.source_path.slice(i.prefix.length+1)),audit=t(x.audit_path.slice(i.prefix.length+1)),rp=x.original_source_review,r=j(rp.local_file);
  c(x.module+" complete genuine report",eq(pin(t(rp.local_file)),{bytes:rp.bytes,sha256:rp.sha256,git_blob:rp.git_blob}));
  c(x.module+" current genuine contract",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.reviewed_commit===x.source_origin_commit&&r.checks_failed===0&&r.blockers.length===0&&eq(r.endpoints,x.endpoints)&&r.native_acceptance===false);
  for(const role of ["source","audit"]){const p=pin(role==="source"?src:audit),v=r[role];c(x.module+" exact native "+role+" contract",p.bytes===x[role+"_bytes"]&&p.sha256===x[role+"_sha256"]&&p.git_blob===x[role+"_git_blob"]&&v.bytes===p.bytes&&v.sha256===p.sha256&&v.git_blob_sha1===p.git_blob&&v.commit===x[role+"_origin_commit"]&&v.path===x[role+"_origin_path"]);}
  c(x.module+" full expanded type agreement",m.module===x.module&&a.module===x.module&&eq(m.endpoints,x.endpoints)&&eq(a.full_public_types,m.full_public_types)&&eq(r.full_public_types,m.full_public_types)&&eq(a.full_expanded_types,m.full_expanded_types)&&eq(r.full_expanded_types,m.full_expanded_types));
  const imports=[...src.matchAll(/^import (.+)$/gm)].map(z=>z[1]),allowed=n===2?["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]:["P196.Foundations.LychrelDigitSums"];
  c(x.module+" exact old imports and no proof holes",eq(imports,allowed)&&eq(imports,x.imports)&&!/\b(sorry|admit|native_decide|sorryAx|unsafe)\b|^(axiom|constant|opaque)\s/m.test(src));
  c(x.module+" standalone audit namespace",audit.includes("open DecimalDigits FoldedDecimal Lychrel196"));
  c(x.module+" standalone audit strict options",audit.includes("set_option autoImplicit false")&&audit.includes("set_option Elab.async false"));
  const decls=LP.declarations(src).filter(z=>!z.private),examples=LP.auditExamples(audit);
  c(x.module+" one actual full endpoint",decls.length===1&&examples.length===1&&x.endpoints.length===1&&x.explicit_imported_types===1);
  const ep=x.endpoints[0],raw=decls[0].raw_type,ar=examples[0].raw_type;
  c(ep+" literal raw interval",raw===ar&&raw===m.raw_public_types[ep]&&ar===m.raw_expanded_types[ep]&&raw===r.raw_public_types[ep]);
  c(ep+" complete trimmed types",raw.trim()===m.full_public_types[ep]&&ar.trim()===m.full_expanded_types[ep]);
  c(ep+" exact caller count and full raw byte count",LP.explicitArguments(raw).length===argCounts[n]&&U.utf8encode(raw).length===rawBytes[n]);
  c(ep+" all explicit axiom requests",x.source_axiom_resolved_endpoints.includes(ep)&&x.audit_axiom_commands.includes(ep)&&audit.includes("#print axioms "+ep));
  c(ep+" supplied actual orbit retained",raw.includes("orbit 196 k")&&raw.includes("Canonical"));
  c(x.module+" unchanged by preparer",x.source_or_audit_edited===false);
  c(x.module+" no same-batch import",imports.every(v=>!names.includes(v)));
 }
 c("repaired pair identities current",scope.targets[2].source_origin_commit==="6b54c6adc04c330e812463535d5f5795e2fa0c9d"&&scope.targets[4].source_origin_commit==="a87b2dac7fb5a76578b00ad4d8c4eab2a7675894");
 c("repaired genuine report identities current",scope.targets[2].original_source_review.commit==="95921b4fe28b6299053ad8c4275c62b2e3db1e80"&&scope.targets[4].original_source_review.commit==="0cea5c7a9eb0ff069f7fda4d79d82848f09f04a3");
 c("same-batch full-audit guard retained",t("prepare_affine_nine_consumers_gate.py").includes('assert module in self.accepted, "new import has not completed its own expanded audit"'));
 for(const f of j("METADATA_DELTA.json").frames)c("whole metadata delta "+f.path,f.complete_before===t(base+f.path)&&f.complete_after===t(f.path)&&eq(pin(f.complete_before),f.before)&&eq(pin(f.complete_after),f.after));

 const repair=j("AUDIT_REPAIR_CONTROL_DELTA.json"),rb=j("AUDIT_SCOPE_REPAIR_BINDINGS.json"),blocked=j("BLOCKED_PREPARATION_HISTORY.json");
 c("blocked prior9093 never accepted",repair.blocked_old_core==="9093f9df732218b877df58b87b0ce38856af7d6f"&&blocked.status==="BLOCKED_UNACTIVATED"&&blocked.old_native_actions===0&&blocked.old_binding_published===false&&repair.current_approval===false);
 const frame=repair.controller.frames[0],before=repair.controller.complete_before,after=repair.controller.complete_after;
 c("repair controller exact old and current bytes",before===i.previousBlockedFiles["prepare_affine_nine_consumers_gate.py"].content&&after===t("prepare_affine_nine_consumers_gate.py"));
 c("repair descriptor-only single full inverse",repair.controller.frames.length===1&&before.split(frame.before).length===2&&after.split(frame.after).length===2&&before.replace(frame.before,frame.after)===after&&after.replace(frame.after,frame.before)===before&&frame.before===repair.old_descriptor&&frame.after===ct.target_descriptor_sha256);
 c("repair workflow byte-identical",t("research-serotine95-affine-nine-consumers.yml.txt")===i.previousBlockedFiles["research-serotine95-affine-nine-consumers.yml.txt"].content&&repair.workflow.changes===0);
 c("all35 callable regions unchanged by audit revision",eq(PR(before),PR(after))&&repair.regions.count===35&&repair.regions.all_unchanged===true);
 c("two exact audit corrections",rb.revisions.length===2&&rb.source_mathematics_unchanged===true&&rb.full_types_and_callers_unchanged===true&&rb.old_checks_not_approval===true&&rb.current_native_acceptance===false);
 for(const r of rb.revisions){const target=scope.targets.find(x=>x.module===r.module),audit=t(target.audit_path.slice(i.prefix.length+1)),f=r.frame;
  c(r.module+" full standalone audit correction",r.whole_audit_after===audit&&r.whole_audit_before.replace(f.before,f.after)===audit&&audit.replace(f.after,f.before)===r.whole_audit_before&&U.utf8encode(audit).length-U.utf8encode(r.whole_audit_before).length===103);
  c(r.module+" exact missing-context preamble",f.after===f.before+"open DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\n\n");
 }
 for(let n=0;n<scope.targets.length;n++){const x=scope.targets[n],s=x.source_path.slice(i.prefix.length+1),a=x.audit_path.slice(i.prefix.length+1);c(x.module+" no candidate proof change from blocked packet",t(s)===i.previousBlockedFiles[s].content);if(n!==2&&n!==4)c(x.module+" unmodified other audit",t(a)===i.previousBlockedFiles[a].content);}
 const im=j("preparation/FIVE_EVEN_UPPER_CLOCK_INPUTS_MANIFEST.json");
 c("16 complete current input shards",im.parts.length===16&&im.part_count===16);
 for(const p of im.parts)c("complete current input "+p.path,eq(pin(t(p.path)),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 c("whole2409995 input bytes",eq(pin(im.parts.map(p=>t(p.path)).join("")),im.whole)&&im.whole.bytes===2409995);
 c("current303 static reproduction exact",i.authorReproduction.actual_static_checks_passed===303&&i.authorReproduction.actual_static_checks_failed===0&&i.authorReproduction.generated_file_count===75&&i.authorReproduction.all_generated_texts_and_pins_match===true&&eq(i.authorReproduction,j("preparation/REPRODUCTION.json")));

 const gate=i.coreDelta.changes.filter(x=>x.path.startsWith(i.prefix+"/")),outside=i.coreDelta.changes.filter(x=>!x.path.startsWith(i.prefix+"/"));
 c("exact123 gate mutations",gate.length===123&&gate.filter(x=>!x.old).length===69&&gate.filter(x=>x.old&&x.current).length===25&&gate.filter(x=>!x.current).length===29);
 c("all actual gate paths bound",gate.filter(x=>x.current).every(x=>tree.get(x.path.slice(i.prefix.length+1))?.sha===x.current.sha));
 c("exact41 existing source-final additions",outside.length===41&&i.sourceFinalDelta.changes.length===41&&outside.every(x=>!x.old&&i.sourceFinalDelta.changes.some(y=>x.path===y.path&&y.current.sha===x.current.sha)));
 c("no lean tools workflow or source-tree mutation",i.coreDelta.changes.every(x=>x.path.startsWith("research/checkpoints/")));
 c("actual source-final parent custody",i.sourceFinalMetadata.sha==="514638717c1ebc5ed34dd1bb7975a2e5a1c923ed"&&eq(i.sourceFinalMetadata.parents.map(x=>x.sha),["0cea5c7a9eb0ff069f7fda4d79d82848f09f04a3"]));
 const graph=i.actualMetadata,parents=i.core.parents.map(x=>x.sha),reach=(from,to)=>{const q=[from],seen=new Set();while(q.length){const x=q.pop();if(x===to)return true;if(seen.has(x))continue;seen.add(x);for(const p of graph[x]?.parents||[])q.push(p.sha);}return false;};
 for(const p of i.ancestryPaths){const a=p.path_from_intended_parent;c("actual ancestry "+p.role+" "+(p.module||p.sha),parents.includes(a[0])&&a.at(-1)===p.sha&&a.slice(0,-1).every((x,k)=>graph[x]?.parents.some(v=>v.sha===a[k+1])));}
 for(const x of api.targets)c("all current source and genuine ancestors "+x.module,[x.source_origin.commit,x.audit_origin.commit,x.source_review.commit,x.author_final,x.genuine_source_review_final].every(sha=>reach(i.core.sha,sha)));
 c("unfrozen core awaits actual current controls",scope.status==="UNFROZEN"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null&&ct.reviewed_commit===null&&ct.source_snapshot===null);
 c("selected sources not expanded by outside documents",scope.targets.every(x=>!["ThirteenSixteenZeroIncomingObstruction","ThreeNineTwoSixEighteenFourIncomingProfile","ThirteenSevenZeroIncomingProfile","OneNineElevenIncomingProfile","FourEvenSelectedGrowth"].some(n=>x.module.endsWith(n))));
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-repaired-five-root-core-review-v1",status:failures.length?"CORE_SOURCE_BLOCKED":"CORE_SOURCE_PASS_BINDING_FINAL_REVIEW_PENDING",reviewed_commit:i.core.sha,source_snapshot:i.core.sha,new_module_count:5,new_endpoint_count:5,new_native_stages:15,old_module_count:6,target_descriptor_sha256:ct.target_descriptor_sha256,source_api_reviews_preserved:true,source_audit_changed:false,blockers:failures.map(x=>x.name),...ct.roles,checks,checks_passed:checks.length-failures.length,checks_failed:failures.length,reviewer:"Root95",preparer:"Incoming",independence:{current_control_author:false,selected_FourEleven_source_author:true,selected_TwoFive_source_reviewer:true,genuine_source_approvals_preserved_without_proof_execution:true},complete_current_core_versions:107,current_metadata_records:Object.keys(graph).length,native_runs:0,original_endpoint_requests:0,accepted_proof_replays:0,scalar_census:0,original196_status:"UNDECIDED"};
}