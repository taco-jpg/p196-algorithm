function reviewReorderedFiveCore(J,H,PY,checkSources,reconstruct){
 const checks=[],C=(id,ok,evidence=null)=>checks.push({id,status:ok?"PASS":"FAIL",evidence});
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b)),pin=(t,x)=>{const h=H(t);return h.bytes===x.bytes&&h.sha256===x.sha256&&h.git_blob===(x.git_blob||x.git_blob_sha1);};
 const F=J.files,prep="preparation/five_propositional_reorder",M=JSON.parse(F[prep+"/INPUTS_MANIFEST.json"]);
 const inputText=M.parts.map(x=>F[x.path]).join(""),A=JSON.parse(inputText),B=A.baseline,scope=JSON.parse(F["scope.json"]),baseScope=JSON.parse(B["scope.json"].content);
 const core=J.identity.current_control_core,gate=J.identity.gate,order=[3,2,4,1,0],expectedModules=J.identity.requested_order;
 const manifest=JSON.parse(F["CURRENT_CORE_FILE_MANIFEST.json"]),entries=new Map(J.current_gate_tree.tree.map(x=>[x.path,x]));
 C("139 complete current text versions",Object.keys(F).length===139&&manifest.current_files.length===138&&manifest.self_excluded===true);
 for(const r of J.core_pins){const t=F[r.path],e=entries.get(r.path);C("current immutable text "+r.path,typeof t==="string"&&pin(t,r)&&e?.type==="blob"&&e.sha===r.git_blob&&e.size===r.bytes);}
 C("actual core metadata",J.core_metadata.sha===core&&J.core_metadata.tree.sha===J.identity.core_tree);
 C("actual core parent vector",eq(J.core_metadata.parents.map(x=>x.sha),["a82d456e8daec0a5fcf5d3f4cea125da09075e95","ee78a3a1332044da07728d1946fba9f69351b7c5"]));
 C("actual base and measured retirement distinct",A.base==="a82d456e8daec0a5fcf5d3f4cea125da09075e95"&&A.failed_retirement==="d58e4f5fc4525c869515d18bf279f1c16c965315");
 C("explicit ordered five targets",eq(scope.targets.map(x=>x.module),expectedModules)&&eq(scope.targets.map(x=>x.module),order.map(i=>baseScope.targets[i].module)));
 C("fixed five/full5/15/old6 scope",scope.new_module_count===5&&scope.new_endpoint_count===5&&scope.new_native_stages===15&&scope.old_module_count===6);
 C("source core remains unfrozen",scope.status==="UNFROZEN"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 const rows=scope.targets.map(t=>{const e=J.expected_selection.targets.find(x=>x.module===t.module);return{role:t.module.split(".").pop(),source:F[t.source_path.slice(gate.length+1)],audit:F[t.audit_path.slice(gate.length+1)],report:JSON.parse(F[t.original_source_review.local_file]),report_text:F[t.original_source_review.local_file],report_pin:{bytes:e.original_source_review.bytes,sha256:e.original_source_review.sha256,git_blob:e.original_source_review.git_blob},expected_imports:e.imports,expected_source_commit:e.source_origin_commit};});
 const source=checkSources(rows,H);
 for(const x of source.checks)checks.push({id:"source contract: "+x.id,status:x.status,evidence:null});
 C("actual copied genuine review identities",rows.every((r,i)=>pin(r.report_text,r.report_pin)&&eq(scope.targets[i].original_source_review,J.expected_selection.targets[i].original_source_review)));
 const locators=Object.fromEntries(rows.map((r,i)=>[r.role,scope.targets[i].original_source_review]));
 const expected=reconstruct(rows,source.extracted,locators,JSON.parse(B["PROJECT_CLOSURE.json"].content),gate,H);
 C("independent exact target descriptors",eq(scope.targets,J.expected_selection.targets)&&expected.descriptor_json===J.expected_selection.descriptor_json);
 C("independent current descriptor",expected.target_descriptor_sha256==="81f8ecd7c4b8e7c08ff415b3b0a723d1ed72ac491ee4abaf5228574e93c7f130");
 C("independent complete full type inventory",F["FULL_TYPE_INVENTORY.json"]===expected.inventory_text&&F["FULL_TYPE_INVENTORY.json"]===J.expected_selection.inventory_text);
 C("independent complete project closure",F["PROJECT_CLOSURE.json"]===expected.project_text&&F["PROJECT_CLOSURE.json"]===J.expected_selection.project_text);
 const inv=JSON.parse(F["FULL_TYPE_INVENTORY.json"]),oldInv=JSON.parse(B["FULL_TYPE_INVENTORY.json"].content),api=JSON.parse(F["SOURCE_API_BINDINGS.json"]);
 C("all full types retained by module",inv.modules.every(x=>eq(x,oldInv.modules.find(y=>y.module===x.module))));
 C("API inventory follows actual new order",eq(api.targets.map(x=>x.module),expectedModules));


 for(let i=0;i<5;i++){
  const t=scope.targets[i],e=source.extracted[i],old=baseScope.targets[order[i]],row=rows[i],a=api.targets[i];
  C("slot "+(i+1)+" complete audit bytes",t.audit_path===gate+"/sources/ImportedAudit"+(i+1)+".lean.txt"&&row.audit===B[old.audit_path.slice(gate.length+1)].content);
  C("slot "+(i+1)+" complete endpoint and imports",eq(t.endpoints,e.endpoints)&&eq(t.imports,e.imports)&&a.source_origin.commit===t.source_origin_commit&&a.audit_origin.commit===t.audit_origin_commit);
  C("slot "+(i+1)+" all literal raw and full type maps",eq(a.raw_public_types,inv.modules[i].raw_public_types)&&eq(a.raw_expanded_types,inv.modules[i].raw_expanded_types)&&eq(a.full_public_types,inv.modules[i].full_public_types)&&eq(a.full_expanded_types,inv.modules[i].full_expanded_types));
  if(i<4)C("unchanged per-module source and report "+t.module,row.source===B[old.source_path.slice(gate.length+1)].content&&row.report_text===B[old.original_source_review.local_file].content);
 }
 const O=JSON.parse(F["ORDER_AND_AUDIT_PERMUTATION.json"]);
 C("permutation explicitly inverse-bound",eq(O.old_index_for_each_new_index,order)&&eq(O.before_modules,baseScope.targets.map(x=>x.module))&&eq(O.after_modules,expectedModules)&&O.whole_permutation_inverse_verified===true&&O.all_per_module_full_audit_bytes_unchanged===true);
 for(let i=0;i<O.audit_frames.length;i++){const f=O.audit_frames[i];C("whole audit-slot frame "+i,f.complete_before===B[f.path].content&&f.complete_after===F[f.path]&&pin(f.complete_before,f.before_pin)&&pin(f.complete_after,f.after_pin)&&f.complete_after===B["sources/ImportedAudit"+(order[i]+1)+".lean.txt"].content);}
 C("five whole audit slot frames",O.audit_frames.length===5);
 const repair=JSON.parse(A.source_delta.content),oldSource=B[baseScope.targets[0].source_path.slice(gate.length+1)].content,newSource=rows[4].source;
 C("exact new private tail source frame",oldSource.split(repair.complete_before).length===2&&oldSource.replace(repair.complete_before,repair.complete_after)===newSource&&newSource.replace(repair.complete_after,repair.complete_before)===oldSource);
 C("exact thirteen-byte change",H(newSource).bytes-H(oldSource).bytes===13&&repair.bytes_added===13&&repair.private_declaration==="growing_four_even_third");
 C("private tactic contribution disclosed",repair.repair_suggester==="R126"&&repair.source_author==="Root95"&&rows[4].report.reviewer!==rows[4].report.source_author);
 C("current Four genuine and paired origin",rows[4].report.reviewed_commit==="bbad34dfec19bf87b4f8af99692924d4365a01be"&&scope.targets[4].original_source_review.commit==="f788f1ac111a638a1aabd79133e17a188bc20073");
 const D=JSON.parse(F["CONTROL_DELTA.json"]),before=B["prepare_affine_nine_consumers_gate.py"].content,after=F["prepare_affine_nine_consumers_gate.py"];
 C("four controller frames zero workflow",D.controller.patches.length===4&&D.workflow.patches.length===0);
 C("whole independent executable reconstruction",after===J.expected_controller.minimal_text);
 let transformed=before;
 for(const [i,f]of D.controller.patches.entries()){C("unique forward global frame "+i,transformed.split(f.before).length===2);transformed=transformed.replace(f.before,f.after);}
 C("whole controller forward equality",transformed===after&&D.controller.complete_before===before&&D.controller.complete_after===after);
 for(const [i,f]of [...D.controller.patches].reverse().entries()){C("unique inverse global frame "+i,transformed.split(f.after).length===2);transformed=transformed.replace(f.after,f.before);}
 C("whole controller inverse equality",transformed===before);
 C("whole workflow unchanged",F["research-serotine95-affine-nine-consumers.yml.txt"]===B["research-serotine95-affine-nine-consumers.yml.txt"].content&&D.workflow.complete_before===D.workflow.complete_after&&D.workflow.complete_after===F["research-serotine95-affine-nine-consumers.yml.txt"]);
 const oldRegions=PY(before),newRegions=PY(after),fb=JSON.parse(F["FUNCTION_BINDINGS.json"]).controller;
 C("35 current regions documented",oldRegions.length===35&&newRegions.length===35&&fb.total_regions===35&&fb.unchanged_regions===35);
 for(const r of newRegions){const old=oldRegions.find(x=>x.name===r.name&&x.kind===r.kind),doc=fb.regions.find(x=>x.name===r.name&&x.kind===r.kind);C("unchanged runtime region "+r.name,old?.body===r.body&&doc?.unchanged===true&&pin(r.body,doc.after)&&pin(old.body,doc.before));}
 C("32 whole callables two nested closures",newRegions.filter(x=>x.kind==="def"&&!x.name.startsWith("NativeGate.stage.")).length===32&&newRegions.filter(x=>x.name.startsWith("NativeGate.stage.")).length===2&&fb.unchanged_whole_callables===32&&fb.unchanged_nested_closures===2);


 const custody=["original_provider.py","restore_original_members.py","ORIGINAL_GIT_BINDINGS.json","INTAKE.json","ADDITIONAL_ORIGINAL_IMPORTS.json","RESTORATION_CONTRACT.json","RESTORATION_DELTA.json","minimal-dependency-closure.json"];
 for(const name of custody)C("unchanged original custody "+name,F[name]===B[name].content);
 const graft=JSON.parse(F["ORIGINAL_GIT_BINDINGS.json"]).grafts;
 C("111 original grafts and six original modules",graft.length===111&&JSON.parse(F["PROJECT_CLOSURE.json"]).old_modules.length===6);
 for(const g of graft){const e=entries.get(g.path);C("original graft metadata only "+g.path,e?.sha===g.git_blob&&e.size===g.bytes);}
 C("unchanged original-member subtree",entries.get("original-members")?.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
 const baseline=JSON.parse(F["BASELINE_BINDINGS.json"]),excluded=baseline.actual_accepted_exclusions;
 C("55 actual distinct established exclusions",excluded.length===55&&new Set(excluded).size===55&&eq(excluded,JSON.parse(F["PREPARATION_MANIFEST.json"]).known_accepted_targets_excluded));
 C("no accepted module selected",!scope.targets.some(x=>excluded.includes(x.module)));
 const failed=JSON.parse(A.saved_failure.content),prior=JSON.parse(A.prior_failure.content);
 C("latest saved failure is actual97/0 zero acceptance",failed.identity.head==="4d109e84a384e302a7537f3eacdabe0fb40bc592"&&failed.identity.run_id===52054649266&&failed.checks_passed===97&&failed.checks_failed===0&&failed.accepted.length===0);
 C("latest first failure and four unattempted retained",eq(failed.partition.failed,[baseScope.targets[0].module])&&eq(failed.partition.unattempted,baseScope.targets.slice(1).map(x=>x.module)));
 C("both measured failed attempts retained",prior.identity.run_id===52048545179&&prior.accepted.length===0&&JSON.parse(F["NATIVE_ATTEMPT_LINEAGE.json"]).failure_history.length===2);
 C("new order advances only unaccepted modules",eq(scope.targets.slice(0,4).map(x=>x.module),[baseScope.targets[3].module,baseScope.targets[2].module,baseScope.targets[4].module,baseScope.targets[1].module])&&scope.targets[4].module===failed.partition.failed[0]);
 for(const r of J.actual_origins)C("complete immutable input origin "+r.key,r.actual_path_exact===true&&r.path_binding.entry.sha===r.pin.git_blob&&r.path_binding.entry.size===r.pin.bytes);
 const actual=new Map(J.ancestry.map(r=>[r.actual.sha,r.actual])),expectedMeta=new Map(A.metadata.map(x=>[x.sha,x]));
 for(const [sha,m]of expectedMeta){const a=actual.get(sha);C("actual ancestry "+sha,a?.tree.sha===m.tree&&eq(a.parents.map(x=>x.sha),m.parents));}
 const reaches=path=>path.length>0&&path.every((sha,i)=>i===path.length-1||actual.get(sha)?.parents.some(x=>x.sha===path[i+1]));
 for(const r of A.required_source_ancestors)C("selected actual ancestor "+r.role+" "+r.module,reaches(r.path_from_planned_parent)&&J.core_metadata.parents.some(x=>x.sha===r.path_from_planned_parent[0])&&r.path_from_planned_parent.at(-1)===r.sha);
 C("all 25 selected source/audit/author/peer/final paths",A.required_source_ancestors.length===25);
 C("measured retirement actual ancestor",actual.get(A.new_source.commit)?.parents.some(x=>x.sha===A.failed_retirement)&&eq(actual.get(A.failed_retirement)?.parents.map(x=>x.sha),["4d109e84a384e302a7537f3eacdabe0fb40bc592"]));
 C("actual core has no active native workflow",J.workflows.tree.sha===J.workflows.binding.entry.sha&&!J.workflows.tree.truncated&&!J.workflows.tree.tree.some(x=>x.path==="research-serotine95-affine-nine-consumers.yml"));
 C("118 exact core changes only in gate",J.core_delta.length===118&&J.core_delta.filter(x=>x.status==="added").length===92&&J.core_delta.filter(x=>x.status==="modified").length===26&&J.core_delta.every(x=>x.path.startsWith(gate+"/")));
 const md=JSON.parse(F["METADATA_DELTA.json"]);
 for(const f of md.frames){const origin=J.actual_origins.find(r=>r.origin.commit===f.before_origin.commit&&r.origin.path===f.before_origin.path);C("complete metadata frame "+f.path,origin?.pin.git_blob===H(f.complete_before).git_blob&&pin(f.complete_before,f.before_pin)&&pin(f.complete_after,f.after_pin)&&f.complete_after===F[f.path]);}
 C("sixteen complete metadata frames",md.frames.length===16&&md.complete_frames===true&&md.metadata_only===true);


 const roles={controller:"prepare_affine_nine_consumers_gate.py",original_provider:"original_provider.py",workflow:"research-serotine95-affine-nine-consumers.yml.txt",project_closure:"PROJECT_CLOSURE.json",original_import_bindings:"INTAKE.json",original_graft_bindings:"ORIGINAL_GIT_BINDINGS.json",additional_original_imports:"ADDITIONAL_ORIGINAL_IMPORTS.json",additional_original_restorer:"restore_original_members.py"};
 const contract=JSON.parse(F["CONTROL_REVIEW_CONTRACT.json"]);
 for(const[role,name]of Object.entries(roles)){const r=contract.roles[role];C("exact native contract role "+role,r.path===gate+"/"+name&&pin(F[name],r));}
 C("eight exact native roles",Object.keys(contract.roles).length===8);
 C("native schema status counts and descriptor",contract.required_schema==="p196-r95-affine-nine-consumers-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.new_module_count===5&&contract.new_endpoint_count===5&&contract.new_native_stages===15&&contract.old_module_count===6&&contract.target_descriptor_sha256===expected.target_descriptor_sha256&&contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&contract.blockers.length===0);
 C("core native identities intentionally unset",contract.reviewed_commit===null&&contract.source_snapshot===null);
 const ready=JSON.parse(F["READINESS.json"]),pm=JSON.parse(F["PREPARATION_MANIFEST.json"]);
 C("activation and fresh objects remain unrequested",ready.activation_allowed===false&&ready.original_intake_required===false&&ready.new_native_calls===0&&ready.activation_base===null&&pm.expected_native_head===null&&pm.current_controls.root===null&&pm.current_controls.independent===null);
 C("all forty-two author input parts complete",M.parts.length===42&&M.parts.every(x=>pin(F[x.path],x))&&pin(inputText,M.whole));
 C("separate395 author result and83 generated outputs",J.author_reproduction.checks_passed===395&&J.author_reproduction.checks_failed===0&&J.author_reproduction.generated_files===83&&J.author_reproduction.complete_generated_files_match_current_core===true);
 C("reviewer old-order assertion correction retained",J.preparatory_correction.initial_result.checks_failed===1&&J.preparatory_correction.candidate_source_changed===false&&J.preparatory_correction.after==="[5,9,9,13,13]");
 C("all review operations restricted to static text",Object.values(J.authority).every(x=>x===0));
 const bad=checks.filter(x=>x.status==="FAIL");return{schema:"p196-r126-reordered-five-core-control-checks-v1",status:bad.length?"FAIL":"CURRENT_CORE_CHECKS_PASS_FINAL_BINDING_PENDING",checks_passed:checks.length-bad.length,checks_failed:bad.length,checks,failed_checks:bad,reviewed_core:core,target_descriptor_sha256:expected.target_descriptor_sha256,source_contract_checks:source.checks_passed,source_contract_failures:source.checks_failed,source_extracted:source.extracted,roles:Object.fromEntries(Object.entries(roles).map(([r,n])=>[r,{path:gate+"/"+n,...H(F[n])}])),final_binding_reviewed:false,current_native_approval:false,authority:J.authority};
}
