function reviewReorderedFive(I,H,P,PY,V){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),F=I.files,B=I.baseline,j=n=>JSON.parse(F[n]),S=j("scope.json"),K=j("CONTROL_REVIEW_CONTRACT.json"),T=j("FULL_TYPE_INVENTORY.json"),PR=j("PROJECT_CLOSURE.json"),OLD=JSON.parse(B["scope.json"]),pre=I.prefix;
 const eq=V.same,pin=(s,p)=>{const q=H(s);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===(p.git_blob||p.git_blob_sha1||p.git_blob_sha);};
 const brief=m=>({sha:m.sha,tree:m.tree.sha,parents:m.parents.map(x=>x.sha)});
 C("actual core metadata",I.coreMeta.sha===I.core&&I.coreMeta.tree.sha===I.coreTree);
 C("actual ordered core parents",eq(brief(I.coreMeta).parents,["a82d456e8daec0a5fcf5d3f4cea125da09075e95","ee78a3a1332044da07728d1946fba9f69351b7c5"]));
 for(const m of I.preparationMetadata)C("actual ancestry record "+m.sha,eq(brief(I.actualMetadata[m.sha]),m));
 C("all25 source roles retained",I.requiredSourceAncestors.length===25);
 for(const p of I.requiredSourceAncestors)C("actual reachable source role "+p.role+" "+p.module,p.path_from_planned_parent.at(-1)===p.sha&&brief(I.coreMeta).parents.includes(p.path_from_planned_parent[0])&&p.path_from_planned_parent.every((sha,n)=>n===p.path_from_planned_parent.length-1||I.actualMetadata[sha]?.parents.some(q=>q.sha===p.path_from_planned_parent[n+1])));
 C("actual gate subtree",I.gateTree===I.gateLeaf.sha&&I.gateLeaf.type==="tree");
 C("complete actual core delta",I.coreDelta.changes.length===I.expectedCoreChanges&&I.coreDelta.changes.every(x=>x.current&&x.path.startsWith(pre+"/")));
 C("original member subtree preserved",I.originalMembers.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc");
 C("inactive native workflow",I.activeWorkflow===null);
 const manifest=j("CURRENT_CORE_FILE_MANIFEST.json");C("complete core manifest",Object.keys(F).length===manifest.current_files.length+1);
 for(const p of manifest.current_files){C("complete current blob "+p.path,pin(F[p.path],p));C("actual tree member "+p.path,I.coreLeaves[p.path]?.sha===p.git_blob&&I.coreLeaves[p.path]?.size===p.bytes);}
 C("manifest own actual leaf",H(F["CURRENT_CORE_FILE_MANIFEST.json"]).git_blob===I.coreLeaves["CURRENT_CORE_FILE_MANIFEST.json"].sha);
 C("explicit five order",eq(S.targets.map(x=>x.module),I.plannedOrder));
 C("five full types fifteen stages old six",S.new_module_count===5&&S.new_endpoint_count===5&&S.new_native_stages===15&&S.old_module_count===6);
 C("no premature freeze",S.status==="UNFROZEN"&&S.source_commit===null&&S.activation_base===null&&S.root_control_review===null&&S.independent_control_review===null);
 C("no old proof execution",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(x=>S[x]===0)&&S.canonical_verifier_invoked===false&&S.pending119_dependencies.length===0);
 const c=F["prepare_affine_nine_consumers_gate.py"],b=B["prepare_affine_nine_consumers_gate.py"],globals=["EXPECTED_MODULES","EXPECTED_ENDPOINTS","TARGET_DESCRIPTOR_SHA","INPUT_PINS"];
 function mask(s){for(const n of globals){const start=s.indexOf(n+"=");if(start<0)throw Error("global "+n);let a=start+n.length+1,i=a,depth=0,quoted=false,esc=false;for(;i<s.length;i++){const ch=s[i];if(quoted){if(esc)esc=false;else if(ch==="\\")esc=true;else if(ch==='"')quoted=false;continue;}if(ch==='"'){quoted=true;continue;}if(ch==="["||ch==="{")depth++;if(ch==="]"||ch==="}"){depth--;if(depth===0){i++;break;}}if(depth===0&&ch==="\n")break;}s=s.slice(0,a)+'"REVIEWED_GLOBAL"'+s.slice(i);}return s;}
 const D=j("CONTROL_DELTA.json");
 C("complete four-frame controller forward",D.controller.patches.length===4&&D.controller.complete_before===b&&D.controller.complete_after===c&&V.forward(b,D.controller.patches)===c);
 C("complete four-frame controller inverse",V.forward(c,D.controller.patches,true)===b);
 C("only four explicit globals changed",mask(c)===mask(b));
 C("controller exact new module order",eq(V.assignment(c,"EXPECTED_MODULES"),I.plannedOrder));
 C("controller exact new endpoint order",eq(V.assignment(c,"EXPECTED_ENDPOINTS"),S.targets.flatMap(x=>x.endpoints)));
 C("controller old-six unchanged",eq(V.assignment(c,"EXPECTED_OLD_MODULES"),V.assignment(b,"EXPECTED_OLD_MODULES")));
 C("current descriptor hashes entire ordered target list",V.assignment(c,"TARGET_DESCRIPTOR_SHA")===H(V.stable(S.targets)).sha256&&K.target_descriptor_sha256===H(V.stable(S.targets)).sha256);
 const ip=V.assignment(c,"INPUT_PINS"),op=V.assignment(b,"INPUT_PINS");
 C("same pinned runtime input names",eq(Object.keys(ip).sort(),Object.keys(op).sort()));
 for(const [n,p]of Object.entries(ip)){const h=H(F[n]);C("controller exact runtime pin "+n,h.bytes===p.bytes&&h.sha256===p.sha256);if(!["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json"].includes(n))C("unchanged runtime pin "+n,eq(p,op[n]));}
 const nr=PY(c),or=PY(b);C("all35 Python regions retained",nr.length===35&&or.length===35);
 for(let n=0;n<or.length;n++)C("complete unchanged Python region "+or[n].name,nr[n].name===or[n].name&&nr[n].body===or[n].body);
 for(const [role,p]of Object.entries(K.roles)){const n=p.path.slice(pre.length+1);C("current contract role pin "+role,pin(F[n],p));if(!["controller","project_closure"].includes(role))C("whole runtime role unchanged "+role,F[n]===B[n]);}
 const bp=JSON.parse(B["PROJECT_CLOSURE.json"]);C("same six complete old module records",eq(PR.old_modules,bp.old_modules)&&PR.old_modules.length===6);
 C("project exact topological order",eq(PR.project_order,[...PR.old_modules.map(x=>x.module),...I.plannedOrder]));
 C("project selected targets exact",eq(PR.new_modules.map(x=>x.module),I.plannedOrder));
 C("type inventory exact reordered modules",eq(T.modules.map(x=>x.module),I.plannedOrder));
 C("111 original grafts unchanged",F["ORIGINAL_GIT_BINDINGS.json"]===B["ORIGINAL_GIT_BINDINGS.json"]&&JSON.parse(F["ORIGINAL_GIT_BINDINGS.json"]).grafts.length===111);
 for(const name of ["RESTORATION_CONTRACT.json","RESTORATION_DELTA.json","minimal-dependency-closure.json","ADDITIONAL_ORIGINAL_IMPORTS.json","restore_original_members.py"])C("whole restoration preserved "+name,F[name]===B[name]);
 const priorBy=new Map(OLD.targets.map(t=>[t.module,t]));
 for(let n=0;n<5;n++){const t=S.targets[n],o=priorBy.get(t.module),sn=t.source_path.slice(pre.length+1),an=t.audit_path.slice(pre.length+1),oldAudit=o.audit_path.slice(pre.length+1),rf=t.original_source_review,r=JSON.parse(F[rf.local_file]),pub=P.declarations(F[sn]).filter(x=>!x.private),ae=P.auditExamples(F[an]),ep=t.endpoints[0];
 C("source pins "+t.module,pin(F[sn],{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));
 C("audit pins "+t.module,pin(F[an],{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
 C("audit slot explicitly reordered "+t.module,an==="sources/ImportedAudit"+(n+1)+".lean.txt"&&F[an]===B[oldAudit]);
 C("current genuine exact bytes "+t.module,pin(F[rf.local_file],rf)&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false&&r.checks_failed===0&&r.blockers.length===0);
 C("current genuine source audit pins "+t.module,pin(F[sn],r.source)&&pin(F[an],r.audit));
 C("genuine origins exact "+t.module,r.source.commit===t.source_origin_commit&&r.audit.commit===t.audit_origin_commit);
 C("public audit one full interface "+t.module,pub.length===1&&ae.length===1&&t.endpoints.length===1&&t.explicit_imported_types===1);
 const raw=pub[0].raw_type,args=P.explicitArguments(raw),app=ae[0].body.trim().replace(/^by\s+exact\s+/,"");
 C("complete literal type join "+t.module,raw===ae[0].raw_type&&T.modules[n].raw_public_types[ep]===raw&&T.modules[n].raw_expanded_types[ep]===raw&&r.raw_public_types[ep]===raw&&r.raw_expanded_types[ep]===raw);
 C("exact imported application "+t.module,app===ep+" "+args.join(" "));
 C("standalone audit scope "+t.module,F[an].slice(0,F[an].indexOf("example")).includes("open DecimalDigits FoldedDecimal Lychrel196")&&F[an].includes("set_option autoImplicit false")&&F[an].includes("set_option Elab.async false"));
 C("direct dependencies old-six only "+t.module,t.imports.every(x=>PR.old_modules.some(y=>y.module===x)));
 C("no proof escape "+t.module,!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(F[sn].replace(/--[^\n]*/g,"")));
 if(!t.module.endsWith(".FourElevenEvenThirdIncomingProfile")){C("other source unchanged "+t.module,F[sn]===B[sn]);C("other genuine unchanged "+t.module,F[rf.local_file]===B[rf.local_file]);C("other descriptor changes audit slot alone "+t.module,eq({...t,audit_path:o.audit_path},o));}
 else{C("new Four actual source origin",t.source_origin_commit==="bbad34dfec19bf87b4f8af99692924d4365a01be"&&t.audit_origin_commit===t.source_origin_commit);C("new Four genuine actual origin",rf.commit==="f788f1ac111a638a1aabd79133e17a188bc20073");C("new Four exact reviewed content",F[sn]===I.newFourSource&&F[rf.local_file]===I.newFourReview);}}
 const ns=F["sources/FourElevenEvenThirdIncomingProfile.lean.txt"],os=B["sources/FourElevenEvenThirdIncomingProfile.lean.txt"],nd=P.declarations(ns),od=P.declarations(os);
 C("exact13 byte propositional repair",H(ns).bytes-H(os).bytes===13&&os.replace("Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at * <;> omega","Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at * <;> simp_all <;> omega")===ns);
 C("all17 declarations preserved",nd.length===17&&od.length===17);
 for(let n=0;n<17;n++){C("same declaration type "+nd[n].name,nd[n].name===od[n].name&&nd[n].raw_type===od[n].raw_type);if(nd[n].name!=="growing_four_even_third")C("same entire other declaration "+nd[n].name,nd[n].whole===od[n].whole);}
 const L=j("NATIVE_ATTEMPT_LINEAGE.json");C("55 exclusions exact",eq(L.known_accepted_targets_excluded,I.acceptedExclusions)&&L.known_accepted_targets_excluded.length===55);
 C("all targets previously unaccepted",S.targets.every(t=>!L.known_accepted_targets_excluded.includes(t.module)));
 C("both native failures retained",I.failurePreservationVerified===true);
 for(const key of ["FAILED_ORIGINAL_RESULT.json","FAILED_ORIGINAL_LATCH.json","EARLIER_FAILED_ORIGINAL_RESULT.json","EARLIER_FAILED_ORIGINAL_LATCH.json"])C("complete saved original frame "+key,F["five-propositional-reorder-baseline/"+key]===I.savedFailureBodies[key]);
 C("two explicit historical failures",L.failure_history.length===2&&L.failure_history.every(x=>x.accepted_module_count===0&&x.partition.accepted.length===0&&x.partition.failed.length===1&&x.partition.unattempted.length===4));
 C("no original re-acquisition or replay",L.accepted_proof_reexecutions===0&&L.native_actions===0&&L.original_transcript_reparsed===false);
 C("author preparation separately reproduced",I.authorReproducedExactly===true&&I.authorReproduction.checks_failed===0);
 C("actual joint receiving sole core",eq(brief(I.jointMeta).parents,[I.core]));
 C("exact eight documentary receiving paths",I.jointDelta.changes.length===8&&I.jointDelta.changes.filter(x=>!x.old).length===1&&I.jointDelta.changes.every(x=>x.current&&x.path.startsWith(pre+"/")));
 C("six prepared binding changes retained exactly",I.preparedBindingDelta.changes.length===6&&I.preparedBindingDelta.changes.every(x=>eq(x,I.jointDelta.changes.find(y=>y.path===x.path))));
 const allowed={"scope.json":["source_commit"],"CONTROL_REVIEW_CONTRACT.json":["reviewed_commit","source_snapshot"],"READINESS.json":["source_commit"],"PREPARATION_MANIFEST.json":["source_commit","reviewed_commit"]};
 for(const [n,fields]of Object.entries(allowed)){const a=JSON.parse(F[n]),b=JSON.parse(I.bindingFiles[n]);for(const k of fields){C("exact null-to-core "+n+"/"+k,a[k]===null&&b[k]===I.core);a[k]=I.core;}C("whole binding frame "+n,eq(a,b));}
 for(const x of I.preparedBindingDelta.changes){const n=x.path.slice(pre.length+1);C("whole actual receiving binding "+n,H(I.bindingFiles[n]).git_blob===x.current.sha&&H(I.bindingFiles[n]).bytes===x.current.size);}
 const receipt=JSON.parse(I.finalReceipt),q=JSON.parse(I.qualification),extra=I.jointDelta.changes.filter(x=>!I.preparedBindingDelta.changes.some(y=>y.path===x.path));
 C("two extra receipt and qualification paths",extra.length===2&&extra.every(x=>["PUBLICATION_READBACK.json","FIVE_PROPOSITIONAL_REORDER_PUBLICATION_QUALIFICATION.json"].includes(x.path.slice(pre.length+1))));
 for(const x of extra){const n=x.path.slice(pre.length+1),s=n==="PUBLICATION_READBACK.json"?I.finalReceipt:I.qualification;C("whole current receiving extra "+n,H(s).git_blob===x.current.sha&&H(s).bytes===x.current.size);}
 C("joint receipt actual core metadata",eq(receipt.actual_core,brief(I.coreMeta))&&receipt.required_reviewed_commit===I.core&&receipt.source_snapshot===I.core);
 C("joint binding null standalone identity",receipt.binding_publication.standalone_binding_commit===null&&q.standalone_binding_commit===null&&receipt.binding_publication.expected_receiving_parent===I.core);
 C("both failed standalone submissions preserved",q.failed_standalone_plan.submissions.length===2&&q.failed_standalone_plan.prepared_tree==="654c68015052ee310bf6990d5be21f55dbc85d9b");
 C("receipt accounting all147 versions",receipt.complete_core_current_file_count===139&&receipt.complete_core_reads.length===139&&receipt.prepared_binding_file_count===6&&Object.keys(q.unchanged_six_binding_files).length===6);
 C("preparer395 and38 separately attributed",receipt.returned_core_text_reproduction.checks_passed===395&&receipt.returned_core_text_reproduction.checks_failed===0&&receipt.binding_checks.checks_passed===38&&receipt.binding_checks.checks_failed===0);
 C("joint runtime unchanged",["controller","workflow","sources","audits","genuine_source_reports","old6","old111grafts"].every(k=>q.unchanged_runtime[k]===true)&&q.unchanged_runtime.accepted_exclusions===55&&q.unchanged_runtime.descriptor===K.target_descriptor_sha256);
 C("joint receipt still unfrozen",receipt.scope_status==="UNFROZEN"&&receipt.current_root_control_review===null&&receipt.current_independent_control_review===null&&receipt.activation_base===null);
 return{schema:"p196-root95-reordered-five-control-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,blockers:checks.filter(x=>!x.pass).map(x=>x.name),original196_status:"UNDECIDED"};
}
