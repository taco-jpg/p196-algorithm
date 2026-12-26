function verifyEightRoot(inputs,U,G) {
 const checks=[],check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});};
 const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
 const pin=s=>{const b=U.utf8encode(s),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const {contract,scope,controller,baselineController,workflow,baselineWorkflow,delta,roles,source,audit,peer,peerText,authorSource,authorAudit,project,baselineProject,inventory,manifest}=inputs;
 check("exact_current_contract",contract.required_schema==="p196-r126-eight-ancestor-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&contract.reviewed_commit==="23bfac4283f86586c7458339dd02d1347b6530b8");
 check("final_manifest_snapshot",manifest.source_snapshot===contract.reviewed_commit&&manifest.source_pair==="6302c59bdcf51e300ed79542a0f15539f93b397d");
 check("scope_1_4_3_2",scope.targets.length===1&&scope.new_module_count===1&&scope.new_endpoint_count===4&&scope.new_native_stages===3&&scope.old_module_count===2);
 check("unfrozen",scope.status==="UNFROZEN"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 for(const[k,p]of Object.entries(contract.roles)){const q=pin(roles[k]);check("role_pin_"+k,q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===p.git_blob);}
 function deltaCheck(name,base,current,patches){let t=base;for(const p of patches){check(name+"_unique_"+p.name,t.split(p.before).length===2);t=t.replace(p.before,p.after);}check(name+"_whole_forward",t===current);for(const p of [...patches].reverse())t=t.replace(p.after,p.before);check(name+"_whole_inverse",t===base);}
 deltaCheck("controller",baselineController,controller,delta.controller_patches);deltaCheck("workflow",baselineWorkflow,workflow,delta.workflow_patches);
 check("controlled_delta_count",delta.controller_patches.length===16&&delta.workflow_patches.length===5);
 check("native_resources_unchanged",controller.includes("CAP=8*1024**3")&&controller.includes("BUDGET=1200")&&controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 check("full_native_stage_unchanged",!delta.controller_patches.some(p=>p.before.includes("def stage(")||p.before.includes("def prepare(")||p.before.includes("def restore_original_imports(")));
 const t=scope.targets[0];check("current_paired_origins",t.source_origin_commit==="6302c59bdcf51e300ed79542a0f15539f93b397d"&&t.audit_origin_commit===t.source_origin_commit);
 check("source_exact_author",source===authorSource);check("audit_exact_author",audit===authorAudit);check("genuine_source_peer_exact",roles.target_review===peerText);
 check("genuine_source_peer_pass",peer.reviewed_commit===t.source_origin_commit&&peer.checks_failed===0&&peer.blockers.length===0&&peer.native_acceptance===false&&peer.independent_of_source_author===true);
 check("source_peer_pin",t.original_source_review.commit==="94f89853860e0dfc338a42d8572e28e25aac1667"&&pin(peerText).sha256===t.original_source_review.sha256);
 const sm=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],am=[...audit.matchAll(/^example\b/gm)],types={},expanded={};
 check("four_full_types",sm.length===4&&am.length===4);
 for(let i=0;i<sm.length;i++){const m=sm[i],a=am[i],name=t.module+"."+m[1];const x=source.slice(m.index+m[0].length,source.indexOf(":=",m.index+m[0].length)).trim(),y=audit.slice(a.index+a[0].length,audit.indexOf(":=",a.index+a[0].length)).trim();types[name]=x;expanded[name]=y;check("full_type_"+i,x.startsWith(":")&&x===y&&x===peer.full_public_types[name]&&y===peer.full_expanded_types[name]);}
 check("ordered_full_endpoints",eq(Object.keys(types),t.endpoints)&&eq(types,inventory.modules[0].full_public_types)&&eq(expanded,inventory.modules[0].full_expanded_types));
 check("complete_source_prints",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints));
 check("complete_audit_prints",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),t.endpoints));
 check("source_import_is_accepted_seven",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness"]));
 check("no_proof_holes",!/\b(sorry|admit|sorryAx|native_decide)\b/.test(source+"\n"+audit)&&!/^axiom\b/m.test(source+"\n"+audit));
 check("target_descriptor",pin(JSON.stringify(sort(scope.targets))).sha256===contract.target_descriptor_sha256&&controller.includes('TARGET_DESCRIPTOR_SHA="'+contract.target_descriptor_sha256+'"'));
 check("accepted_dependency_records_unchanged",eq(project.old_modules,baselineProject.old_modules));
 check("exact_two_accepted_imports",eq(project.old_modules.map(x=>x.module),["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness"]));
 check("accepted_seven_reader",pin(roles.adapter).git_blob==="ca9f667e82a601737d5aee015b7236499a9e83c2"&&pin(roles.adapter).sha256==="56e9c4d945ad6d8f52d4145c9a2effc0912ccf1efca0ea2edf0a4c55a03782e4");
 check("accepted_seven_slot",pin(roles.seven_intake_slot).sha256==="f2d3276143589668ea8b48e9b5c8d271f4c12522eb6a05389f40f8b3b09d9416"&&JSON.parse(roles.seven_intake_slot).ready===true);
 check("no_accepted_proof_rerun",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&project.native_reexecution_of_old===0&&scope.canonical_verifier_invoked===false);
 check("native_cardinalities",controller.includes("assert len(self.receipts)==3 and len(self.accepted)==1")&&controller.includes('"endpoint_count":4,"explicit_imported_types":4')&&controller.includes("for index in range(1,2):"));
 check("workflow_branch_and_commands",workflow.includes("branches: [research/serotine95-eight-ancestor-native-20261224]")&&workflow.includes("timeout --signal=TERM --kill-after=10s 1200")&&workflow.includes("cancel-in-progress: false"));
 return {schema:"p196-root95-eight-native-controls-execution-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,full_public_types:types,full_expanded_types:expanded,native_execution:false,original_requests:0};
}
