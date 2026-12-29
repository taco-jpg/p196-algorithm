function checkRequired10Author(x,hash,sha1,pyBlock){
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(name,ok)=>checks.push({name,status:ok?"PASS":"FAIL"});
 function identity(name,text,pin){const d=hash(text);ck(name+" raw identity",d.sha256===pin.sha256&&d.bytes===pin.bytes&&sha1("blob "+d.bytes+"\0"+text)===pin.blob);}
 for(const [role,p]of Object.entries(x.programs)){identity(role,p.current.text,p.current.pin);ck(role+" prior exact roundtrip retained",p.delta.forward_exact===true&&p.delta.inverse_exact===true);}
 ck("eight programs and71 exact regions",Object.keys(x.programs).length===8&&Object.values(x.programs).reduce((n,p)=>n+p.delta.regions.length,0)===71);
 for(const [name,m]of Object.entries(x.metadata))identity(name,JSON.stringify(m.current.body,null,2)+"\n",m.current.pin);
 const g=x.programs.gate,w=x.programs.wrapper,p=x.programs.publication_helper;
 for(const n of ["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"])ck("gate protected "+n,pyBlock(g.current.text,n)===pyBlock(g.baseline.text,n));
 ck("gate validate_plan only438 to439",pyBlock(g.current.text,"validate_plan")===pyBlock(g.baseline.text,"validate_plan").replace("c['verified_dependency_count'] == 438","c['verified_dependency_count'] == 439"));
 for(const n of ["need","sha","hash_file","guarded","write_json","valid_inventory","files","new_target","recovered_target","encode_object","copy_checked"])ck("publisher protected "+n,pyBlock(p.current.text,n)===pyBlock(p.baseline.text,n));
 ck("publication Inputs literal",pyBlock(p.current.text,"Inputs","class")===pyBlock(p.baseline.text,"Inputs","class"));
 for(const n of ["digest","safe","public"])ck("wrapper protected "+n,pyBlock(w.current.text,n)===pyBlock(w.baseline.text,n));
 const config=x.metadata.CONFIG.current.body,records=x.metadata.SOURCE_RECORDS.current.body,inv=x.metadata.SOURCE_INVENTORY.current.body,spec=x.metadata.TARGET_SPEC.current.body,staged=x.metadata.STAGED_FILES.current.body,graph=x.metadata.IMPORT_CLOSURE.current.body,recipe=x.metadata.SOURCE_RECIPE.current.body;
 const targets=records.targets,order=records.source_order;
 ck("only original16 indices1 through10",targets.length===10&&targets.every((t,j)=>t.index===j&&t.prior_remaining16_source03_index===j+1)&&same(order,x.original16.target_order.slice(1,11)));
 ck("twelve endpoint audits",targets.reduce((n,t)=>n+t.endpoints.length,0)===12&&config.audit_count===12);
 ck("accepted target0 never staged as new",!order.includes("P196.UniformSixRelaxationProbe.Query22C0ThirteenOneExcluded"));
 for(const [j,t]of targets.entries()){const old=x.original16.targets[j+1];ck("target"+j+" retained imports and audit",same(t.imports,old.imports)&&same(t.endpoints,old.endpoints)&&t.audit.blob===old.audit.blob&&t.audit.sha256===old.audit.sha256&&t.audit.bytes===old.audit.bytes);if(j>0)ck("target"+j+" retained source",t.source.blob===old.source.blob&&t.source.sha256===old.source.sha256&&t.source.bytes===old.source.bytes&&same(t.source_peer,old.source_peer));}
 ck("first source exact two-warning repair",targets[0].source.blob==="3cff65655439b07bccc461ce949c988a45560adf"&&targets[0].source.sha256==="25b61807449ee729ee5011720f9c2ea8b0381ba55e6e5ce83b5e727fc391b285"&&targets[0].source.bytes===6120&&targets[0].source_peer.blob==="3a319ce6b5df4f17270d1675ef18f7468d952a5c");
 ck("five other targets retained",records.preserved_other_five_records.length===5&&same(records.preserved_other_five_records.map(t=>t.module),x.original16.target_order.slice(11)));
 ck("metadata orders and counts agree",[inv,spec,recipe,graph].every(v=>same(v.source_order,order))&&[inv,spec,records].every(v=>v.target_count===10&&v.audit_count===12));
 ck("inventory exact current records",same(inv.records,targets));
 ck("all new targets remain pending",targets.every(t=>t.native_acceptance===false)&&config.native_authority===false&&records.accepted_targets_recompiled===0);
 ck("distinct ThirteenOne projection",config.selected_context.blob==="29509623272f4192228a1227e60a0dc24e1df19b"&&config.canonical_context.blob==="a66a61ee6a90d3b07e386133abaf2d0fa58c68c5"&&config.root_admission.blob==="aacd5281e6f8dc58c7949154c7a979c4d5de7f60");
 ck("source and minimum peers adopted",config.source_peer.blob==="3a319ce6b5df4f17270d1675ef18f7468d952a5c"&&config.minimum_independent_peer.blob==="3650cc8120640fe496e8aac8cf1d7f30205a88f3"&&config.minimum_peer_status==="ROOT_ADOPTED285_METADATA_ONLY");
 ck("actual447/444 remains separate",config.global_authority.selected.blob==="70df2ebf746d63d010a442808766452020390c14"&&config.global_authority.canonical.blob==="8a8e735b561e05513402e1291525d715f03977ed");
 ck("sole prior actual receipt",config.parent==="43492edbd8c0c6fa98d1ec2c2b4b503e77deb6e3"&&config.parent_tree==="47ffaf2b8b557eaaf27ce3be0fc54e156b032bed");
 ck("previous native1/1/1 closed",same(config.closed_previous_attempt.counts,{log:1,carrier:1,decode:1})&&config.closed_previous_attempt.accepted===1&&config.closed_previous_attempt.failed===1&&config.closed_previous_attempt.unstarted===14);
 const expectedFiles=JSON.parse(JSON.stringify(x.projection.files));
 for(const t of targets)expectedFiles["sources/"+t.module.replaceAll(".","/")+".lean"]={sha256:t.source.sha256,bytes:t.source.bytes};
 ck("exact1058 accepted plus10 sources",same(staged.files,expectedFiles)&&Object.keys(staged.files).length===1068&&staged.accepted_files===1058&&staged.new_source_files===10&&staged.total_files===1068);
 ck("exact bounded import graph",graph.accepted_project_dependency_count===244&&graph.edges.length===428&&graph.toolchain_roots.length===13&&graph.missing_imports.length===0&&graph.forward_dependencies.length===0);
 ck("graph traversal correction disclosed",graph.new_scope_import_traversals===2&&graph.original_scope_validator_replays===0&&graph.graph_pre_freeze_history.initial.accepted===242&&graph.graph_pre_freeze_history.corrected.accepted===244);
 ck("recipe count bindings",recipe.counts.accepted_modules===439&&recipe.counts.accepted_files===1058&&recipe.counts.staged_files===1068&&recipe.counts.reachable_accepted===244&&recipe.counts.total_edges===428);
 function globalFromRegion(label){const r=g.delta.regions.find(r=>r.label===label);return JSON.parse(r.new.slice(r.new.indexOf("=")+1));}
 ck("gate exact source hashes",same(globalFromRegion("exact required TARGET_SOURCE_PINS"),Object.fromEntries(targets.map(t=>[t.module,t.source.sha256]))));
 ck("gate exact endpoint dictionary",same(globalFromRegion("exact required TARGET_ENDPOINTS"),Object.fromEntries(targets.map(t=>[t.module,t.endpoints]))));
 ck("gate exact namespace dictionary",same(globalFromRegion("exact required TARGET_AUDIT_NAMESPACES"),Object.fromEntries(targets.map(t=>[t.module,t.module.replace(/^P196\./,"")]))));
 ck("gate exact one-lane order",same(globalFromRegion("only10 lane targets"),{chain:order}));
 ck("current helper bindings",w.current.text.includes("DUAL_HELPER_SHA = '"+x.programs.selected_hosted_helper.current.pin.sha256+"'")&&w.current.text.includes("ADJACENT_HELPER_SHA = '"+x.programs.selected_adjacent_helper.current.pin.sha256+"'")&&w.current.text.includes('PUBLISHER_SHA = "'+p.current.pin.sha256+'"')&&g.current.text.includes("PUBLICATION_HELPER_SHA = '"+p.current.pin.sha256+"'"));
 ck("exact historical16 constants",w.current.text.includes('FRESH16_INPUTS_SHA = "b81436bcdb220e24957598afec0639cae60485e1ae25a9c4aff3ba5b7ab3c951"')&&w.current.text.includes('FRESH16_CALLER_SHA = "90c747cdde528e59ef7167f335990c5b0dd06b40504c2f83568eaa4ca13f7dba"')&&w.current.text.includes('FRESH16_ENVELOPE_SHA = "e10df2fdf112d6a699406f46c4bb103a3c216ae79de7a59925f1d81d1d8d2a71"'));
 ck("exact historical16 failed group",w.current.text.includes("fresh16_group['original_target_order'] == "+JSON.stringify(x.original16.target_order))&&w.current.text.includes("fresh16_group['original_dependency_count'] == 438")&&w.current.text.includes("fresh16_group['original_master_status'] == 'failed'")&&w.current.text.includes("fresh16_group['original_object_acquisitions_closed'] is True"));
 ck("ordinary fallback retained",w.current.text.includes("if root == Path(FRESH16_OUTPUT):")&&w.current.text.includes("        return ordinary_inputs(root)"));
 ck("current10/12 producer bindings",p.current.text.includes("len(order) == 10 and len(set(order)) == 10")&&p.current.text.includes('"selected_count": 10')&&p.current.text.includes(config.envelope_status)&&p.current.text.includes(config.target_order_sha256)&&p.current.text.includes(x.metadata.SOURCE_INVENTORY.current.pin.blob));
 ck("42 groups and base438 preserved",w.current.text.includes("len(c['accepted_after322_groups']) == 42")&&w.current.text.includes("set(ctx['modules']) == set(base438['modules']) | FRESH16_PREFIX1_MODULES")&&w.current.text.includes("len(base438['modules']) == 438 and len(base438['files']) == 1056"));
 return {schema:"p196.required10-author-structural-checks.v1",status:checks.every(r=>r.status==="PASS")?"PASS":"FAIL",checks,check_count:checks.length,old_proof_replays:0,native_calls:0,original_requests:0,program_body_invocations:0,roundtrip_reexecution:false};
}
