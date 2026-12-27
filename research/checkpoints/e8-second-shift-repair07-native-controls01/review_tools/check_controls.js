(function(){
 const S="spatial_second07_native01_controls_",pin=eval(load("spatial_pin_source")),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),clone=x=>JSON.parse(JSON.stringify(x)),checks=[];
 const ok=(id,pass,detail)=>{checks.push({id,pass:!!pass,detail});if(!pass)throw Error("check failed "+id)};
 const bp=load(S+"baseline_packet"),b=load(S+"baseline_plan"),p=load(S+"plan"),wf=load(S+"workflow"),aw=load(S+"actual_plan"),f=load(S+"actual_freeze"),root=load(S+"root_source_approval"),api=load(S+"api"),con=load(S+"contract"),src=load(S+"source"),dep=load(S+"dependencies"),d=load(S+"current_source_descriptor"),peer=load(S+"current_source_peer"),a=load(S+"assignment"),payloads=load(S+"payloads");
 ok("baseline.commit",load(S+"baseline_commit").sha===load(S+"executed_baseline").head,load(S+"executed_baseline"));
 ok("baseline.tree",load(S+"baseline_commit").tree.sha===load(S+"executed_baseline").tree,"Exact executed baseline metadata");
 ok("parent.commit",load(S+"parent_commit").sha===a.parent.commit,a.parent);
 ok("parent.tree",load(S+"parent_commit").tree.sha===a.parent.tree,"Exact root source-only publication");
 ok("baseline.root.plan",eq(load(S+"baseline_root").json.controls.wrapper_plan,b.pin),b.pin);
 ok("baseline.root.workflow",eq(load(S+"baseline_root").json.controls.workflow,load(S+"baseline_workflow").pin),load(S+"baseline_workflow").pin);
 ok("baseline.failure.scope",load(S+"baseline_terminal").json.native_acceptance===false&&load(S+"baseline_terminal").json.head===load(S+"executed_baseline").head,"Native06 failed source; no accepted target replay");
 for(const [path,x] of Object.entries(payloads))ok("payload."+path,eq(pin(x.text),x.pin),x.pin);
 let back=clone(p.json),forward=clone(b.json); const get=(o,path)=>path.reduce((v,k)=>v[k],o),set=(o,path,v)=>{let r=o;for(const k of path.slice(0,-1))r=r[k];r[path.at(-1)]=clone(v);};
 for(const [i,g] of load(S+"plan_groups").entries()){ok("inverse.json.forward."+i,eq(get(forward,g.path),g.before),g.path);set(forward,g.path,g.after);}
 for(const [i,g] of [...load(S+"plan_groups")].reverse().entries()){ok("inverse.json.reverse."+i,eq(get(back,g.path),g.after),g.path);set(back,g.path,g.before);}
 ok("inverse.json.complete.forward",JSON.stringify(forward,null,2)+"\n"===p.text,p.pin);
 ok("inverse.json.complete.reverse",JSON.stringify(back,null,2)+"\n"===b.text,b.pin);
 let fw=load(S+"baseline_workflow").text,bw=wf.text;
 for(const [i,g] of load(S+"workflow_groups").entries()){ok("inverse.workflow.forward."+i,fw.split(g.before).length-1===g.occurrences,{before:g.before,count:g.occurrences});fw=fw.split(g.before).join(g.after);}
 for(const [i,g] of [...load(S+"workflow_groups")].reverse().entries()){ok("inverse.workflow.reverse."+i,bw.split(g.after).length-1===g.occurrences,{after:g.after,count:g.occurrences});bw=bw.split(g.after).join(g.before);}
 ok("inverse.workflow.complete.forward",fw===wf.text,wf.pin);ok("inverse.workflow.complete.reverse",bw===load(S+"baseline_workflow").text,load(S+"baseline_workflow").pin);
 ok("inverse.counts",load(S+"plan_groups").length===29&&load(S+"workflow_groups").length===6,"29 JSON / 6 literal groups");
 const helpers={wrapper:"source/hosted_scalar_moving622_wrapper.py",packer:"source/package_scalar_moving622_native_results.py",transport:"source/intake_scalar_moving622_delta_transport.py",reassembler:"source/reassemble_fixed622_original_member.py",diagnostic:"source/display_original_failed_target_logs.py"};
 let fn=0;
 for(const [role,path] of Object.entries(helpers)){const h=payloads[path];ok("helper.full."+role,eq(h.pin,bp.json.controls.unchanged_helpers[role]),h.pin);const matches=[...h.text.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)];fn+=matches.length;for(let i=0;i<matches.length;i++){const x=matches[i],next=matches[i+1]?.index??h.text.length,span=h.text.slice(x.index,next),old=api.json.unchanged_function_spans.find(t=>t.helper===role&&t.function===x[1]);ok("helper.function."+role+"."+x[1],!!old&&old.start_char===x.index&&old.end_char===next&&eq(pin(span),old.exact_span_pin),{start:x.index,end:next,pin:pin(span)});}}
 ok("helper.functions.total",fn===65&&api.json.unchanged_function_spans.length===65,65);
 for(const key of ["accepted_input","runtime_artifact","intake_transport","limits"])ok("unchanged.plan."+key,eq(p.json[key],b.json[key]),p.json[key]);
 ok("limits.actual.proof",eq(aw.json.limits,p.json.limits.original_proof_stage_limits),aw.json.limits);
 ok("limits.contract",eq(con.json.resources,p.json.limits),p.json.limits);
 const stepTimes=[...wf.text.matchAll(/^        timeout-minutes: (\d+)$/gm)].map(x=>Number(x[1]));
 ok("limits.workflow.job",wf.text.includes("    timeout-minutes: 360"),360);
 ok("limits.workflow.steps",stepTimes.reduce((n,x)=>n+x,0)===359,stepTimes);
 ok("fresh.identity",p.json.branch===a.branch&&p.json.workflow_path===con.json.workflow&&p.json.cohort_id==="secondshiftrepair07",p.json.cohort_id);
 ok("fresh.workflow.no06",!(/SecondShiftRepair06|second-shift-repair06|second_shift_repair06/.test(wf.text)),"All current workflow identities are source07");
 ok("fresh.native.prefix",api.json.native_prefix==="e8-native-scalar-moving622-"+p.json.cohort_id+"-",api.json.native_prefix);
 ok("scope.one.target",p.json.proof.target_count===1&&eq(p.json.proof.target_order,aw.json.target_order)&&eq(d.json.target_order,aw.json.target_order),aw.json.target_order);
 ok("scope.two.endpoints",p.json.proof.endpoint_count===2&&eq(p.json.proof.endpoint_counts,[2])&&aw.json.target_counts.printed_endpoints===2,[2]);
 ok("scope.no.pending",aw.json.second_shift_repair07_staging.pending_external_source_dependencies.length===0&&aw.json.second_shift_repair07_staging.same_cohort_imports.length===0,"One target, no pending dependency");
 ok("scope.source.staging",eq(p.json.scope.source_staging,aw.json.second_shift_repair07_staging),"Complete actual frozen staging unchanged");
 ok("scope.input.original622",eq(aw.json.native_input,p.json.accepted_input)&&eq(f.json.actual_input,p.json.accepted_input),"Exact original622 tuple");
 ok("scope.input.roles",p.json.proof.intake_sha256===api.json.input_role.sha256&&aw.json.required_result_intake.sha256===api.json.result_role.sha256&&api.json.input_role.sha256!==api.json.result_role.sha256,"Existing c01 input versus future ebb result intake");
 ok("scope.future.null",Object.values(p.json.scope.actual_native_result).every(x=>x===null)&&eq(api.json.future_native,p.json.scope.actual_native_result)&&eq(con.json.future_native,p.json.scope.actual_native_result),"No new run/object/result/acceptance identity");
 ok("source.root.exact",eq(p.json.scope.source_custody_publication.root,root.pin)&&p.json.scope.source_custody_publication.commit===a.parent.commit,"Source-only root acceptance");
 ok("source.commit",p.json.proof.source_commit===f.json.source_commit&&f.json.source_commit===root.json.actual_source.commit,p.json.proof.source_commit);
 ok("source.tree",p.json.proof.source_tree===f.json.source_tree&&f.json.source_tree===root.json.actual_source.tree,p.json.proof.source_tree);
 ok("source.plan",p.json.proof.plan_sha256===aw.pin.sha256&&p.json.proof.plan_bytes===aw.pin.bytes&&p.json.proof.plan_path===f.json.source_plan.path,aw.pin);
 ok("source.bundle",p.json.proof.source_bundle.sha256===f.json.bundle.sha256&&p.json.proof.source_bundle.bytes===f.json.bundle.bytes&&p.json.proof.source_bundle.path===root.json.actual_source.bundle.path,root.json.actual_source.bundle);
 ok("source.body",src.pin.git_blob===root.json.target.git_blob&&src.pin.sha256===aw.json.modules[aw.json.target_order[0]].sha256&&src.pin.bytes===aw.json.modules[aw.json.target_order[0]].bytes,src.pin);
 ok("source.peer.subject",eq(peer.json.source,src.pin)&&peer.json.compiled===false&&peer.json.blocking_findings.length===0,{pin:peer.pin,status:peer.json.status});
 ok("source.peer.current.role",p.json.scope.mathematical_source_reviews.second.git_blob===peer.pin.git_blob&&api.json.source_peers.second.git_blob===peer.pin.git_blob,"Only current source07 peer supplies the repaired source");
 const prints=src.text.split("\n").filter(x=>/^#print axioms /.test(x)).map(x=>x.slice(14));
 const endpoints=aw.json.modules[aw.json.target_order[0]].endpoints;
 ok("endpoints.order",eq(prints,endpoints.map(x=>x.split(".").at(-1)))&&eq(endpoints,d.json.targets[0].endpoints),endpoints);
 for(const x of api.json.public_types){const old=load(S+"baseline_api").json.public_types.find(y=>y.endpoint===x.endpoint);ok("endpoint.full.header."+x.endpoint,src.text.slice(x.start_utf16,x.end_utf16)===x.text&&eq(pin(x.text),x.pin)&&old.text+":="===x.text,x.pin);const ph=peer.json.public_types.find(y=>y.name===x.endpoint.split(".").at(-1));ok("endpoint.peer.header."+x.endpoint,ph?.source_header===x.text&&ph.full_body_unchanged===true,"Genuine source07 peer preserves complete public proof body");}
 const imports=src.text.split("\n").filter(x=>/^import /.test(x)).flatMap(x=>x.slice(7).trim().split(/\s+/));
 ok("source.imports",eq(imports,root.json.target.imports),imports);
 const names=Object.keys(dep.json.records).sort(),required=aw.json.second_shift_repair07_staging.accepted_dependency_names;
 ok("dependencies.count",names.length===102&&dep.json.count===102,102);
 ok("dependencies.names",eq(names,[...required].sort())&&eq(names,[...root.json.dependency_verification.computed_transitive_import_closure].sort()),"Exact original transitive closure102");
 const orig=load("spatial_phase11_prepare04_actual_source_custody_complete_original102").records;
 for(const name of names){ok("dependencies.full."+name,eq(dep.json.records[name],orig[name]),"Complete source/object/import/provenance record unchanged");}
 const reachable=new Set(),visit=n=>{if(reachable.has(n))return;const r=dep.json.records[n];if(!r)throw Error("missing dependency "+n);reachable.add(n);for(const m of r.imports||[])if(m.startsWith("P196."))visit(m)};
 for(const n of imports)visit(n);
 ok("dependencies.recursive.closure",eq([...reachable].sort(),names),{count:reachable.size});
 const v=load(S+"validation").json;ok("source.validation.zero.proof",v.status==="SOURCE_MAINTENANCE_PASS_ZERO_PROOF_SCOPE"&&v.builds===0&&v.replays===0&&v.axiom_audits===0&&v.selected_proof_modules===0&&v.printed_endpoints===0,v);
 const historical=load(S+"frozen_unselected_history");ok("source.history.two",historical.length===2&&historical.every(x=>!aw.json.target_order.some(n=>aw.json.modules[n].path===x.path)),historical);
 const originalAliases=bp.json.controls.original_materialization_aliases,bmap=new Map(load(S+"baseline_sparse_bindings").map(x=>[x.path,x])),pmap=new Map(load(S+"parent_sparse_bindings").map(x=>[x.path,x]));
 ok("sparse.count",load(S+"sparse_paths").length===78&&new Set(load(S+"sparse_paths")).size===78,78);
 for(const x of originalAliases){const y=bmap.get(x.path),z=pmap.get(x.path);ok("materialization.original."+x.path,!!y&&!y.absent&&y.git_blob===x.git_blob&&y.mode===x.mode&&y.bytes===x.bytes&&z?.absent,{source:executedHead(),pin:{git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes},body_read:false});}
 function executedHead(){return load(S+"executed_baseline").head;}
 ok("materialization.count",originalAliases.length===50,50);
 let inherited=0,freezeLeaves=0,fresh=0;
 for(const path of load(S+"sparse_paths")){const pp=pmap.get(path);if(pp&&!pp.absent){if(path.startsWith(root.json.preserved_output.path+"/")){freezeLeaves++;const expected=path.endsWith("FREEZE_RECEIPT.json")?f.pin:root.json.actual_source.bundle;ok("sparse.actual."+path,pp.git_blob===expected.git_blob&&pp.bytes===expected.bytes&&pp.mode==="100644",expected);}else{inherited++;const bb=bmap.get(path);ok("sparse.inherited."+path,!!bb&&pp.git_blob===bb.git_blob&&pp.mode===bb.mode&&pp.bytes===bb.bytes,{git_blob:pp.git_blob,mode:pp.mode,bytes:pp.bytes});}}else if(!originalAliases.some(x=>x.path===path)){fresh++;ok("sparse.fresh."+path,pp?.absent===true,path);}}
 ok("sparse.classification",inherited===19&&freezeLeaves===2&&fresh===7,{inherited,freezeLeaves,fresh,original50:50});
 const wrapper=payloads["source/hosted_scalar_moving622_wrapper.py"].text;
 for(const [label,needle] of Object.entries({schema:'p["schema"] == "e8-hosted-native-scalar-moving622-wrapper-plan-v1"',first_attempt:'os.environ["GITHUB_RUN_ATTEMPT"] == "1"',prior_branch_guard:'"Prior branch attempt exists"',bundle_tree:'["rev-parse","HEAD^{tree}"]',bundle_plan:'proof_plan.stat().st_size == plan["proof"]["plan_bytes"]',input_pairs:'p["proof"]["accepted_input_pairs"] == 622'}))ok("engine.guard."+label,wrapper.includes(needle),needle);
 ok("workflow.package.after.diagnostic",wf.text.includes("original_package_still_required")&&wf.text.includes(") || true")&&wf.text.includes('hosted_scalar_moving622_wrapper.py" package'),"Diagnostic failure cannot bypass original result packer");
 ok("workflow.final.four.actions",["GATE_OUTCOME","PACKAGE_OUTCOME","ARCHIVE_OUTCOME","RECEIPT_OUTCOME"].every(x=>wf.text.includes('test "$'+x+'" = success')),"Gate/package/both archive actions required");
 store(S+"check_rows",checks);
 return {schema:"e8-second-shift-repair07-native-static-checks-v1",status:"PASS_STATIC_SOURCE_CONTROL_BINDINGS_ONLY_UNACTIVATED",checks,check_count:checks.length,all_pass:true,baseline:load(S+"executed_baseline"),actual_source:load(S+"actual_frozen_source"),candidate:null,actions:{original_API_calls:0,opaque_reads:0,compiler_calls:0,checker_calls:0,intake_calls:0,workflow_invocations:0,ref_writes:0}};
})
