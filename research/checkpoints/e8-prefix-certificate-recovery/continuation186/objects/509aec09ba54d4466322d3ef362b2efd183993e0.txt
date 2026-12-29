function verifyQ13Native02(input,G){
 const checks=[],canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const check=(id,ok,detail={})=>checks.push({id,pass:!!ok,...detail}),r=input.bodies,body=k=>r[k].text,json=k=>JSON.parse(body(k)),pin=k=>r[k].pin;
 const byGit=new Map(Object.values(r).map(x=>[x.pin.git_blob,x]));
 for(const [role,x]of Object.entries(r)){const p=G.textPin(x.text);check("ordinary."+role+".git",p.git_blob===x.pin.git_blob);check("ordinary."+role+".sha256",p.sha256===x.pin.sha256);check("ordinary."+role+".bytes",p.bytes===x.pin.bytes);}
 const a=json("actual_source_admission"),s=json("source_root_adoption"),old=json("baseline_outer"),cur=json("current_outer"),plan=json("actual_source_plan"),inv=json("control_inverse"),api=json("complete_api"),rt=json("runtime_inventory"),req=json("required105"),module=plan.target_order[0];
 const reproduced=eval("("+body("deriver")+")")(json("derivation_inputs"),G);
 check("deriver.complete.outer",reproduced.outer===body("current_outer"));
 check("deriver.complete.workflow",reproduced.workflow===body("current_workflow"));
 check("deriver.complete.wrapper",reproduced.wrapper===body("baseline_wrapper")&&reproduced.wrapper===body("current_wrapper"));
 check("deriver.complete.inverse",same(reproduced.inverse,inv));
 for(const g of inv.outer.groups){const at=(obj,path)=>path.reduce((o,k)=>o?.[k],obj);check("outer.inverse."+g.path.join("."),same(at(old,g.path)??null,g.before)&&same(at(cur,g.path)??null,g.after));}
 let stage=body("baseline_workflow");
 for(const [j,g] of inv.workflow.groups.entries()){check("workflow.stage."+j+".before",same(G.textPin(stage),g.before));for(const [i,x]of g.regions.entries())check("workflow.stage."+j+".region."+i,stage.slice(x.baseline_start_utf16,x.baseline_start_utf16+x.before.length)===x.before);for(const x of [...g.regions].reverse())stage=stage.slice(0,x.baseline_start_utf16)+x.after+stage.slice(x.baseline_start_utf16+x.before.length);check("workflow.stage."+j+".after",same(G.textPin(stage),g.after));}
 check("workflow.whole",stage===body("current_workflow"));
 check("workflow.exact.3groups",inv.workflow.groups.length===3);
 check("wrapper.byte.exact",pin("current_wrapper").bytes===21551&&same(pin("current_wrapper"),pin("baseline_wrapper")));
 check("packer.byte.exact",cur.helpers.packer.bytes===35836&&cur.helpers.packer.sha256===pin("packer").sha256);
 let defCount=0;
 for(const file of api.files){const oldBody=byGit.get(file.baseline.git_blob)?.text,currentBody=byGit.get(file.current.git_blob)?.text;check("api."+file.role+".whole",oldBody===currentBody&&same(file.baseline,file.current));for(const d of file.definitions){defCount++;const k="api."+file.role+"."+d.name;check(k+".body.span",currentBody?.slice(d.start_utf16,d.end_utf16)===d.complete_definition);check(k+".header.span",currentBody?.slice(d.start_utf16,d.header_end_utf16)===d.header);check(k+".body.pin",same(G.textPin(d.complete_definition),d.complete_definition_pin));check(k+".header.pin",same(G.textPin(d.header),d.header_pin));check(k+".unchanged",oldBody?.slice(d.start_utf16,d.end_utf16)===d.complete_definition&&d.complete_body_byte_identical===true);}}
 check("api.complete.count",defCount===api.definition_count&&api.files.length===12&&defCount===231);
 check("actual.source.admission.scope",a.status==="ACTUAL_REPAIRED_SOURCE_FROZEN_NATIVE_COMPILATION_PENDING"&&a.source_number===2&&a.preparation_number===3&&a.actual_native===null&&a.new_kernel_credit===0);
 check("actual.source.selected",same(a.source,pin("current_source"))&&same(s.source,pin("current_source")));
 check("actual.source.plan",a.source_plan.git_blob_sha===pin("actual_source_plan").git_blob&&a.source_plan.sha256===cur.proof.plan_sha256&&a.source_plan.bytes===cur.proof.plan_bytes&&a.source_plan.path===cur.proof.plan_path);
 check("actual.source.commit",a.actual_LOCAL_commit===cur.proof.source_commit&&a.actual_LOCAL_tree===cur.proof.source_tree);
 check("actual.source.bundle",a.source_bundle.sha256===cur.proof.source_bundle.sha256&&a.source_bundle.bytes===cur.proof.source_bundle.bytes);
 check("actual.source.compiler.zero",a.compiler_calls_by_root===0&&a.source_helpers_by_root===0);
 check("actual.source.root.bindings",same(cur.scope.actual_source_semantic_review,pin("actual_source_admission"))&&same(cur.scope.source_actual_review,pin("actual_source_admission")));
 check("actual.source.genuine",same(cur.scope.source_review_roles[0].review,pin("source_root_adoption"))&&same(cur.scope.source_review_roles[0].source_API,pin("current_source_api"))&&same(cur.scope.source_review_roles[0].dependencies,pin("current_source_dependencies")));
 check("target.same.module",cur.proof.target_count===1&&cur.proof.endpoint_count===2&&same(cur.proof.target_order,old.proof.target_order)&&same(plan.target_order,cur.proof.target_order));
 check("target.exact.source.record",same(cur.scope.mathematical_sources[0],{...plan.modules[module],git_blob:a.source.git_blob,source_status:"SOURCE02_REVIEWED_ACTUALLY_FROZEN_PREPARATION03_UNCOMPILED"}));
 for(const [i,t]of a.exact_public_types.entries()){check("target.public."+i+".header",body("current_source").includes(t.header));check("target.public."+i+".pin",same(G.textPin(t.header),t.pin));check("target.public."+i+".metadata",same(cur.scope.q13_public_scope.exact_public_types[i],t));check("target.public."+i+".print",body("current_source").includes("#print axioms NeutralNineCap.EightBulkThirteenLateCarry."+t.name));}
 check("accepted.input.exact",same(cur.accepted_input,old.accepted_input)&&same(cur.accepted_input,a.accepted_input)&&same(cur.accepted_input,plan.native_input));
 check("accepted.input625",cur.accepted_input.pairs===625);
 check("accepted.required.file",same(a.required105,pin("required105"))&&cur.scope.current_required_accepted_records.git_blob===pin("required105").git_blob&&cur.scope.current_required_accepted_records.bytes===pin("required105").bytes);
 const names=Object.keys(req.records),seen=new Set(),active=new Set(),order=[];let edgeCount=0;
 function visit(name){if(!name.startsWith("P196."))return;if(seen.has(name))return;if(active.has(name)||!req.records[name])throw Error("Invalid accepted dependency graph: "+name);active.add(name);for(const dep of req.records[name].imports){if(dep.startsWith("P196."))edgeCount++;visit(dep);}active.delete(name);seen.add(name);order.push(name);}
 for(const dep of plan.modules[module].imports)visit(dep);
 check("accepted.required105.count",names.length===105&&order.length===105&&req.accepted_record_count===105&&req.pending_provider_count===0);
 check("accepted.required105.order",same(order,req.order)&&same(order,cur.scope.required_project_dependency_names));
 check("accepted.required105.edges",edgeCount===159);
 const depmeta=json("current_source_dependencies");
 for(const [i,name]of req.order.entries()){const record=req.records[name];check("accepted.record."+i+".paths",typeof record.source==="string"&&typeof record.object==="string"&&record.source.endsWith(".lean")&&record.object.endsWith(".olean"));check("accepted.record."+i+".hashes",/^[a-f0-9]{64}$/.test(record.source_sha256)&&/^[a-f0-9]{64}$/.test(record.object_sha256));check("accepted.record."+i+".graph",record.imports.every(dep=>!dep.startsWith("P196.")||order.indexOf(dep)<i));}
 check("accepted.no.pending",plan.scope.pending_external_source_dependencies.length===0&&cur.scope.required_pending_predecessors[module].length===0&&depmeta.pending_imports.length===0);
 check("historical.input.family",cur.scope.current_input_validator.git_blob===pin("validator").git_blob&&cur.scope.matching_transport.git_blob===pin("transport").git_blob);
 check("historical.input.digest",plan.intake_sha256===pin("validator").sha256&&plan.required_result_intake.sha256===pin("validator").sha256&&plan.required_result_intake.bytes===pin("validator").bytes);
 check("historical.input.histories",same(cur.scope.mandatory_adjacent_historical_validators,old.scope.mandatory_adjacent_historical_validators)&&same(cur.scope.mandatory_adjacent_historical_validators.map(x=>x.pin),[pin("history_c6b"),pin("history_c458")]));
 check("limits.complete.unchanged",same(cur.limits,old.limits));
 check("limits.proof.source",same(cur.limits.original_proof_stage_limits,plan.limits)&&same(cur.scope.resource_limits_unchanged,true));
 check("runtime.complete.unchanged",same(cur.runtime_artifact,old.runtime_artifact)&&cur.proof.compiler_sha256===old.proof.compiler_sha256&&cur.proof.checker_sha256===old.proof.checker_sha256&&cur.proof.controller_sha256===old.proof.controller_sha256);
 check("scope.pending.native",cur.scope.actual_native_result===null&&cur.scope.current_native_run===null&&cur.scope.new_targets_verified===0&&!cur.scope.new_gate_invoked&&!cur.scope.new_mathematical_acceptance);
 check("scope.version.tuple",cur.scope.current_source_number===2&&cur.scope.current_preparation_number===3&&cur.scope.current_native_number===2);
 check("scope.prior.executed.failure",cur.scope.inherited_executed_baseline.candidate==="e5151a17f421238aab93e39c2b565b3806787cd2"&&cur.scope.inherited_executed_baseline.conclusion==="failure");
 check("scope.parent",same(cur.scope.fixed_author_parent,input.parent));
 check("scope.fresh.branch",cur.branch==="research/e8-hosted-thirteen-late-carry-sixth625-02"&&cur.workflow_path===".github/workflows/research-e8-hosted-thirteen-late-carry-sixth625-02.yml");
 const wf=body("current_workflow"),sparse=/sparse-checkout: \|\n([\s\S]*?)(?=\n      - |\n$)/.exec(wf),paths=sparse[1].split("\n").map(x=>x.trim()).filter(Boolean).map(x=>x.slice(1));
 check("runtime.exact107",paths.length===107&&new Set(paths).size===107&&same(paths,rt.rows.map(x=>x.path)));
 check("runtime.kinds",rt.rows.filter(x=>x.opaque).length===91&&rt.rows.filter(x=>!x.opaque).length===16);
 const baseline=new Map(input.baseline_runtime.rows.map(x=>[x.path,x])),inherited=new Map(input.inherited_runtime.rows.map(x=>[x.path,x]));
 for(const [i,row]of rt.rows.entries()){const b=baseline.get(row.baseline_path);check("runtime."+i+".baseline",!!b&&b.git_blob===row.baseline_pin.git_blob&&b.bytes===row.baseline_pin.bytes);check("runtime."+i+".pin",/^[a-f0-9]{40}$/.test(row.pin.git_blob)&&/^[a-f0-9]{64}$/.test(row.pin.sha256)&&row.pin.bytes>0&&row.mode==="100644"&&row.type==="blob");if(row.installation==="INHERITED_VERIFIED_ROOT185"){const v=inherited.get(row.path);check("runtime."+i+".inherited",v?.git_blob===row.pin.git_blob&&v.bytes===row.pin.bytes);}else check("runtime."+i+".additive",row.path===cur.workflow_path||row.path.startsWith("research/ci/e8_thirteen_late_carry_sixth625_native02_v1/"));if(!row.opaque)check("runtime."+i+".fullbody",byGit.get(row.pin.git_blob)?.text!==undefined&&same(byGit.get(row.pin.git_blob).pin,row.pin));}
 for(const [i,b]of [cur.wrapper,...Object.values(cur.helpers)].entries()){const row=rt.rows.find(x=>x.path===b.path);check("runtime.helper."+i,!!row&&!row.opaque&&row.pin.sha256===b.sha256&&row.pin.bytes===b.bytes);}
 const byteGuard=/assert plan\['wrapper'\]\['bytes'\]==([0-9]+)/.exec(wf),shaGuard=/assert plan\['wrapper'\]\['sha256'\]=='([a-f0-9]{64})'/.exec(wf);
 check("runtime.literal.wrapper.guards",Number(byteGuard[1])===pin("current_wrapper").bytes&&shaGuard[1]===pin("current_wrapper").sha256);
 check("runtime.literal.packer.guards",wf.includes("assert plan['helpers']['packer']['bytes']==35836")&&wf.includes("assert plan['helpers']['packer']['sha256']=='"+pin("packer").sha256+"'"));
 check("runtime.literal.plan.guard",wf.includes("WRAPPER_PLAN_SHA256: '"+pin("current_outer").sha256+"'"));
 check("runtime.workflow.gate.unchanged",wf.includes("timeout-minutes: 301")&&wf.includes("timeout-minutes: 360")&&wf.includes("==359")&&wf.includes("cancel-in-progress: false"));
 const aud=json("original_graft_audit_reconstructed"),rec=aud.recursive;
 check("graft.complete.scope",rec.truncated===false&&rec.sha===a.original_subtree.tree&&aud.graft===rec.sha&&aud.file_count===375&&aud.canonical_nodes===35&&aud.check_count===420);
 const grouped={},treeIds={"":rec.sha};for(const e of rec.tree){const at=e.path.lastIndexOf("/"),parent=at<0?"":e.path.slice(0,at),name=at<0?e.path:e.path.slice(at+1);(grouped[parent]??=[]).push({...e,path:name});if(e.type==="tree")treeIds[e.path]=e.sha;}
 for(const [path,sha]of Object.entries(treeIds))check("graft.node."+path,G.treeHash(grouped[path]??[])===sha);
 const pub=json("original_publication"),fileMap=new Map(pub.files.map(x=>[x.path,x]));
 for(const [i,e]of rec.tree.filter(x=>x.type==="blob").entries()){const f=fileMap.get(a.original_subtree.path+"/"+e.path);check("graft.leaf."+i,!!f&&f.git_blob_sha===e.sha&&f.bytes===e.size&&e.mode==="100644");}
 const bundle=rec.tree.find(x=>x.path==="original_output/freeze/thirteen_late_carry_sixth625_source.bundle"),freeze=rec.tree.find(x=>x.path==="original_output/freeze/FREEZE_RECEIPT.json");
 check("graft.bundle.alias",bundle?.sha===a.source_bundle.git_blob&&bundle.size===a.source_bundle.bytes);
 check("graft.freeze.alias",freeze?.sha===pin("freeze_receipt").git_blob&&freeze.size===pin("freeze_receipt").bytes);
 check("graft.source.pin.present",pub.files.some(x=>x.git_blob_sha===pin("current_source").git_blob&&x.bytes===pin("current_source").bytes));
 check("graft.plan.pin.present",pub.files.some(x=>x.git_blob_sha===pin("actual_source_plan").git_blob&&x.bytes===pin("actual_source_plan").bytes));
 check("original.scope.no.proofs",pub.proof_calls===0&&pub.intake_calls===0&&pub.ref_writes===0);
 check("original.exact.producer",pub.original_head===a.producer.head&&Number(pub.original_run)===a.producer.run&&Number(pub.original_job)===a.producer.job&&Number(pub.original_attempt)===1);
 check("namespace.absent",input.namespace_lease.paths.every(x=>x.absent)&&input.namespace_lease.ref_created===false&&input.namespace_lease.branch_response.structuredContent.branches.length===0);
 check("author.zero.execution",input.forbidden_actions.original_requests===0&&input.forbidden_actions.ownlog_requests===0&&input.forbidden_actions.ref_actions===0&&input.forbidden_actions.runtime_actions===0&&input.forbidden_actions.opaque_reads===0&&input.forbidden_actions.LOCAL_reads===0&&input.forbidden_actions.python_execution===0);
 return{schema:"p196.e8.q13-native02-full-author-static-checks.v1",status:checks.every(x=>x.pass)?"PASS_STATIC_CONTROL_SOURCE_BINDINGS_UNEXECUTED":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,execution_qualification:"Pure JavaScript metadata/source/inverse verification; no Python, Lean, compiler, checker, replay, original artifact/log or runtime action. Source mathematics authority is reused.",source_math_review_reused:{pin:pin("source_root_adoption"),checks:201},actual_source_admission_reused:pin("actual_source_admission"),original_graft_root_checks_reused:420,native_acceptance:null};
}
