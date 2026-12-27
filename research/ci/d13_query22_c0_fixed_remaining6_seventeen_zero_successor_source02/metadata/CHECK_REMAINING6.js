function checkRemaining6(L,H,U,D){
 const N=L("r6:stage1"),old=L("r11:caller"),c=N.caller,rt=L("r11:runtime"),rows=[],failures=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),id=p=>({blob:p.blob,sha256:p.sha256,bytes:p.bytes}),text=p=>N.files[p.path]?.text,parse=p=>JSON.parse(text(p));
 function ck(label,ok){const r={label,pass:!!ok};rows.push(r);if(!ok)failures.push(r);}
 ck("6 remaining exact order",eq(c.target_order,old.target_order.slice(5))&&c.target_order.length===6);
 ck("15 exact endpoint audits",c.target_order.reduce((n,m)=>n+c.targets[m].endpoints.length,0)===15);
 for(const m of c.target_order.slice(1))ck("5 complete target record exact "+m,eq(c.targets[m],old.targets[m]));
 ck("only first source binding changes",Object.entries(old.targets[c.target_order[0]]).every(([k,v])=>["source_blob","source_sha256","source_bytes","public_source_path"].includes(k)||eq(c.targets[c.target_order[0]][k],v)));
 for(const r of N.sourceRecordsData.targets.slice(1))ck("5 complete source inventory record exact "+r.module,eq(r,L("r11:source_records").targets.find(x=>x.module===r.module)));
 for(const[n,r]of Object.entries(old.modules))ck("prior393 complete module "+n,eq(c.modules[n],r));
 for(const[n,r]of Object.entries(L("r11:basis").files))ck("prior966 file "+n,eq(c.files[n],r));
 for(const[n,r]of Object.entries(L("r6:canonical_actual396").modules))ck("canonical396 module "+n,eq(c.modules[n],r));
 ck("current398 module count",Object.keys(c.modules).length===398&&c.verified_dependency_count===398);
 ck("current982 staged count",Object.keys(c.files).length===982);
 ck("full accepted context equality",eq(c.modules,N.contextData.modules));
 ck("five admitted original outputs",old.target_order.slice(0,5).every(m=>!!c.modules[m]&&!c.targets[m]));
 ck("28 nonempty original hosted groups",c.accepted_after322_groups.length===28&&c.accepted_after322_groups.every(x=>x.modules.length>0));
 ck("27 historical hosted groups exact",eq(c.accepted_after322_groups.slice(0,27),old.accepted_after322_groups));
 ck("new group exact closed group",eq(c.accepted_after322_groups[27],L("r11:closure").files["COPY_GROUP.json"].value));
 ck("local original helper and descriptor exact",eq(c.local_original_scalar_copy,old.local_original_scalar_copy)&&eq(c.local_original_entries,old.local_original_entries));
 for(const[p,v]of Object.entries(old.public_files))ck("old public pin "+p,eq(c.public_files[p],v));
 for(const[p,v]of Object.entries(c.public_files))ck("strict public pin "+p,Object.keys(v).sort().join(",")==="bytes,sha256"&&Number.isInteger(v.bytes)&&v.bytes>=0&&/^[a-f0-9]{64}$/.test(v.sha256));
 const allowed=["branch","parent_commit","original_source_commit","verified_dependency_count","public_files","restoration_helper","scope","controller_sha256","selected_hosted_dual_copy","accepted_context","base393_context","modules","files","accepted_after322_groups","target_order","targets","target_reachable_project_dependencies","target_reachable_project_dependency_count","query22_c0_fixed_remaining6_seventeen_zero_successor_source02_preparation"];
 for(const[k,v]of Object.entries(old))if(!allowed.includes(k))ck("unchanged caller field "+k,eq(c[k],v));
 ck("caller delta allowed fields",N.callerDelta.operations.every(x=>allowed.includes(x.path[0])));
 let dictionaries=0;function pub(label,p){dictionaries++;ck("executable public "+label,p&&typeof p.path==="string"&&eq(c.public_files[p.path],{sha256:p.sha256,bytes:p.bytes}));}
 for(const[k,p]of Object.entries(c))if(p&&typeof p==="object"&&p.path&&p.sha256&&p.bytes!==undefined&&(/context$/.test(k)||["restoration_helper","publication_helper","base322_plan","base322_restoration_helper","local_original_entries"].includes(k)))pub(k,p);
 for(const[i,g]of c.accepted_after322_groups.entries()){
  for(const[n,p]of Object.entries(g.records))pub("hosted"+i+" record "+n,p);
  for(const[j,p]of g.evidence.entries())pub("hosted"+i+" evidence "+j,p);
  for(const m of g.modules)for(const k of["source","encoded_object"])pub("hosted"+i+" pair "+m+k,g.pairs[m][k]);
 }
 pub("local helper",c.local_original_scalar_copy.helper);pub("local plan",c.local_original_scalar_copy.plan);pub("selected helper",c.selected_hosted_dual_copy.helper);pub("selected plan",c.selected_hosted_dual_copy.plan);
 const sp=N.selectedPlanData,sg=L("r6:selected_group"),beforeSp=L("r6:old_selected_plan");
 for(const[k,p]of Object.entries(sp))if(p?.path&&p.sha256&&p.bytes!==undefined)pub("selected plan "+k,p);
 for(const[n,p]of Object.entries(sg.records))pub("selected group record "+n,p);
 for(const[i,p]of sg.evidence.entries())pub("selected evidence "+i,p);
 for(const m of sp.module_order)for(const k of["source","encoded_object"])pub("selected pair "+m+k,sg.pairs[m][k]);
 for(const m of c.target_order){const t=c.targets[m];pub("source "+m,{path:t.public_source_path,sha256:t.source_sha256,bytes:t.source_bytes});pub("audit "+m,t.audit);}
 const helper=text(N.controls.selected_hosted_helper),wrapper=text(N.controls.wrapper),gate=text(N.controls.gate),wf=text(N.controls.workflow),fixed=JSON.parse(helper.match(/FIXED = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
 ck("one exact helper operation literal",helper.includes("assert plan['copy_operation_id'] == '"+N.config.copy_operation_id+"'")&&(helper.match(/assert plan\['copy_operation_id'\]/g)||[]).length===1);
 ck("exact concrete fresh operation",sp.copy_operation_id===N.config.copy_operation_id);
 ck("exact concrete fresh guard",sp.native_guard===N.config.guard_label_only);
 ck("helper SHA wrapper literal",wrapper.match(/^DUAL_HELPER_SHA = '([a-f0-9]{64})'/m)[1]===N.controls.selected_hosted_helper.sha256);
 ck("helper descriptor joins",eq(sp.helper,N.controls.selected_hosted_helper)&&eq(c.selected_hosted_dual_copy.helper,sp.helper)&&eq(N.selected.helper,sp.helper));
 ck("plan descriptor joins",eq(c.selected_hosted_dual_copy.plan,N.selected.plan)&&eq(N.plan.selected_hosted_dual_copy,N.selected)&&eq(N.copyPlanData.selected_hosted_dual_copy,N.selected));
 ck("original selected helper context contract",eq(sp.current_basis_context,beforeSp.current_basis_context)&&eq(sp.final_selected_context,rt.selected_hosted_dual_copy.projection.accepted_context)&&eq(sp.final_selected_context,c.base386_context));
 ck("old384 plus exact Dual equals prior386",Object.keys(L("r6:immutable_prior386").modules).length===386&&Object.keys(L("r6:immutable_prior386").files).length===952&&sp.current_basis_context.sha256===rt.prior_actual384_context.sha256);
 ck("projection exact two assignments",wrapper.includes("    dual_c = dict(c)\n    dual_c['accepted_context'] = c['base386_context']\n    dual_c['modules'] = base386['modules']\n    assert {k for k in c if dual_c[k] != c[k]} == {'accepted_context', 'modules'}\n"));
 ck("projected call exact",wrapper.includes("        dual_c, repo, payload, out, base_recovery)"));
 ck("prior386 independently authenticated",wrapper.includes("assert digest(base386_raw) == BASE386_SHA")&&wrapper.includes("base377, base382, base384, base386, base388, base390, base393):"));
 ck("all four exact prefix partitions",wrapper.includes("assert set(base388['modules']) == set(base386['modules']) | FIXED_PREFIX2")&&wrapper.includes("assert not REMAINING16_PREFIX2 & set(base388['modules'])")&&wrapper.includes("assert set(base390['modules']) == set(base388['modules']) | REMAINING16_PREFIX2")&&wrapper.includes("assert not REMAINING14_PREFIX3 & set(base390['modules'])")&&wrapper.includes("assert set(base393['modules']) == set(base390['modules']) | REMAINING14_PREFIX3")&&wrapper.includes("assert not REMAINING11_PREFIX5 & set(base393['modules'])")&&wrapper.includes("assert set(ctx['modules']) == set(base393['modules']) | REMAINING11_PREFIX5"));
 for(const[k,v]of Object.entries(fixed.pins))ck("all fixed original pins "+k,eq(id(sp[k]),v));
 for(const k of["module_order","original_run","original_receipt","original_basis","reference_context","group","full","byte","handoff","dependency_compatibility","publication_helper","current_basis_context","final_selected_context","independent_controls_peer","new_original_requests","proof_calls","whole_reference_context_union"])ck("selected retained selector "+k,eq(sp[k],beforeSp[k]));
 const compatibility=L("r6:selected_compatibility");ck("120 selected original dependency records",Object.keys(compatibility.modules).length===120);ck("240 selected original dependency files",Object.keys(compatibility.files).length===240);
 for(const[m,r]of Object.entries(compatibility.modules))ck("selected compatibility current row "+m,eq(c.modules[m],r));
 for(const[p,r]of Object.entries(compatibility.files))ck("selected compatibility current file "+p,eq(c.files[p],r));
 const local=new Set(["Query22C0HighPairScalar","Query22C0HighPairEleventhScalar"]),project=m=>m.startsWith("P196.")||local.has(m),ready=new Set(Object.keys(c.modules)),reached=new Set(),seen=new Set();
 for(const m of c.target_order){ck("new topological "+m,c.targets[m].imports.filter(project).every(d=>ready.has(d)));ready.add(m);}
 function visit(n){if(seen.has(n))return;seen.add(n);const r=c.targets[n]||c.modules[n];ck("known graph node "+n,!!r);for(const d of r.imports.filter(project))visit(d);if(!c.targets[n])reached.add(n);}
 c.target_order.forEach(visit);ck("214 exact reachable imports",reached.size===214&&eq([...reached].sort(),c.target_reachable_project_dependencies)&&c.target_reachable_project_dependency_count===214);
 for(const[m,r]of Object.entries(c.modules)){ck("accepted dependencies known "+m,r.imports.filter(project).every(d=>!!c.modules[d]));for(const k of["source","object"])ck("accepted file "+m+k,c.files[r[k]].sha256===r[k+"_sha256"]);}
 function block(s,n){const p=s.indexOf("def "+n+"("),q=s.indexOf("\ndef ",p+1);if(p<0)throw Error(n);return s.slice(p,q<0?s.length:q);}
 for(const n of rt.unchanged.proof_routines)ck("ten exact routines "+n,block(gate,n)===block(L("r6:baseline_gate_text"),n));
 ck("validate_plan only count changes",block(gate,"validate_plan").replace("c['verified_dependency_count'] == 398","c['verified_dependency_count'] == 393")===block(L("r6:baseline_gate_text"),"validate_plan"));
 const validator=U.pyBlock(wrapper,"    for group in c['accepted_after322_groups']:\n","    assert set(recovered) == ADDED"),hv=U.pyBlock(helper,"    for group in c['accepted_after322_groups']:\n","    assert set(recovered) == ADDED");
 ck("complete8534 wrapper validator",validator===L("r6:full_original_validator_text"));ck("complete8534 helper validator",hv===L("r6:full_original_validator_text"));
 const specs=[["helper",N.controls.selected_hosted_helper,"r6:baseline_selected_hosted_helper_text"],["wrapper",N.controls.wrapper,"r6:baseline_wrapper_text"],["gate",N.controls.gate,"r6:baseline_gate_text"],["report",N.controls.report,"r6:baseline_report_text"],["publisher",N.controls.publisher,"r6:baseline_publisher_text"],["workflow",N.controls.workflow,"r6:baseline_workflow_text"]];
 for(const[n,p,key]of specs){const d=N.edits[n],r=U.editText(L(key),d.edits.map(e=>[e.label,e.before,e.after,e.occurrences]),n);ck("complete text inverse "+n,r.text===text(p)&&r.delta.whole_forward_inverse_exact);}
 const jsons=[["caller","r11:caller_text",N.controls.caller],["selected_plan","r6:old_selected_plan_text",N.selected.plan],["copy_plan","r6:old_copy_plan_text",N.copyPlan],["plan","r6:old_plan_text",N.planPin]];
 for(const[n,key,p]of jsons){const d=parse(N.deltas[n]);ck("json forward "+n,U.json(D.reorder(D.apply(JSON.parse(L(key)),d.operations,false),d.serialization.forward_key_orders))===text(p));ck("json inverse "+n,U.json(D.reorder(D.apply(JSON.parse(text(p)),d.operations,true),d.serialization.inverse_key_orders))===L(key));}
 ck("helper only operation changed",helper.replace(N.config.copy_operation_id,beforeSp.copy_operation_id)===L("r6:baseline_selected_hosted_helper_text"));
 ck("limits exact",eq(N.plan.limits,rt.limits));
 ck("one exact branch workflow",wf.includes("branches: ["+N.config.branch+"]")&&wf.includes("EXPECTED_BRANCH: "+N.config.branch)&&!wf.includes("workflow_dispatch")&&!wf.includes("pull_request")&&!wf.includes("\n  schedule:"));
 for(const k of["gate","report","publisher"])ck("output roots "+k,text(N.controls[k]).includes("('"+N.config.output_prefix+"-' + lane)"));
 for(const k of["report","publisher"])ck("canonical publication root "+k,text(N.controls[k]).includes(N.config.report_prefix));
 for(const k of["caller","report","publisher"])ck("workflow hashes "+k,wf.includes(N.controls[k].sha256));
 ck("workflow controller delta",wf.includes(N.deltas.controllers.sha256));
 ck("old cohort prefix absent in current workflow",!wf.includes(rt.output_prefix));
 ck("correct new native parent",N.config.parent===L("r11:intake_current").state.receipt_commit);
 const canonical=L("r6:canonical_actual396"),admission=L("r6:root_prefix_admission"),dualNames=N.selectedPlanData.module_order;
 ck("canonical actual registry396/972",Object.keys(canonical.modules).length===396&&Object.keys(canonical.files).length===972);
 ck("selected398 differs only by two exact Dual modules",eq(Object.keys(c.modules).filter(m=>!canonical.modules[m]).sort(),[...dualNames].sort()));
 ck("canonical registry qualification retained",N.scope.includes("actual-results registry")&&N.scope.includes("external NinePairDualBoundary dependency")&&N.copyPlanData.qualification.includes("selected398 is the complete dependency and restoration context"));
 ck("Root exact selected external dependency",eq(admission.external_selected_dependencies,[{module:"P196.UniformSixRelaxationProbe.Query22C0TwelvePhysicalExcluded",imports:["P196.UniformSixRelaxationProbe.NinePairDualBoundary"]}]));
 ck("actual Dual dependent source is restored with dependency",c.modules["P196.UniformSixRelaxationProbe.Query22C0TwelvePhysicalExcluded"].imports.includes("P196.UniformSixRelaxationProbe.NinePairDualBoundary")&&!!c.modules["P196.UniformSixRelaxationProbe.NinePairDualBoundary"]&&!canonical.modules["P196.UniformSixRelaxationProbe.NinePairDualBoundary"]);
 ck("prior393 SHA binding literal",wrapper.includes("BASE393_SHA = '"+rt.context.sha256+"'")&&wrapper.includes("assert digest(base393_raw) == BASE393_SHA")&&wrapper.includes("len(base393['modules']) == 393 and len(base393['files']) == 966"));
 ck("all prefix custody slots remain closed",L("r11:intake_current").actualcounts.log===1&&L("r11:intake_current").actualcounts.carrier===5&&L("r11:intake_current").actualcounts.decode===5&&L("r11:intake_current").closed===true);
 ck("no accepted compilation",c.target_order.every(n=>!c.modules[n]));
 ck("all new actions unentered",!N.plan.guard_created&&!N.plan.ref_created&&Object.values(N.plan.operations).every(x=>x===0));
 for(const[p,v]of Object.entries(N.files))if(typeof v.text==="string")ck("new full text pin "+p,eq(H.pinText(v.text),id(v)));
 return {schema:"p196.remaining6-static-control-checks.v1",status:failures.length?"FAIL":"PASS_STATIC_NATIVE_PENDING",checks:rows.length,executable_public_dictionaries:dictionaries,counts:N.counts,text_edit_groups:Object.fromEntries(Object.entries(N.edits).map(([k,d])=>[k,d.edits.length])),json_operations:Object.fromEntries(Object.entries(N.deltas).filter(([k])=>["caller","selected_plan","copy_plan","plan"].includes(k)).map(([k,p])=>[k,parse(p).operations.length])),rows,failures,full_validator:rt.unchanged.full_cloud_validator,projection:"Only accepted_context and modules are projected to the exact immutable prior386 for the original selected Dual helper; full398 and all four successive native prefixes are independently verified by the outer wrapper.",syntax_qualification:N.plan.syntax_qualification,operations:N.plan.operations};
}
