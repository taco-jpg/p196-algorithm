function checkFrozen49(L,H,U,D){
 const b=L("f49b:build"), c=b.caller, old=L("f49b:baseline_caller"), rt=L("r6:runtime"), rows=[], failures=[];
 const eq=(a,z)=>JSON.stringify(a)===JSON.stringify(z), tx=p=>b.files[p.path]?.text;
 const id=p=>({blob:p.blob,sha256:p.sha256,bytes:p.bytes});
 function ck(label,ok){const r={label,pass:!!ok};rows.push(r);if(!ok)failures.push(r);}
 const recipe=L("f49b:recipe"), ctx=b.contextData, c404=L("f49b:context404"), canonical=L("f49b:context402");
 ck("fixed49 complete source records",eq(b.sourceRecordsData.targets,recipe.targets));
 ck("fixed49 order",eq(c.target_order,recipe.targets.map(x=>x.module))&&c.target_order.length===49);
 ck("exact92 endpoint audits",c.target_order.reduce((n,m)=>n+c.targets[m].endpoints.length,0)===92);
 ck("all49 new, no accepted compilation",c.target_order.every(m=>!ctx.modules[m]));
 for(const r of recipe.targets){
  const t=c.targets[r.module];ck("target source "+r.module,t.source_blob===r.source.blob&&t.source_sha256===r.source.sha256&&t.source_bytes===r.source.bytes&&t.public_source_path===r.source.path);
  ck("target imports "+r.module,eq(t.imports,r.imports));ck("target audit "+r.module,eq(t.audit,r.audit)&&eq(t.endpoints,r.endpoints));
 }
 for(const[m,r]of Object.entries(old.modules))ck("prior398 module "+m,eq(c.modules[m],r));
 for(const[p,r]of Object.entries(c404.files))ck("prior988 file "+p,eq(c.files[p],r));
 for(const[m,r]of Object.entries(c404.modules))ck("prior404 module "+m,eq(c.modules[m],r));
 for(const[m,r]of Object.entries(canonical.modules))ck("canonical402 module "+m,eq(c.modules[m],r));
 ck("exact405 modules",Object.keys(c.modules).length===405&&c.verified_dependency_count===405&&eq(c.modules,ctx.modules));
 ck("exact990 accepted and1039 staged files",Object.keys(ctx.files).length===990&&Object.keys(c.files).length===1039);
 ck("only Adjacent added to404",eq(Object.keys(ctx.modules).filter(n=>!c404.modules[n]),["P196.UniformSixRelaxationProbe.NinePairAdjacentBoundary"]));
 ck("only Dual2 and Adjacent1 beyond canonical402",eq(Object.keys(ctx.modules).filter(n=>!canonical.modules[n]).sort(),[...b.selectedPlanData.module_order,...b.adjPlanData.module_order].sort()));
 ck("canonical incomplete closure qualification retained",b.scope.includes("result")&&b.copyPlanData.qualification.includes("external Dual import")&&!canonical.modules["P196.UniformSixRelaxationProbe.NinePairDualBoundary"]&&!!ctx.modules["P196.UniformSixRelaxationProbe.NinePairDualBoundary"]);
 ck("old28 hosted groups literal",eq(c.accepted_after322_groups.slice(0,28),old.accepted_after322_groups));
 ck("new29th group literal saved evidence",c.accepted_after322_groups.length===29&&eq(c.accepted_after322_groups[28],L("f49b:recovered6_group")));
 ck("qualified local descriptors literal",eq(c.local_original_scalar_copy,old.local_original_scalar_copy)&&eq(c.local_original_entries,old.local_original_entries));
 for(const[p,v]of Object.entries(old.public_files))ck("old public "+p,eq(c.public_files[p],v));
 for(const[p,v]of Object.entries(c.public_files))ck("strict public "+p,Object.keys(v).sort().join(",")==="bytes,sha256"&&Number.isInteger(v.bytes)&&v.bytes>=0&&/^[a-f0-9]{64}$/.test(v.sha256));
 const allowed=["branch","parent_commit","original_source_commit","verified_dependency_count","public_files","restoration_helper","publication_helper","historical_publication_helper","recovered6_inputs_api","scope","controller_sha256","selected_hosted_dual_copy","selected_hosted_adjacent_copy","accepted_context","base398_context","base404_context","modules","files","accepted_after322_groups","target_order","targets","target_reachable_project_dependencies","target_reachable_project_dependency_count","query22_reviewed_successor49_preparation"];
 for(const[k,v]of Object.entries(old))if(!allowed.includes(k))ck("unchanged caller field "+k,eq(c[k],v));
 ck("caller operations confined to declared fields",b.callerDelta.operations.every(x=>allowed.includes(x.path[0])));
 let dictionaries=0;
 function pub(label,p){dictionaries++;ck("executable public "+label,p&&typeof p.path==="string"&&eq(c.public_files[p.path],{sha256:p.sha256,bytes:p.bytes}));}
 for(const[k,p]of Object.entries(c))if(p&&typeof p==="object"&&p.path&&p.sha256&&p.bytes!==undefined&&(/context$/.test(k)||["restoration_helper","publication_helper","historical_publication_helper","recovered6_inputs_api","base322_plan","base322_restoration_helper","local_original_entries"].includes(k)))pub(k,p);
 function groupPublic(label,g){for(const[n,p]of Object.entries(g.records))pub(label+" record "+n,p);for(const[i,p]of g.evidence.entries())pub(label+" evidence "+i,p);for(const m of g.modules)for(const k of["source","encoded_object"])pub(label+" pair "+m+" "+k,g.pairs[m][k]);}
 for(const[i,g]of c.accepted_after322_groups.entries())groupPublic("hosted "+i,g);
 for(const n of["local_original_scalar_copy","selected_hosted_dual_copy","selected_hosted_adjacent_copy"]){pub(n+" helper",c[n].helper);pub(n+" plan",c[n].plan);}
 for(const[n,p]of Object.entries(b.selectedPlanData))if(p?.path&&p.sha256&&p.bytes!==undefined)pub("Dual plan "+n,p);
 for(const[n,p]of Object.entries(b.adjPlanData))if(p?.path&&p.sha256&&p.bytes!==undefined)pub("Adjacent plan "+n,p);
 const dualGroup=L("r6:selected_group");ck("saved Dual group available",!!dualGroup);if(dualGroup)groupPublic("selected Dual",dualGroup);
 groupPublic("selected Adjacent",L("f49b:adjacent_group"));
 for(const m of c.target_order){pub("new source "+m,{path:c.targets[m].public_source_path,sha256:c.targets[m].source_sha256,bytes:c.targets[m].source_bytes});pub("new audit "+m,c.targets[m].audit);}
 const helper=tx(b.controls.selected_hosted_helper),adj=L("f49b:adjacent_helper_text"),wrapper=tx(b.controls.wrapper),gate=tx(b.controls.gate),wf=tx(b.controls.workflow);
 const sp=b.selectedPlanData,ap=b.adjPlanData;
 ck("exact Dual operation literal",helper.includes("assert plan['copy_operation_id'] == '"+b.config.copy_operation_id+"'")&&sp.copy_operation_id===b.config.copy_operation_id);
 ck("exact Adjacent operation literal",adj.includes("assert plan['copy_operation_id'] == '"+b.config.adjacent_copy_operation_id+"'")&&ap.copy_operation_id===b.config.adjacent_copy_operation_id);
 ck("exact both fresh native guards",sp.native_guard===b.config.guard_label_only&&ap.native_guard===b.config.guard_label_only&&adj.includes("assert plan['native_guard'] == '"+b.config.guard_label_only+"'"));
 for(const[name,key]of [["selected_hosted_helper","DUAL_HELPER_SHA"],["selected_adjacent_helper","ADJACENT_HELPER_SHA"],["recovered6_inputs_api","RECOVERED6_INPUTS_SHA"]])ck("wrapper helper SHA "+key,wrapper.includes(key+" = '"+b.controls[name].sha256+"'"));
 ck("current helper identity",c.publication_helper.sha256===b.controls.publication_helper.sha256&&wrapper.includes("PUBLICATION_HELPER_SHA = '"+b.controls.publication_helper.sha256+"'"));
 ck("historical publisher unchanged",eq(c.historical_publication_helper,old.publication_helper)&&eq(sp.publication_helper,old.publication_helper)&&eq(ap.publication_helper,old.publication_helper));
 ck("Dual three-field projection",eq(sp.projection.changed_fields,["accepted_context","modules","publication_helper"])&&wrapper.includes("assert {k for k in c if dual_c[k] != c[k]} == {'accepted_context', 'modules', 'publication_helper'}"));
 ck("Adjacent one-field projection",eq(ap.projection.changed_fields,["publication_helper"])&&wrapper.includes("assert {k for k in c if adjacent_c[k] != c[k]} == {'publication_helper'}"));
 ck("immutable prior386 projection",eq(sp.final_selected_context,c.base386_context)&&eq(sp.projection.accepted_context,c.base386_context)&&wrapper.includes("dual_c['modules'] = base386['modules']"));
 ck("Adjacent final405 and basis404",eq(ap.final_selected_context,b.context)&&eq(ap.current_basis_context,b.prior_selected_context));
 for(const[n,pl]of [["Dual",sp],["Adjacent",ap]]){const code=n==="Dual"?helper:adj,match=code.match(/FIXED = json\.loads\(r'''([\s\S]*?)'''\)/);ck(n+" FIXED parse",!!match);if(match){const f=JSON.parse(match[1]);for(const[k,p]of Object.entries(f.pins||{}))ck(n+" fixed pin "+k,eq(id(pl[k]),p));}}
 const rg=c.accepted_after322_groups.filter(g=>g.original_output==="/home/runner/work/_temp/d13-query22-c0-fixed-remaining6-seventeen-zero-successor-source02-chain");
 ck("one exact recovered6 group",rg.length===1&&rg[0].modules.length===6&&rg[0].original_receipt_commit==="555cfb010bfc582ca10b9608c75ee35d01a059d5");
 ck("caller-only original Inputs dispatch",wrapper.includes("if root == Path(RECOVERED6_OUTPUT):\n            return original_inputs_api['Inputs'](root)\n        return ordinary_inputs(root)")&&!wrapper.includes("ordinary_inputs(root,"));
 ck("new old-group constructor default retained",wrapper.includes("ordinary_inputs = publisher['Inputs']")&&wrapper.includes("publisher['Inputs'] = inputs_for_original_group"));
 ck("original publication failure retained",rg[0].original_native_publication.exit_code===1&&rg[0].original_native_publication.manifest===null);
 const local=new Set(["Query22C0HighPairScalar","Query22C0HighPairEleventhScalar"]),project=m=>m.startsWith("P196.")||local.has(m),seen=new Set(),reached=new Set(),edges=[],core=new Set(),ready=new Set(Object.keys(c.modules));
 for(const m of c.target_order){ck("target topological "+m,c.targets[m].imports.filter(project).every(d=>ready.has(d)));ready.add(m);}
 function visit(n){if(seen.has(n))return;seen.add(n);const r=c.targets[n]||c.modules[n];ck("graph node "+n,!!r);if(!r)return;for(const d of r.imports){if(project(d)){edges.push([n,d]);visit(d);}else core.add(d);}if(!c.targets[n])reached.add(n);}
 c.target_order.forEach(visit);
 ck("220 exact imports",reached.size===220&&eq([...reached].sort(),c.target_reachable_project_dependencies));
 ck("456 exact graph edges",edges.length===456&&eq(edges,b.closureData.edges));
 ck("11 exact roots",core.size===11&&eq([...core].sort(),b.closureData.core_imports));
 for(const[m,r]of Object.entries(c.modules)){ck("accepted project dependencies "+m,r.imports.filter(project).every(d=>!!c.modules[d]));for(const k of["source","object"])ck("accepted file "+m+" "+k,c.files[r[k]]?.sha256===r[k+"_sha256"]);}
 function block(s,n){const p=s.indexOf("def "+n+"("),q=s.indexOf("\ndef ",p+1);if(p<0)throw Error(n);return s.slice(p,q<0?s.length:q);}
 for(const n of["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"])ck("unchanged proof routine "+n,block(gate,n)===block(L("f49b:gate_text"),n));
 ck("validate_plan only accepted count",block(gate,"validate_plan").replace("c['verified_dependency_count'] == 405","c['verified_dependency_count'] == 398")===block(L("f49b:gate_text"),"validate_plan"));
 ck("whole8534 unchanged wrapper validator",wrapper.includes(L("f49b:validator_text"))&&H.pinText(L("f49b:validator_text")).bytes===8534);
 ck("whole8534 unchanged Dual validator",helper.includes(L("f49b:validator_text")));
 ck("whole8534 unchanged Adjacent validator",adj.includes(L("f49b:validator_text")));
 const textSpecs=[["dual_helper",b.controls.selected_hosted_helper,"f49b:dual_helper_text"],["wrapper",b.controls.wrapper,"f49b:wrapper_text"],["gate",b.controls.gate,"f49b:gate_text"],["report",b.controls.report,"f49b:reporter_template_text"],["publisher",b.controls.publisher,"f49b:publisher_text"],["workflow",b.controls.workflow,"f49b:workflow_text"]];
 for(const[n,p,key]of textSpecs){const d=b.edits[n],r=U.editText(L(key),d.edits.map(e=>[e.label,e.before,e.after,e.occurrences]),n);ck("whole text inverse "+n,r.text===tx(p)&&r.delta.whole_forward_inverse_exact);}
 const jsonSpecs=[["caller",L("f49b:baseline_caller_text"),b.controls.caller],["selected_dual_plan",L("f49b:selected_plan_text"),b.selected.plan],["selected_adjacent_plan",L("f49b:adjacent_plan_text"),b.adjacent.plan],["copy_plan",L("f49b:copy_plan_text"),b.copyPlan],["plan",L("f49b:baseline_plan_text"),b.planPin],["envelope",L("f49e:files")["CALLER_ENVELOPE_TEMPLATE.json"].text,b.envelopePin]];
 for(const[n,before,p]of jsonSpecs){const d=JSON.parse(tx(b.deltas[n]));ck("JSON forward "+n,U.json(D.reorder(D.apply(JSON.parse(before),d.operations,false),d.serialization.forward_key_orders))===tx(p));ck("JSON inverse "+n,U.json(D.reorder(D.apply(JSON.parse(tx(p)),d.operations,true),d.serialization.inverse_key_orders))===before);}
 ck("Dual helper one literal only",helper.replace(b.config.copy_operation_id,L("f49b:selected_plan").copy_operation_id)===L("f49b:dual_helper_text"));
 ck("Adjacent helper source unchanged",eq(H.pinText(adj),id(b.controls.selected_adjacent_helper)));
 for(const k of["cpu_seconds","wall_seconds","address_space_bytes","threads","object_limit_bytes"])ck("unchanged resource "+k,b.plan.limits[k]===rt.limits[k]);
 ck("external caller exact identity",eq(id(b.controls.caller),{blob:b.envelope.source_pins.blob,sha256:b.envelope.source_pins.sha256,bytes:b.envelope.source_pins.bytes}));
 ck("exact bound oversized caller",b.controls.caller.bytes>8388608&&b.controls.caller.bytes<=33554432);
 ck("acyclic caller excludes envelope and itself",!c.public_files[b.envelopePin.path]&&!c.public_files[b.controls.caller.path]&&!c.public_files[b.controls.workflow.path]);
 ck("envelope exact49 and92",eq(b.envelope.target_order,c.target_order)&&b.envelope.endpoint_audit_count===92&&b.envelope.native_guard===b.config.guard_label_only);
 ck("order digest",H.pinText(JSON.stringify(c.target_order)).sha256==="f687bc639748e564b2fe7e7c403ab08424d510ba4887a24384726835e1352708");
 ck("current helper envelope exact",eq(id(b.controls.publication_helper),b.envelope.publication_helper));
 for(const k of["caller","report","publisher"])ck("workflow hash "+k,wf.includes(b.controls[k].sha256));
 ck("workflow exact external envelope",wf.includes(b.envelopePin.sha256)&&wf.includes("CALLER_ENVELOPE_SHA256"));
 ck("one exact push selector",wf.includes("branches: ["+b.config.branch+"]")&&!wf.includes("workflow_dispatch")&&!wf.includes("pull_request"));
 ck("workflow actual path selector",wf.includes("'"+b.config.workflow_path+"'"));
 ck("fresh report canonical directory",tx(b.controls.report).includes(b.config.report_prefix)&&tx(b.controls.publisher).includes(b.config.report_prefix));
 for(const[p,v]of Object.entries(b.files))if(v.text!==undefined)ck("text identity "+p,eq(H.pinText(v.text),id(v)));
 ck("operations still preparation only",L("f49b:runtime").operations.original===0&&L("f49b:runtime").operations.ref===0);
 return {schema:"p196.frozen49-author-controls-check.v1",status:failures.length?"FAIL":"PASS",counts:{checks:rows.length,failures:failures.length,executable_public_dictionaries:dictionaries,old_public_pins:Object.keys(old.public_files).length,current_public_pins:Object.keys(c.public_files).length,caller_operations:b.callerDelta.operations.length},failures,checks:rows,operations:{proof:0,helper:0,original:0,ref:0},qualification:"Static JSON/text/graph/inverse verification only; the independent concrete controls peer and final path binding remain separate."};
}