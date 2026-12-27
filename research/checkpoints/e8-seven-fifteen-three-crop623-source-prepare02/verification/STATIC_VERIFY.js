(function staticReview() {
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const checks=[];function check(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);}
 const bundle=load("prep3r02_CurrentBundle"),oldbundle=load("prep3r02_BaseBundle");
 const constants=load("prep3r02_CurrentConstants"),oldconst=load("prep3r02_BaseConstants"),stage=constants.STAGING;
 const descriptor=load("prep3r02_CurrentDescriptor").value,proof=load("prep3r02_CurrentProofPlan").value,staticFiles=load("prep3r02_CurrentStaticFiles").value;
 const repair=stage.normalization_repair,api=bundle[repair.source_api.path].value,packet=bundle[repair.source_packet.path].value,deps=bundle[repair.dependencies.path].value,root=bundle[repair.root_review.path].value,custody=bundle[repair.author_custody.path].value;
 const targetOrder=constants.TARGET_ORDER,oldReviews=stage.current_mathematical_reviews;
 const pin=(x)=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
 check("fixed parent commit",load("prep3r02_Meta_parent_commit").sha==="c1930ac1801b4e69ed0f40ced0946f7fdb50e175");
 check("fixed parent complete tree",load("prep3r02_Meta_parent_commit").tree.sha==="0bd648e5d5cbaf450238e82e2939391beb2f9049");
 check("executed baseline head",load("prep3r02_Meta_baseline_run").head_sha==="8c33c606156c032405675c036d4e89b6eb29e001");
 check("executed baseline success/attempt",load("prep3r02_Meta_baseline_run").status==="completed"&&load("prep3r02_Meta_baseline_run").conclusion==="success"&&load("prep3r02_Meta_baseline_run").run_attempt===1);
 check("three targets / five endpoints",targetOrder.length===3&&eq(proof.target_order,targetOrder)&&eq(descriptor.scope.endpoint_counts,[1,2,2])&&eq(proof.modules,constants.TARGET_BINDINGS));
 check("repair same binding in all three controls",eq(repair,descriptor.normalization_repair)&&eq(repair,proof.seven_fifteen_three_crop623_staging.normalization_repair));
 check("exact root receipt",eq(root,repair.root_expected_fields));
 check("root scope",eq(root.scope,{targets:3,endpoints:5,required_accepted_records:101,same_cohort_pending_edges:2}));
 for(const [a,b]of[["packet","source_packet"],["API","source_api"],["author_custody","author_custody"],["checks","root_checks"],["observed_failure","observed_native_failure"]])check("root pin "+a,eq(root[a],pin(repair[b])));
 const rc=bundle[repair.root_checks.path].value;check("root check schema/status",rc.schema===repair.root_checks_schema&&rc.status===repair.root_checks_status&&rc.status==="PASS_SOURCE_ONLY");
 check("complete 272 genuine checks",rc.checks.length===272&&root.check_count===272);rc.checks.forEach((x,i)=>check("root source-interface check "+i,x.pass===true));
 const failure=bundle[repair.observed_native_failure.path].value;
 check("zero historical accepted targets",failure.accepted_modules===0&&failure.accepted_endpoints===0);
 check("current source packet schema/status",packet.schema==="e8-seven-fifteen-three-normalization-repair02-source-packet-v1"&&packet.status==="SOURCE_ONLY_UNCOMPILED");
 check("current API schema/status/counts",api.schema==="e8-seven-fifteen-three-normalization-repair02-api-v1"&&api.status==="SOURCE_ONLY_UNCOMPILED"&&api.target_count===3&&api.endpoint_count===5&&api.own_declaration_count===36);
 check("packet complete pins",eq(packet.current_api,pin(repair.source_api))&&eq(packet.dependencies,pin(repair.dependencies))&&eq(packet.target_order,targetOrder));
 check("joint dependency schema/counts",deps.schema==="e8-seven-fifteen-three-normalization-repair02-complete-dependencies-v1"&&deps.accepted_dependency_count===101&&Object.keys(deps.accepted_records).length===101&&deps.logical_count===104);
 check("no synthesized map",deps.runtime_input_map===null&&deps.accepted_object_union_created===false);
 check("repair author custody candidate and packet",custody.candidate.commit===root.candidate&&custody.candidate.tree===root.tree&&eq(custody.source_packet,root.packet));
 const sourceTexts={},scoped=load("prep3r02_Control_functions").after.scoped_endpoints.text;
 for(let i=0;i<3;i++){
  const original=descriptor.targets[i],name=targetOrder[i],cb=repair.targets[i],pa=packet.targets[i],a=api.targets[i],dd=deps.targets[i],r=root.sources[i],oldBinding=oldReviews[name],prior=oldbundle[oldBinding.api.path].value,priorDeps=oldbundle[oldBinding.dependencies.path].value;
  check("ordered module "+i,[original,cb,pa,a,dd,r].every(x=>x.module===name));
  check("current six-way source pin "+i,[pa.source,a.source,dd.source,r.source,pin(cb.current_source)].every(x=>eq(x,pin(original))));
  check("historical five-way source pin "+i,[pa.baseline_source,a.baseline_source,r.baseline_source,pin(cb.historical_source),prior.source].every(x=>eq(x,original.historical_source)));
  check("three exact inverse pins "+i,[pa.exact_inverse,a.exact_inverse,r.exact_inverse].every(x=>eq(x,pin(cb.exact_inverse))));
  check("source namespace/imports/options retained "+i,a.namespace===original.namespace&&eq(a.imports,original.imports)&&eq(pa.imports,a.imports)&&eq(dd.imports,a.imports)&&eq(a.options,original.options)&&eq(a.printed_endpoints,original.endpoints)&&a.native_acceptance===false);
  check("prior API pin "+i,eq(a.prior_source_api,pin(oldBinding.api)));
  const accepted={...priorDeps.original622_records,"P196.NeutralNineCap.EightBulkLeftBoundaryCropClock":priorDeps.accepted_crop.complete_record};
  check("complete 101 records per source "+i,eq(accepted,deps.accepted_records));
  const before=bundle[cb.historical_source.path].text,after=bundle[cb.current_source.path].text,inv=bundle[cb.exact_inverse.path].value;sourceTexts[name]=after;
  check("inverse source identity "+i,eq(inv.baseline,original.historical_source)&&eq(inv.current,pin(original)));
  check("all characters in BMP "+i,[...before+after].every(c=>c.codePointAt(0)<=65535));
  check("exact group count "+i,inv.groups.length===cb.group_count&&cb.group_count===[7,13,21][i]);
  let cursor=0,result="";for(let j=0;j<inv.groups.length;j++){const g=inv.groups[j];check("forward source region "+i+":"+j,Number.isInteger(g.old_start_utf16)&&g.old_start_utf16>=cursor&&before.slice(g.old_start_utf16,g.old_start_utf16+g.old.length)===g.old);result+=before.slice(cursor,g.old_start_utf16)+g.new;cursor=g.old_start_utf16+g.old.length;}result+=before.slice(cursor);check("whole forward source "+i,result===after);
  let back=after;for(let j=0;j<inv.groups.length;j++){const g=inv.groups[j];check("reverse source region "+i+":"+j,back.slice(g.old_start_utf16,g.old_start_utf16+g.new.length)===g.new);back=back.slice(0,g.old_start_utf16)+g.old+back.slice(g.old_start_utf16+g.new.length);}check("whole reverse source "+i,back===before);
  check("declaration inventories "+i,a.declaration_count===a.declarations.length&&a.declarations.length===[8,13,15][i]&&prior.declarations.length===a.declarations.length);
  for(let j=0;j<a.declarations.length;j++){const d=a.declarations[j],e=prior.declarations[j];check("unchanged full header "+i+":"+j,eq([d.name,d.kind,d.private,d.header],[e.name,e.kind,e.private,e.header]));check("current full source span "+i+":"+j,after.slice(d.start_utf16,d.end_utf16)===d.definition&&after.slice(d.start_utf16,d.type_end_utf16)===d.header);}
  check("public endpoint count "+i,a.public_types.length===a.public_endpoint_count&&a.public_types.length===[1,2,2][i]);
  a.public_types.forEach((d,j)=>check("entire public declaration unchanged "+i+":"+j,d.definition===prior.public_types[j].definition));
  check("physical current source pin "+i,eq(G.textPin(after),pin(original)));
  check("physical import declarations "+i,eq([...after.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),original.imports));
  check("physical option commands "+i,eq([...after.matchAll(/^set_option .+$/gm)].map(x=>x[0]),original.options));
  check("physical namespace "+i,eq([...after.matchAll(/^namespace (\S+)$/gm)].map(x=>x[1]),[original.namespace]));
  check("unchanged raw token gate "+i,!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(after));
  const prints=[...after.matchAll(/^#print axioms (\S+)$/gm)];check("exact print order "+i,eq(prints.map(x=>x[1].includes(".")?x[1]:original.namespace+"."+x[1]),original.endpoints));
  const nsAt=after.indexOf("namespace "+original.namespace),endAt=after.indexOf("end "+original.namespace);check("all selected prints remain in namespace "+i,prints.every(x=>nsAt<x.index&&x.index<endAt));
  check("all exact public statement headers "+i,original.intended_types.every(t=>after.split(t.source_header).length===2)&&eq(a.public_types.map(t=>({endpoint:original.namespace+"."+t.name,statement:t.header})),original.intended_types.map(t=>({endpoint:t.endpoint,statement:t.statement}))));
 }
 check("three current Lean source bytes only",Object.keys(bundle).filter(x=>x.startsWith("source/")).length===3);
 check("historical review bindings byte-identical",eq(stage.current_mathematical_reviews,oldconst.STAGING.current_mathematical_reviews));
 check("same-cohort two direct edges",eq(stage.same_cohort_imports,oldconst.STAGING.same_cohort_imports)&&stage.same_cohort_imports.length===2);
 check("fixed ancestor sets unchanged",eq(stage.exact_pending_ancestors,oldconst.STAGING.exact_pending_ancestors));
 const complete=bundle[stage.complete101_binding.path].value,original622=bundle[stage.original622_authority.path].value;
 check("original622 map complete",Object.keys(original622).length===622);
 check("accepted101 complete",Object.keys(complete.records).length===101&&eq(complete.records,deps.accepted_records));
 for(const [name,record]of Object.entries(complete.records)){check("full accepted record "+name,eq(record,deps.accepted_records[name]));if(name!=="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock")check("original622 record preserved "+name,eq(record,original622[name]));}
 const positions=Object.fromEntries(targetOrder.map((n,i)=>[n,i])),observedEdges=[];
 for(const name of targetOrder){const seen=new Set(),pending=new Set();function visit(n){if(n in proof.modules){check("earlier pending edge "+name+" -> "+n,positions[n]<positions[name]);if(pending.has(n))return;pending.add(n);proof.modules[n].imports.forEach(visit);}else{check("accepted dependency exists "+name+" -> "+n,!!complete.records[n]);if(seen.has(n))return;seen.add(n);complete.records[n].imports.filter(x=>x.startsWith("P196.")).forEach(visit);}}
  const internal=proof.modules[name].imports.filter(x=>x in proof.modules);if(internal.length)observedEdges.push({module:name,imports:internal});proof.modules[name].imports.forEach(visit);
  check("exact full accepted closure "+name,eq([...seen].sort(),stage.required_project_dependency_names)&&seen.size===101);
  check("exact pending closure "+name,eq([...pending].sort(),[...stage.exact_pending_ancestors[name]].sort()));
 }
 check("observed same-cohort graph",eq(observedEdges,stage.same_cohort_imports));
 const oldPlan=oldbundle["proof_plan.json"].value;
 check("original465 evidence exact",eq(proof.evidence.slice(0,465),oldPlan.evidence.slice(0,465)));
 check("original21 support exact",eq(proof.support_files.slice(0,21),oldPlan.support_files.slice(0,21)));
 check("seven control additions exact",eq(proof.support_files.slice(21),oldPlan.support_files.slice(21))&&proof.support_files.length===28);
 check("519 evidence derived",proof.evidence.length===519&&stage.evidence_copies.length===51&&stage.actual_metadata.length===3);
 check("new evidence exact from final copies",eq(proof.evidence.slice(465),[...stage.evidence_copies,...stage.actual_metadata].map(({path,sha256,bytes})=>({path,sha256,bytes}))));
 check("55 bundle files exact",Object.keys(bundle).length===55&&staticFiles.bundle_file_count===55&&staticFiles.bundle_files.length===55);
 const staticPaths=new Set();for(const x of staticFiles.bundle_files){const path=x.path.slice(7),r=bundle[path];check("complete bundle binding "+path,!!r&&x.path.startsWith("bundle/")&&r.pin.sha256===x.sha256&&r.pin.bytes===x.bytes);check("unique bundle path "+path,!staticPaths.has(x.path));staticPaths.add(x.path);}
 check("bundle bytes exact",staticFiles.bundle_bytes===staticFiles.bundle_files.reduce((n,x)=>n+x.bytes,0));
 check("manifest matches driver bindings",eq(staticFiles.bundle_files,constants.BUNDLE_BINDINGS));
 check("58 fresh data writes derived",3+1+stage.evidence_copies.length+stage.actual_metadata.length===58&&stage.fresh_data_write_count===58);
 check("65 total writes derived",58+constants.SOURCE_CONTROL_BINDINGS.length===65&&stage.fresh_write_count===65);
 const oldConstantKeys=Object.keys(oldconst),allowed=new Set(["BRANCH","WORKFLOW","C11","STATIC_INPUTS","INPUT_CHECKPOINT","STAGING","BUNDLE_BINDINGS","NEW_PLAN","EVIDENCE_PREFIX","LOCAL_BRANCH","COHORT_ID","TARGET_BINDINGS"]);
 for(const n of oldConstantKeys)if(!allowed.has(n))check("unchanged control constant "+n,eq(oldconst[n],constants[n]));
 const functions=load("prep3r02_Control_functions");check("all42 function names exact",eq(Object.keys(functions.before),Object.keys(functions.after))&&Object.keys(functions.after).length===42);
 const modified=["validate_static","build_actual_specification","validate_primitive_plan","prepare"];
 for(const n of Object.keys(functions.before))check("complete function classification "+n,(functions.before[n].text===functions.after[n].text)===!modified.includes(n));
 check("namespace parser whole function unchanged",scoped===functions.before.scoped_endpoints.text);
 const driver=load("prep3r02_Control_driver").text;
 check("fixed checkout guard unchanged",driver.includes('repo == controls / "e8-seven-fifteen-three-crop623-checkout"'));
 let reverse=driver;for(const g of load("prep3r02_Control_driver_groups")){check("driver inverse region "+g.id,reverse.slice(g.start_utf16,g.start_utf16+g.new.length)===g.new);reverse=reverse.slice(0,g.start_utf16)+g.old+reverse.slice(g.start_utf16+g.new.length);}check("whole executed driver inverse",reverse===load("prep3r02_Base_Driver").text);
 let wf=load("prep3r02_Control_workflow").text;for(const g of [...load("prep3r02_Control_workflow_groups")].reverse()){check("workflow inverse group "+g.id,wf.split(g.new).length-1===g.occurrences);wf=wf.split(g.new).join(g.old);}check("whole executed workflow inverse",wf===load("prep3r02_Base_Workflow").text);
 const cp=load("prep3r02_Control_checkout_paths");check("148 exact checkout leaves",cp.length===148&&new Set(cp).size===148);
 const runtime=load("prep3r02_RuntimePaths"),parent=load("prep3r02_RuntimeParent"),base=load("prep3r02_RuntimeBaseline");
 check("85 inherited runtime paths",runtime.length===85);for(const path of runtime)check("actual inherited runtime leaf "+path,parent[path].present&&base[path].present&&eq(parent[path].entry,base[path].entry)&&cp.includes(path));
 const outer=load("prep3r02_Control_plan").value,oldOuter=load("prep3r02_Base_Plan").value;
 for(const name of ["helpers","artifacts","source","original_intake","accepted_input","limits"])check("outer plan unchanged "+name,eq(outer[name],oldOuter[name]));
 check("outer driver pin and path",outer.runner.sha256===load("prep3r02_Control_driver").pin.sha256&&outer.runner.bytes===load("prep3r02_Control_driver").pin.bytes&&outer.runner.path===load("prep3r02_Names").controls+"/hosted_primitive_two_prepare.py");
 check("outer staging exact",eq(outer.staging,stage));
 return{schema:"e8-seven-fifteen-three-crop623-prepare02-static-author-checks-v1",status:"PASS_SOURCE_CONTROL_ONLY_UNEXECUTED",check_count:checks.length,checks,limitations:["No Python helper, Lean compiler, proof checker, hosted job, original artifact, original log or opaque body was invoked/read.","Complete static exact-binding checks do not assert native acceptance."],actions:{runtime:0,compiler:0,original_acquisitions:0,ref_writes:0}};
})
