function verifyNative02(D,H,G){
const checks=[],ck=(id,ok)=>checks.push({id,pass:!!ok}),eq=(id,x,y)=>ck(id,JSON.stringify(H.canon(x))===JSON.stringify(H.canon(y)));
const p=D.plan,o=D.baseline.plan.value,a=D.admission.value,e=D.evidence,sp=D.source_plan.value;
eq("parent.commit",D.parent.sha,"6ca7d4e1003efd05a0d60fa03aa8aa226d6a71c9");eq("parent.tree",D.parent.tree.sha,"e7c2184158eef671033e37d5e663c777ba98c601");
for(const k of ["schema","binding_status","repository","pending_bindings","accepted_input","intake_transport","limits","runtime_artifact"])eq("plan.unchanged."+k,p[k],o[k]);
for(const k of ["base_commit","checker_sha256","checker_source_commit","compiler_sha256","controller_sha256","intake_sha256","utility_sha256","accepted_input_pairs","target_count","target_order","endpoint_count","endpoint_counts"])eq("proof.unchanged."+k,p.proof[k],o.proof[k]);
eq("branch",p.branch,"research/e8-hosted-seven-fifteen-three-crop623-02");eq("workflow.path",p.workflow_path,".github/workflows/research-e8-hosted-seven-fifteen-three-crop623-02.yml");eq("native.id",p.cohort_id,"sevenfifteenthree02");
eq("admission",p.scope.actual_source_root_acceptance,D.admission.pin);eq("admission.status",a.status,"ROOT_ACTUAL_SOURCE_ADMITTED_FOR_FIRST_NATIVE_GATE_UNCOMPILED");eq("admission.checks",a.check_count,881);eq("admission.originals",a.original_whole_checks,5223);
for(const field of ["commit","tree"]){eq("source."+field,p.proof["source_"+field],a.actual_source[field]);eq("freeze."+field,e.freeze.value["source_"+field],a.actual_source[field]);eq("commit_record."+field,e.commit_record.value["source_"+field],a.actual_source[field]);}
eq("proof.plan_sha",p.proof.plan_sha256,D.source_plan.pin.sha256);eq("proof.plan_bytes",p.proof.plan_bytes,D.source_plan.pin.bytes);eq("proof.plan_path",p.proof.plan_path,a.actual_source.plan.path);eq("freeze.plan",e.freeze.value.source_input_plan_sha256,p.proof.plan_sha256);
eq("bundle.sha",p.proof.source_bundle.sha256,a.actual_source.bundle.sha256);eq("bundle.bytes",p.proof.source_bundle.bytes,a.actual_source.bundle.bytes);
ck("local_bundle_only",a.actual_source.local_bundle_only_commit&&a.actual_source.remote_get_forbidden&&!p.scope.source_bundle_only.remote_source_object_fetch_permitted);
for(const k of ["runner_path","runner_sha256","intake_path","intake_sha256","utility_path","utility_sha256","legacy_intake_path","legacy_intake_sha256","runtime","limits","native_input","target_order"])eq("frozen_plan.preserved."+k,sp[k],D.previous_source_plan.value[k]);
eq("stage_limits",sp.limits,p.limits.original_proof_stage_limits);eq("target_order",sp.target_order,p.proof.target_order);eq("endpoint_counts",p.proof.endpoint_counts,[1,2,2]);eq("target_count",p.proof.target_count,3);eq("endpoint_count",p.proof.endpoint_count,5);
const st=sp.seven_fifteen_three_crop623_staging;eq("pending.ancestors",st.exact_pending_ancestors,p.scope.required_pending_predecessors);eq("pending.external",st.pending_external_source_dependencies,[]);
ck("no_companions",p.scope.excluded_companion_sources&&p.scope.no_Boundary_target_in_current_cohort);ck("no_accepted_reproof",!p.scope.all623_accepted_sources_recompiled&&!p.scope.all623_accepted_sources_replayed&&p.scope.accepted_Crop_is_preserved_unselected_input);
eq("repair.authority",p.scope.current_source_normalization_repair.root_interface_receipt,e.repair_review.pin);eq("repair.status",e.repair_review.value.status,"ROOT_SOURCE_REPAIR_INTERFACE_PASS_UNCOMPILED");eq("repair.checks",e.repair_review.value.check_count,272);
let declarationCount=0,endpointCount=0;
for(let i=0;i<3;i++){
 const m=sp.target_order[i],s=D.sources[m],api=e.source_api.value.targets[i],meta=sp.modules[m],rp=e.repair_review.value.sources[i];
 eq(m+".source_pin",s.pin,api.source);eq(m+".repair_pin",s.pin,rp.source);eq(m+".admission_pin",s.pin,Object.fromEntries(["git_blob","sha256","bytes"].map(k=>[k,a.scope.source_files[i][k]])));eq(m+".sha",s.pin.sha256,meta.sha256);eq(m+".bytes",s.pin.bytes,meta.bytes);
 eq(m+".imports",[...s.text.matchAll(/^\s*import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),meta.imports);eq(m+".options",[...s.text.matchAll(/^set_option[^\n]+/gm)].map(x=>x[0]),meta.options);
 ck(m+".raw_gate",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(s.text));eq(m+".namespace",[...s.text.matchAll(/^namespace\s+(\S+)\s*$/gm)].map(x=>x[1]),[api.namespace]);
 const prints=[...s.text.matchAll(/^#print\s+axioms\s+(\S+)\s*$/gm)].map(x=>x[1]).map(x=>x.includes(".")?x:api.namespace+"."+x);eq(m+".prints",prints,meta.endpoints);eq(m+".endpoint_count",prints.length,[1,2,2][i]);
 for(const d of api.declarations){ck(m+"."+d.name+".definition",s.text.slice(d.start_utf16,d.end_utf16)===d.definition);ck(m+"."+d.name+".header",s.text.slice(d.start_utf16,d.type_end_utf16)===d.header);eq(m+"."+d.name+".definition_pin",G.textPin(d.definition),d.definition_pin);eq(m+"."+d.name+".header_pin",G.textPin(d.header),d.header_pin);declarationCount++;}
 for(const d of api.public_types){const t=a.scope.public_types.find(x=>x.module===m&&x.name===d.name);ck(m+"."+d.name+".public_type",t&&t.statement===d.header);endpointCount++;}
}
eq("all_declarations",declarationCount,36);eq("all_public_types",endpointCount,5);
const req=e.required101.value;eq("required_count",req.required_names.length,101);eq("record_count",Object.keys(req.records).length,101);eq("required_names",req.required_names,p.scope.required_project_dependency_names);
for(const m of req.required_names){eq("record.map."+m,req.records[m],D.input.crop_map.value[m]);eq("record.staging."+m,req.records[m],e.staging.value.accepted_dependency_bindings[m]);for(const k of ["source","source_sha256","object","object_sha256","imports","provenance"])ck("record.field."+m+"."+k,Object.hasOwn(req.records[m],k));}
const needed=new Set(),pending={};
function walk(m,seen,pend){if(seen.has(m))return;seen.add(m);if(sp.modules[m]){pend.add(m);for(const q of sp.modules[m].imports)if(q.startsWith("P196."))walk(q,seen,pend);}else{if(!req.records[m])throw Error("Missing accepted import "+m);needed.add(m);for(const q of req.records[m].imports)if(q.startsWith("P196."))walk(q,seen,pend);}}
for(const m of sp.target_order){const seen=new Set(),pend=new Set();walk(m,seen,pend);pend.delete(m);pending[m]=sp.target_order.filter(x=>pend.has(x));}
eq("recursive_imports",[...needed].sort(),[...req.required_names].sort());eq("recursive_pending",pending,p.scope.required_pending_predecessors);
eq("input.map_pin",D.input.crop_map.pin,p.scope.actual_input_map);eq("input.intake_pin",D.input.crop_intake.pin,p.scope.actual_input_intake);eq("input.plan_pin",D.input.crop_input_plan.pin,p.scope.actual_input_plan);eq("input.map_count",Object.keys(D.input.crop_map.value).length,623);
const texts={wrapper:D.baseline.wrapper.text,packer:D.baseline.packer.text,assembler:D.baseline.assembler.text,restore:D.baseline.restore.text,diagnostic:D.baseline.display.text};
eq("functions.count",D.baseline.api.value.function_api.count,65);
for(const r of D.baseline.api.value.function_api.complete_baseline_and_current_spans){const s=r.current;ck("function."+r.file+"."+r.name,texts[r.file].slice(s.start_utf16,s.end_utf16)===s.text);eq("function_pin."+r.file+"."+r.name,G.textPin(s.text),s.pin);}
let f=D.baseline.plan.text,r=D.plan_text;
for(const x of [...D.inverse.plan_root_spans].sort((a,b)=>b.before.start_utf16-a.before.start_utf16)){ck("plan.before."+x.key,f.slice(x.before.start_utf16,x.before.end_utf16)===x.before.text);f=f.slice(0,x.before.start_utf16)+x.after.text+f.slice(x.before.end_utf16);}
for(const x of [...D.inverse.plan_root_spans].sort((a,b)=>b.after.start_utf16-a.after.start_utf16)){ck("plan.after."+x.key,r.slice(x.after.start_utf16,x.after.end_utf16)===x.after.text);r=r.slice(0,x.after.start_utf16)+x.before.text+r.slice(x.after.end_utf16);}
ck("plan.exact_forward",f===D.plan_text);ck("plan.exact_reverse",r===D.baseline.plan.text);
let wf=D.baseline.workflow.text;for(const g of D.inverse.workflow_groups){eq("wf.count."+g.before,wf.split(g.before).length-1,g.occurrences);wf=wf.split(g.before).join(g.after);}ck("wf.exact_forward",wf===D.workflow_text);for(const g of [...D.inverse.workflow_groups].reverse())wf=wf.split(g.after).join(g.before);ck("wf.exact_reverse",wf===D.baseline.workflow.text);
ck("wf.plan_sha",D.workflow_text.includes(G.textPin(D.plan_text).sha256));ck("wf.wrapper_sha",D.workflow_text.includes(D.baseline.wrapper.pin.sha256));
const times=[...D.workflow_text.matchAll(/^\s{8}timeout-minutes:\s*(\d+)/gm)].map(x=>+x[1]);eq("wf.step_budget",times.reduce((a,b)=>a+b,0),359);
for(const s of ["    timeout-minutes: 360","sparse-checkout-cone-mode: false","persist-credentials: false","test \"$GATE_OUTCOME\" = success","test \"$PACKAGE_OUTCOME\" = success","test \"$ARCHIVE_OUTCOME\" = success","test \"$RECEIPT_OUTCOME\" = success"])ck("wf.guard."+s,D.workflow_text.includes(s));
const paths=D.workflow_text.match(/          sparse-checkout: \|\n([\s\S]*?)\n\n/)[1].trim().split("\n").map(x=>x.trim());
eq("checkout.count",paths.length,87);eq("checkout.unique",new Set(paths).size,87);ck("checkout.exact_anchors",paths.every(x=>x.startsWith("/")&&!/[*?]/.test(x)));
for(const x of D.inherited){ck("checkout.binding."+x.path,paths.includes("/"+x.path)&&x.baseline===x.current);ck("checkout.regular."+x.path,x.binding.entry.type==="blob"&&x.binding.entry.mode==="100644");}
eq("checkout.inherited",D.inherited.length,78);eq("checkout.opaque_parts",D.inherited.filter(x=>x.opaque).length,70);
eq("staging.writes",e.staging.value.writes.length,65);eq("staging.changes",e.changed.value.files.length,68);eq("original.files",a.original_subtree.files,455);eq("original.subtree",a.original_subtree.sha,"905e3aebeed80bd0592601f8e0272cef25db9ca0");
ck("original.consumed",Object.values(p.scope.original_source_archives).every(x=>x==="CONSUMED_FOREVER"));
return {schema:"e8-corrected-three-native02-static-author-checks-v1",check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,fail_count:checks.filter(x=>!x.pass).length,checks,failures:checks.filter(x=>!x.pass),no_native_execution:true};
}