function validateCurrentFourPreparation(I,U){
const checks=[];function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
const B=I.subjects;function j(k){return JSON.parse(B[k].raw);}
for(const [k,b]of Object.entries(B))check("complete input identity "+k,U.git(b.raw)===b.pin.blob&&U.bytes(b.raw)===b.pin.bytes&&U.sha256(b.raw)===b.pin.sha256);
const m=j("manifest"),p=j("plan"),c=j("context"),oldc=j("old_context"),cat=j("catalog"),sp=j("sourcePlan"),d=j("dispatch"),s=j("sparse"),routes=j("routes"),bind=j("bindings"),tree=j("treeReceipt");
const targets=m.targets,order=targets.map(x=>x.module),nodes=new Map(c.nodes.map(n=>[n.module,n]));
check("exact four scope",U.eq(m.scope,{target_modules:4,theorem_endpoints:9,full_explicit_inputs:63,import_only_originals:158}));
check("complete graph counts",U.eq(c.counts,{nodes:162,originals:158,pending:4,project_edges:257,standard_edges:22,endpoint_queries:9,full_explicit_inputs:63}));
check("same context node identities",nodes.size===162&&c.nodes.length===162);
check("same unchanged import graph",U.eq(c.project_edges,oldc.project_edges)&&U.eq(c.standard_import_edges,oldc.standard_import_edges)&&U.eq(c.topological_order,oldc.topological_order));
const projects=[],standards=[];for(const n of c.nodes)for(const dep of n.imports)(nodes.has(dep)?projects:standards).push([n.module,dep]);
const sorted=a=>a.map(x=>JSON.stringify(x)).sort();
check("independent project import edges",U.eq(sorted(projects),sorted(c.project_edges))&&projects.length===257);
check("independent standard import edges",U.eq(sorted(standards),sorted(c.standard_import_edges))&&standards.length===22);
const seen=new Set();function visit(x){if(seen.has(x))return;check("reachable owning node "+x,nodes.has(x));seen.add(x);for(const y of nodes.get(x).imports)if(nodes.has(y))visit(y);}order.forEach(visit);
check("exact minimal closure",seen.size===162);
check("exact target order joins",U.eq(order,p.target_order)&&U.eq(order,sp.target_order)&&U.eq(order,d.selected_order)&&U.eq(order,c.pending_modules));
check("exact original order joins",U.eq(c.selected_original_order,p.original_order)&&p.accepted_order.length===158&&U.eq(p.accepted_order,p.original_order));
for(const n of oldc.nodes)if(!oldc.pending_modules.includes(n.module))check("literal previous original node "+n.module,U.eq(n,nodes.get(n.module)));
check("new accepted FiveEight original only",c.selected_original_order.includes("P196.Direct196Nongrowth.COneNineFiveEightSevenGrowing")&&!order.includes("P196.Direct196Nongrowth.COneNineFiveEightSevenGrowing"));
for(let i=0;i<targets.length;i++){
const t=targets[i],r=cat.targets[i],n=nodes.get(t.module),q=sp.selected_targets[i];
check("target complete source hash "+t.module,U.git(r.complete_source_raw)===t.source.blob&&U.bytes(r.complete_source_raw)===t.source.bytes&&U.sha256(r.complete_source_raw)===t.source.sha256);
check("target complete audit hash "+t.module,U.git(r.complete_audit_raw)===t.audit.blob&&U.bytes(r.complete_audit_raw)===t.audit.bytes&&U.sha256(r.complete_audit_raw)===t.audit.sha256);
check("target source context raw "+t.module,n.complete_source_raw===r.complete_source_raw&&q.complete_source_raw===r.complete_source_raw&&q.complete_audit_raw===r.complete_audit_raw);
check("target source audit pins "+t.module,U.eq(t.source,r.source)&&U.eq(t.audit,r.audit)&&U.eq(t.source,p.targets[i].source)&&U.eq(t.audit,p.targets[i].audit));
check("target import list "+t.module,U.eq(t.imports,r.imports)&&U.eq(t.imports,n.imports)&&U.eq(t.imports,q.imports));
check("target full endpoint signature "+t.module,U.eq(t.endpoints,r.endpoint_queries.map(x=>x.name))&&t.full_explicit_inputs===r.declared_full_input_counts.reduce((a,b)=>a+b,0));
check("target real audit declarations "+t.module,(r.complete_audit_raw.match(/^example\b/gm)||[]).length===t.audit_examples&&(r.complete_audit_raw.match(/^#check\b/gm)||[]).length===t.audit_check_directives&&(r.complete_audit_raw.match(/^#print axioms\b/gm)||[]).length===t.endpoints.length);
}
check("full audit totals",targets.reduce((n,t)=>n+t.full_explicit_inputs,0)===63&&targets.reduce((n,t)=>n+t.endpoints.length,0)===9&&targets.reduce((n,t)=>n+t.audit_queries,0)===17);
check("repair and skip partition",d.consumed_failures.length===1&&d.preceding_zero_invocation_skips.length===3&&d.completed_acceptances.length===1&&d.completed_acceptances[0].module==="P196.Direct196Nongrowth.COneNineFiveEightSevenGrowing");
check("genuine original run binding",d.prior_original_run.run_id==="52914454288"&&d.prior_original_run.source_commit==="8fb5dc5823c5e09b8cb7f180b06478f8b0608f63"&&d.prior_original_run.evidence_commit==="ad7676c3bf5d600c71778ec1b802ad30b98ca9da");
check("one exact measured successor",targets[0].source.blob==="00cb8d1ef52670e57055b4053cfd206ee3c271ad"&&d.consumed_failures[0].old_source.blob==="a6710f23fd69e5d14d0811627845beb096e9d8f3");
for(const row of d.preceding_zero_invocation_skips){const t=targets.find(x=>x.module===row.module);check("literal skipped target "+row.module,U.eq(row.old_target,t)&&row.proof_stage_invocations===0);}
for(const [name,box]of Object.entries(j("controllerInverse").functions)){check(name+" old full input",box.complete_old_source===B["old_"+name].raw);check(name+" selected full input",box.complete_new_source===B[name].raw);let raw=box.complete_old_source;for(const [i,e]of box.sequential_edits.entries()){check(name+" forward span "+i,raw.slice(e.start,e.start+e.before.length)===e.before);raw=raw.slice(0,e.start)+e.after+raw.slice(e.start+e.before.length);}check(name+" whole forward",raw===box.complete_new_source);for(const [i,e]of [...box.sequential_edits].reverse().entries()){check(name+" inverse span "+i,raw.slice(e.start,e.start+e.after.length)===e.after);raw=raw.slice(0,e.start)+e.before+raw.slice(e.start+e.after.length);}check(name+" whole inverse",raw===box.complete_old_source);}
for(const [name,oldKey,newKey,oldField,newField,editField]of [["helper","old_helper","helper","complete_old_source","complete_new_source","sequential_edits"],["workflow","old_workflow","workflow","old_whole","current_whole","edits"]]){
const v=j(name+"Inverse");check(name+" exact old body",v[oldField]===B[oldKey].raw);check(name+" exact selected body",v[newField]===B[newKey].raw);let raw=v[oldField];for(const [i,e]of v[editField].entries()){check(name+" forward span "+i,raw.slice(e.start,e.start+e.before.length)===e.before);raw=raw.slice(0,e.start)+e.after+raw.slice(e.start+e.before.length);}check(name+" whole forward",raw===v[newField]);for(const [i,e]of [...v[editField]].reverse().entries()){check(name+" reverse span "+i,raw.slice(e.start,e.start+e.after.length)===e.after);raw=raw.slice(0,e.start)+e.before+raw.slice(e.start+e.after.length);}check(name+" whole reverse",raw===v[oldField]);}
check("resolved current source-node trace count",c.selected_original_order.filter(x=>Object.hasOwn(nodes.get(x),"trace")).length===21&&routes.counts.source_node_trace_null===21&&bind.counts.source_node_trace_null===21&&B.helper.raw.includes("assert record_traces==131 and node_traces==21")&&!B.helper.raw.includes("node_traces==20"));
check("158 exact original member order",U.eq(p.accepted_members.map(x=>x.module),c.selected_original_order)&&p.accepted_members.length===158);
for(const r of p.accepted_members){const n=nodes.get(r.module);for(const kind of ["source","object"])check("original "+kind+" identity "+r.module,["blob","bytes","sha256"].every(k=>r[kind][k]===n[kind][k]));}
check("materializer pin joins",U.eq(m.materializer,p.materializer)&&U.eq(m.materializer,B.helper.pin));
check("plan pin joins",U.eq(m.input_plan,B.plan.pin)&&U.eq(m.companion_controls.dependency_carriers,B.plan.pin));
check("publisher manifest schema",B.publisher.raw.includes('P196_C436_M1_FOUR_ORIGINAL158_ACTUAL_V1')&&!B.publisher.raw.includes('P196_C434_M1_FIVE_ORIGINAL157_ACTUAL_V1'));
check("strict action and gate limits",m.limits.seconds_per_action===1200&&m.limits.address_space_bytes===8589934592&&m.limits.stack_bytes===67108864&&m.limits.threads===1&&m.execution_budget.gate_minutes===185&&m.execution_budget.job_minutes===300);
check("frozen function leaf pins",U.eq(m.function_reuse,j("old_manifest").function_reuse));
check("frozen Lean checker runtime",U.eq(m.runtime,j("old_manifest").runtime)&&m.base_commit==="ffcbc21d736fea0b9934c98ca12e4363a725e5ef");
check("actual publication parent",m.publication_parent.commit==="c3eb07bfaa14b80ca88661f150453486e7c01b52"&&m.actual_control_base.commit==="ad7676c3bf5d600c71778ec1b802ad30b98ca9da");
check("exact sparse guard body",B.sparseGuard.raw===B.old_sparseGuard.raw);
check("current complete acceptance inventory",s.acceptance_files.length===146&&j("acceptanceBasis").acceptance_files.length===146&&U.eq(s.acceptance_files,j("acceptanceBasis").acceptance_files));
check("literal145 acceptance records",U.eq(s.acceptance_files.filter(x=>x.path!==d.completed_acceptances[0].acceptance.path),j("old_sparse").acceptance_files));
check("exact11 original archive parts",s.archive_inputs.length===11&&U.eq(s.archive_inputs,p.original_archives.flatMap(x=>x.parts)));
check("exact sparse runtime path set",U.eq(s.runtime_paths,m.files.map(x=>x.path).sort())&&m.files.length===52);
check("current selected AST helper",B.workflow.raw.includes('("run_gate.py","persist.py","restore_original158.py","check_sparse_inventory.py")')&&!B.workflow.raw.includes('"restore_original157.py"'));
check("current manifest digest in workflow",B.workflow.raw.includes(B.manifest.pin.sha256)&&!B.workflow.raw.includes(B.old_manifest.pin.sha256));
const block=B.workflow.raw.slice(B.workflow.raw.indexOf("          sparse-checkout: |\n")+("          sparse-checkout: |\n").length,B.workflow.raw.indexOf("          sparse-checkout-cone-mode: false"));
check("exact sparse workflow path lines",U.eq(block.trim().split("\n").map(x=>x.trim().slice(1)),s.checkout_paths)&&s.checkout_paths.length===215);
const req=new Set([...m.files,...s.acceptance_files,...s.archive_inputs,...s.administrative_files].map(x=>x.path));
check("exact sparse checkout union",U.eq([...new Set([...req,s.manifest_path,s.workflow_path])].sort(),s.checkout_paths));
for(const q of [...m.files,...s.acceptance_files,...s.archive_inputs,...s.administrative_files]){const a=tree.actual_read_paths[q.path];check("actual prepared tree pin "+q.path,!!a&&a.sha===q.blob&&a.size===q.bytes&&a.mode==="100644"&&a.type==="blob");}
check("prepared exact additive control diff",tree.actual_diff.counts.ADD===27&&tree.actual_diff.counts.MOD===1&&tree.actual_diff.counts.DEL===0&&tree.actual_diff.changes.filter(x=>x.kind==="MOD")[0].path===s.workflow_path);
check("no source or proof action",I.proof_processes===0&&I.accepted_provider_rebuilds===0&&I.accepted_provider_replays===0);
return {schema:"P196_C436_FRESH_CURRENT_BINDING_AUTHOR_RESULT_V1",status:"PASS",checks,passed:checks.length,failed:0,selected:{manifest:B.manifest.pin,workflow:B.workflow.pin,runner:B.runner.pin,publisher:B.publisher.pin,helper:B.helper.pin,prepared_tree:tree.prepared_tree},scope:m.scope,proof_processes:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,qualification:"New current author metadata/inverse/source-binding checks only. Prior completed validators, source proofs, Python, AST, codecs and native stages were not executed. Distinct Root and BP reviews remain external authorities."};
}
