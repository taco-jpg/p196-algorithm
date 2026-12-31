function checkC434RemainingFive(I,U){
const checks=[];
(function currentC434IdentityChecks(I,U,Q){
const J=I.json,P=I.pins,R=I.raw_by_blob,M=J.manifest,C=J.context,O=J.owner,L=J.plan;
const q=(name,pass)=>Q.push({name,pass:!!pass}),eq=U.eq,raw=p=>R[p.blob],id=p=>({blob:p.blob||p.git_blob,bytes:p.bytes,sha256:p.sha256});
for(const [name,p]of [...Object.entries(P),...M.files.map(p=>[p.path,p])])q("identity "+name,typeof raw(p)==="string"&&U.git(raw(p))===p.blob&&U.bytes(raw(p))===p.bytes&&U.sha256(raw(p))===p.sha256);
q("current5/full80/157",eq(M.scope,{target_modules:5,theorem_endpoints:11,full_explicit_inputs:80,import_only_originals:157}));
q("current162/257/22",eq(C.counts,{nodes:162,originals:157,pending:5,project_edges:257,standard_edges:22,endpoint_queries:11,full_explicit_inputs:80}));
const names=M.targets.map(t=>t.module),nodes=new Map(C.nodes.map(n=>[n.module,n]));
q("exact residual order",eq(names,J.scheduler.requested_targets.filter(m=>!J.scheduler.accepted_modules.includes(m)))&&eq(names,L.target_order)&&eq(names,C.pending_modules));
q("actual4/1/4",J.scheduler.accepted_modules.length===4&&J.scheduler.failed_modules.length===1&&J.scheduler.skipped_modules.length===4);
for(let i=0;i<M.targets.length;i++){const t=M.targets[i],s=J.source_plan.selected_targets[i],k=J.catalog.targets[i],n=nodes.get(t.module),old=J.prior_plan.targets.find(o=>o.module===t.module);
q(t.module+" whole source",raw(t.source)===s.complete_source_raw&&raw(t.source)===k.complete_source_raw&&raw(t.source)===n.complete_source_raw);
q(t.module+" audit",raw(t.audit)===s.complete_audit_raw&&raw(t.audit)===k.complete_audit_raw&&eq(t.audit,old.audit));
q(t.module+" imports/public scope",eq(t.imports,old.imports)&&eq(t.imports,n.imports)&&eq(t.endpoints,old.endpoints)&&t.full_explicit_inputs===old.full_explicit_inputs);
q(t.module+" current source",eq(t.source,s.source)&&eq(t.source,k.source)&&eq(id(t.source),id(n.source))&&!O.selected_original_order.includes(t.module));
q(t.module+" exact repair/skip",i?eq(t,old):t.source.blob==="629338598f6a0b58aea98ac421a96b1436d1aadd");}
q("global203/historical199",O.provider_nodes.length===203&&O.module_members.length===203&&eq(O.provider_nodes.slice(0,199),O.historical_original199_nodes));
for(const [i,r]of J.routes.rows.entries()){const n=nodes.get(r.module),oi=O.selected_original_order.indexOf(r.module),m=O.module_members[oi];
q(r.module+" literal node",eq(n,O.provider_nodes[oi]));
q(r.module+" literal operative row",eq(r.complete_member_record,m)&&eq(r,L.accepted_members[i])&&L.original_order[i]===r.module);
q(r.module+" selectors",r.provider_selector==="/module_members/"+oi&&r.original_record_selector==="/provider_nodes/"+oi+"/original_record"&&r.route.original_owner_index===oi);
for(const k of ["source","object"])q(r.module+" "+k,eq(r[k],m[k])&&eq(r[k],r.route[k+"_member"])&&eq(id(r[k]),id(J.current_file_index.files[r[k].member])));}
q("157 originals",J.routes.rows.length===157&&L.original_order.length===157&&J.routes.counts.source_object_members===314);
q("four accepted restore-only",J.scheduler.accepted_modules.every(m=>L.original_order.includes(m)&&!names.includes(m))&&eq(J.scheduler.accepted_modules,O.accepted_members.map(m=>m.module)));
for(const a of J.dispatch.completed_acceptances)q(a.module+" original receipt",eq(JSON.parse(raw(a.acceptance)),O.original_acceptances[a.module].complete_record)&&a.selected_for_current_restoration);
for(const s of J.dispatch.preceding_zero_invocation_skips)q(s.module+" zero invocation",eq(s.old_target,M.targets.find(t=>t.module===s.module))&&JSON.parse(raw(s.skip.pin)).proof_stage_invocations===0);
})(I,U,checks);
(function currentC434InverseGraphChecks(I,U,Q){
const J=I.json,P=I.pins,R=I.raw_by_blob,C=J.context,L=J.plan,q=(name,pass)=>Q.push({name,pass:!!pass}),raw=p=>R[p.blob],eq=U.eq;
function inv(label,before,after,edits){let f=before;for(const [i,e]of edits.entries()){q(label+" forward"+i,f.slice(e.start,e.start+e.before.length)===e.before);f=f.slice(0,e.start)+e.after+f.slice(e.start+e.before.length);}q(label+" whole forward",f===after);let b=after;for(const [i,e]of edits.slice().reverse().entries()){q(label+" reverse"+i,b.slice(e.start,e.start+e.after.length)===e.after);b=b.slice(0,e.start)+e.before+b.slice(e.start+e.after.length);}q(label+" whole reverse",b===before);}
for(const k of ["runner","publisher"]){const x=J.controller_inverse[k];q(k+" complete bodies",x.previous_raw===raw(P["prior_"+k])&&x.current_raw===raw(P[k]));inv(k,x.previous_raw,x.current_raw,x.edits);}
for(const k of ["helper","workflow"]){const x=J[k+"_inverse"];q(k+" complete bodies",x.previous_raw===raw(P["prior_"+k])&&x.current_raw===raw(P[k]));inv(k,x.previous_raw,x.current_raw,x.edits);}
for(const c of J.core_rebind.changes)inv("core "+c.key,raw(c.previous),raw(c.current),[c.edit]);
const nodes=new Map(C.nodes.map(n=>[n.module,n])),seen=new Set(),active=new Set(),order=[],bad=[];
function visit(m){if(seen.has(m))return;if(active.has(m)){bad.push(m);return;}active.add(m);for(const d of nodes.get(m).imports)if(nodes.has(d))visit(d);else if(!["Lean","Std","Init"].includes(d.split(".")[0]))bad.push(d);active.delete(m);seen.add(m);order.push(m);}
J.manifest.targets.forEach(t=>visit(t.module));
q("independent minimal162",!bad.length&&seen.size===162&&eq(order,C.topological_order));
const edges=C.nodes.flatMap(n=>n.imports.filter(m=>nodes.has(m)).map(m=>[n.module,m])),std=C.nodes.flatMap(n=>n.imports.filter(m=>!nodes.has(m)).map(m=>[n.module,m]));
q("all257 project edges",edges.length===257&&eq(edges,C.project_edges)&&eq(edges,L.minimal_target_closure.edges));
q("all22 standard imports",std.length===22&&eq(std,C.standard_import_edges)&&eq(std,L.minimal_target_closure.standard_edges));
q("current source plan scope",eq(J.source_plan.scope,{nodes:162,originals:157,pending:5,project_edges:257,standard_import_edges:22,theorem_endpoints:11,full_explicit_inputs:80,predicate_checks:10}));
for(const key of ["source_plan","source_context","source_catalog","source_restoration_map","restoration_routes"])q("owning control "+key,eq(J.manifest[key],L[key])&&eq(J.manifest[key],J.dispatch[key]));
q("original global authority",eq(P.owner,J.routes.authority_projection)&&eq(P.owner,J.bindings.authority_projection)&&eq(P.owner,J.restoration_map.original203_authority)&&eq(P.owner,C.current_original203_authority));
q("original trace counts",eq(J.routes.counts,{originals:157,source_object_members:314,archive_originals:157,historical_originals:0,historical_trace_null:130,historical_trace_absent:27,source_node_trace_null:20,source_node_trace_absent:137}));
q("single current archive",eq(J.routes.archives,[J.owner.archive])&&eq(J.routes.archives,L.original_archives)&&eq(J.routes.archives,J.bindings.archives));
q("historical13 preserved",eq(J.routes.historical13_qualifications_and_routes_literal,J.owner.historical13_routes_literal));
})(I,U,checks);
(function currentC434WorkflowTreeChecks(I,U,Q){
const J=I.json,P=I.pins,R=I.raw_by_blob,M=J.manifest,S=J.sparse,O=J.owner,raw=p=>R[p.blob],eq=U.eq,q=(name,pass)=>Q.push({name,pass:!!pass});
const wr=raw(P.workflow),rr=raw(P.runner),pp=raw(P.publisher),packet=P.helper.path.slice(0,P.helper.path.lastIndexOf("/"));
const ast=wr.match(/for name in \((.*?)\):/g).find(s=>s.includes("run_gate.py")),astNames=[...ast.matchAll(/"([^"]+)"/g)].map(m=>m[1]);
q("exact AST current helper files",eq(astNames,["run_gate.py","persist.py","restore_original157.py","check_sparse_inventory.py"])&&astNames.every(n=>M.files.some(p=>p.path===packet+"/"+n)));
q("publisher current schema/evidence",pp.includes('manifest["schema"]=="'+M.schema+'"')&&pp.includes('PREFIX="'+M.evidence_prefix+'"'));
q("initial current plan/target/schema",rr.includes('len(PLAN["targets"])==len(MANIFEST["targets"])==5')&&rr.includes('a["full_explicit_inputs"]==b["full_explicit_inputs"]')&&rr.includes("preflight();restore_original157()"));
q("literal verification leaves/caps/runtime",eq(M.function_reuse,J.prior_manifest.function_reuse)&&eq(M.limits,J.prior_manifest.limits)&&eq(M.runtime,J.prior_manifest.runtime));
q("literal sparse guard",raw(P.guard)===raw(P.prior_guard));
q("workflow current manifest",wr.includes("P196_EXPECTED_MANIFEST_SHA256: "+P.manifest.sha256));
q("145 exact acceptance inventory",S.acceptance_files.length===145&&eq(S.acceptance_files,J.acceptance_basis.acceptance_files)&&J.acceptance_basis.complete_recursive_tree&&!J.acceptance_basis.truncated);
for(const p of J.prior_acceptance_basis.acceptance_files)q("retained acceptance "+p.path,S.acceptance_files.some(a=>a.path===p.path&&a.blob===p.blob&&a.bytes===p.bytes));
q("all four new acceptance files visible",O.accepted_members.every(m=>S.acceptance_files.some(p=>p.path===m.acceptance.path&&p.blob===m.acceptance.blob&&p.bytes===m.acceptance.bytes)));
const paths=[...new Set([...M.files.map(p=>p.path),...S.acceptance_files.map(p=>p.path),...S.archive_inputs.map(p=>p.path),...S.administrative_files.map(p=>p.path),P.manifest.path,P.workflow.path])].sort();
q("exact216 sparse union",paths.length===216&&eq(paths,S.checkout_paths)&&eq(S.runtime_paths,M.files.map(p=>p.path).sort()));
const prefix="          sparse-checkout: |\n",block=wr.slice(wr.indexOf(prefix)+prefix.length,wr.indexOf("          sparse-checkout-cone-mode: false"));
q("whole sparse workflow list",eq(block.trimEnd().split("\n").map(s=>s.trim().slice(1)),paths));
q("exact11 original archive parts",S.archive_inputs.length===11&&S.archive_inputs.every(p=>O.archive.parts.some(a=>a.path===p.path&&a.blob===p.blob&&a.bytes===p.bytes)));
const triggers=wr.slice(wr.indexOf("    paths:\n"),wr.indexOf("permissions:\n")).split("\n").filter(s=>s.includes("      - '")).map(s=>s.split("'")[1]);
q("five exact source/audit triggers",eq(triggers,[packet+"/**",...M.targets.flatMap(t=>[t.source.path,t.audit.path]),P.workflow.path]));
const tr=J.tree_readback;q("actual23ADD1MOD",eq(tr.actual_diff.counts,{ADD:23,MOD:1,DEL:0})&&tr.actual_diff.changes.find(c=>c.kind==="MOD").path===P.workflow.path);
for(const p of tr.expected_pins){const e=tr.path_readbacks[p.path];q("actual tree "+p.path,e&&e.sha===p.blob&&e.size===p.bytes&&e.type==="blob"&&e.mode==="100644");}
q("exact parent",tr.parent.commit==="d980b8f04be727f033d18c5bdccab8ab209088c0");
q("no executable historical parent assertion",![wr,rr,pp,raw(P.guard)].some(s=>s.includes("HEAD^"))&&!rr.includes('MANIFEST["publication_parent"]')&&!rr.includes('MANIFEST["expected_preceding_workflow"]'));
})(I,U,checks);
const failures=checks.filter(x=>!x.pass);return {schema:"P196_C434_CURRENT_METADATA_AUTHOR_RESULT_V1",status:failures.length?"FAILED":"PASS",counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length},checks,failures,scope:I.json.manifest.scope,native_actions:0,proof_actions:0,qualification:"New current metadata checks only; prior source/controller/recovery programs were not executed."};
}
