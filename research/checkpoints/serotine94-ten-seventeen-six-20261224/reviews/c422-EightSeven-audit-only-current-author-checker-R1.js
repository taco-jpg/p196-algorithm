function validateEightSevenAuditOnlyCurrent(I,U){
const checks=[];function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
const byPath=new Map(),byBlob=new Map();
for(const f of I.files){check("whole current input "+f.pin.path,U.git(f.raw)===f.pin.blob&&U.bytes(f.raw)===f.pin.bytes&&U.sha256(f.raw)===f.pin.sha256);check("unique input path "+f.pin.path,!byPath.has(f.pin.path));byPath.set(f.pin.path,f);byBlob.set(f.pin.blob,f);}
function box(p){const f=byPath.get(p.path)||byBlob.get(p.blob);check("selected exact body "+p.blob,!!f&&U.git(f.raw)===p.blob&&U.bytes(f.raw)===p.bytes&&U.sha256(f.raw)===p.sha256);return f;}
function json(p){return JSON.parse(box(p).raw);}
const root="research/checkpoints/serotine94-ten-seventeen-six-20261224/",gate=root+"gate-c422-EightSeven-audit-only/";
const manifestBox=byPath.get(gate+"gate_manifest.json"),M=JSON.parse(manifestBox.raw),P=json(M.input_plan),C=json(P.source_context),owner=json(P.provider_projection),Q=json(P.stage_qualified_projection),index=json(P.original_file_index),scheduler=json(P.original_scheduler),peer=json(P.audit_peer),auditInverse=json(P.audit_inverse),author=json(P.audit_author),registry=json(M.target_registry);
const module="P196.Direct196Nongrowth.COneNineEightSixFourteenSeven";
const endpoints=["Direct196Nongrowth.COneNineEightSixFourteenSeven.actual_eight_six_fourteen_seven_small_fifth_impossible","Direct196Nongrowth.COneNineEightSixFourteenSeven.actual_eight_six_fourteen_seven_fifth_lower"];
const scope={target_modules:1,theorem_endpoints:2,full_explicit_inputs:14,project_providers:133,new_audit_invocations:1,source_compilations:0,official_replay_invocations:0};
check("selected manifest and plan schemas",M.schema==="P196_C422_EIGHTSEVEN_AUDIT_ONLY_V1"&&P.schema==="P196_C422_EIGHTSEVEN_CROSS_RUN_PLAN_V1");
check("audit-only scope",U.eq(M.scope,scope)&&M.verification_scope==="AUDIT_ONLY_CROSS_RUN_COMPLETION");
check("one exact source and distinct audit",P.module===module&&P.source.blob==="dc7f57cd726c29a826b8041199e6a7469860feda"&&P.audit.blob==="8af88765fa79a425e88f49955ce75efdaa45b3f5"&&P.original_failed_audit.blob==="a56f7fd366a91a990ea90d67ef2d9ce5c525f82c");
check("no compile or replay selected",P.source_compilations===0&&P.official_replay_invocations===0&&P.new_audit_invocations===1&&M.execution_budget.maximum_native_proof_actions===1);
check("full8/6 two endpoints",P.full_explicit_inputs===14&&U.eq(P.endpoints,endpoints)&&U.eq(Q.endpoints,endpoints)&&Q.full_explicit_inputs===14);
check("exact original stage-qualified object",U.eq(M.original_stage_qualified_object,P.object)&&U.eq(Q.object,P.object)&&P.object.blob==="58d51f1b9dffd05b75e2d8e9a18cd166c25bb187"&&P.object.bytes===711048&&P.object.sha256==="074431ab2a29b4c41771ab420a0105b963f3ce8f905144dad68d00c83b7c0103");
check("original same source run identity",P.original_source_commit==="3a85433432b0ad7d24180cc6559ba39b16bbe3a4"&&P.original_evidence_commit==="0962b8a9e99620cdd248d83422e857375c2e04ea"&&P.original_run_id==="52863938636"&&P.original_attempt==="1");
check("exact original155 qualification",owner.module_members.length===155&&owner.historical_original147_nodes.length===147&&owner.accepted_members.length===8);
check("literal archive equality",U.eq(C.archive,owner.archive)&&U.eq(C.archive,P.archive));
check("current archive exact whole metadata",P.archive.bytes===43591484&&P.archive.sha256==="cbeca8ab039c1a6bffa172ababfaa1be672546a39b6c1996fb60be84aabcd13c"&&P.archive.parts.length===11);
check("archive original source and run",P.archive.source_commit===P.original_source_commit&&P.archive.evidence_commit===P.original_evidence_commit&&P.archive.run_id===P.original_run_id&&P.archive.attempt===P.original_attempt);
let offset=0;for(let i=0;i<P.archive.parts.length;i++){const p=P.archive.parts[i];check("exact part metadata "+i,U.eq(p,I.part_metadata_only[i])&&p.index===i&&p.offset===offset&&p.bytes>0&&p.bytes<=4194304);offset+=p.bytes;}check("complete11part byte total",offset===43591484);
const descriptor=json(P.archive.parts_manifest);check("original descriptor identity joins",descriptor.bytes===P.archive.bytes&&descriptor.sha256===P.archive.sha256&&U.eq(descriptor.parts.map(p=>({path:p.path,blob:p.blob_sha,bytes:p.bytes,sha256:p.sha256,index:p.index,offset:p.offset})),P.archive.parts));
check("minimal context scope",U.eq(C.counts,{project_nodes:134,original_providers:133,stage_qualified_targets:1,project_edges:208,selected_source_object_members:268})&&C.schema==="P196_C422_EIGHTSEVEN_AUDIT_ONLY_EXACT134_CONTEXT_V1");
check("context authority pins",U.eq(C.original_projection,P.provider_projection)&&U.eq(C.stage_qualified_projection,P.stage_qualified_projection));
check("literal provider order",U.eq(C.original_order,P.project_provider_modules)&&C.original_order.length===133&&new Set(C.original_order).size===133);
check("exact133 rows nodes selectors",C.original_rows.length===133&&C.original_nodes.length===133&&C.original_selectors.length===133);
const edges=[],standard=[],seen=new Set(),members=new Set();let oldNodes=0,newNodes=0;
for(let i=0;i<C.original_order.length;i++){
 const m=C.original_order[i],r=C.original_rows[i],n=C.original_nodes[i],s=C.original_selectors[i];
 check("same ordered module "+m,r.module===m&&n.module===m&&s.module===m);
 check("literal original archive member record "+m,U.eq(r,owner.module_members[s.projection_member_index]));
 check("explicit literal node selector "+m,["historical_original147_nodes","accepted_members"].includes(s.node_collection)&&U.eq(n,owner[s.node_collection][s.node_index]));
 if(s.node_collection==="historical_original147_nodes")oldNodes++;else{newNodes++;check("only newly accepted C0 provider",m==="P196.Direct196Nongrowth.COneNineHighEightCZeroExclusion");}
 check("literal import list "+m,U.eq(n.imports,owner.imports[m]));
 check("historical trace qualification preserved "+m,(!Object.hasOwn(r,"trace")||r.trace===null)&&(!Object.hasOwn(n,"trace")||n.trace===null));
 for(const[k,folder,suffix]of[["source","sources",".lean"],["object","objects",".olean"]]){
  const p=r[k],member="target-work/"+folder+"/"+m.replaceAll(".","/")+suffix,a=index.files[member];
  check("same original archive member "+m+" "+k,p.archive_id===P.archive.id&&p.member===member&&!members.has(member));members.add(member);
  check("literal provider identity "+m+" "+k,["blob","bytes","sha256"].every(f=>p[f]===n[k][f]&&p[f]===a?.[f]));
 }
 for(const d of n.imports){if(d.startsWith("P196.")){check("earlier original dependency "+m+" "+d,seen.has(d));edges.push([m,d]);}else{check("standard import "+m,["Lean","Std"].includes(d));standard.push([m,d]);}}
 seen.add(m);
}
check("132 old literal and one new original",oldNodes===132&&newNodes===1);
const target=C.target_source_node_literal;
check("target pending literal source record",target.module===module&&U.eq(target.source,P.source)&&U.eq(target.audit,P.original_failed_audit)&&target.object===null);
check("target whole source and audit",target.complete_source_raw===box(P.source).raw&&target.complete_audit_raw===box(P.original_failed_audit).raw&&target.complete_source_raw===Q.source_raw);
check("target exact imports",U.eq(P.imports,["Lean","P196.Direct196Nongrowth.COneNineHighEightCZeroExclusion"])&&U.eq(target.imports,P.imports));
for(const d of target.imports){if(d.startsWith("P196.")){check("target original dependency present",seen.has(d));edges.push([module,d]);}else standard.push([module,d]);}
check("exact208 project edges",edges.length===208&&U.eq(edges,C.project_edges));
check("literal standard edges",U.eq(standard,C.standard_import_edges));
check("topological134",U.eq(C.topological_order,[...C.original_order,module]));
const nodes=new Map([...C.original_nodes,target].map(n=>[n.module,n])),reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const d of nodes.get(m).imports)if(d.startsWith("P196."))visit(d);}visit(module);
check("exact minimal134 closure",reached.size===134&&[...reached].every(m=>nodes.has(m)));
check("target excluded from accepted155 pool",!owner.module_members.some(r=>r.module===module));
for(const r of[index,scheduler])check("original recorded source and attempt",r.source_commit===P.original_source_commit&&r.run_id===P.original_run_id&&r.attempt===P.original_attempt);
const state=scheduler.target_states.find(s=>s.module===module);
check("original failed state exact",scheduler.global_integrity_confirmed===true&&U.eq(state,Q.original_state)&&state.status==="FAILED"&&state.complete_acceptance_available_for_import===false&&state.quarantine_status==="COMPLETE");
check("one quarantined target object",state.quarantined_outputs.length===1&&state.quarantined_outputs[0].quarantined_path===P.object.member&&state.quarantined_outputs[0].eligible_for_import===false&&state.quarantined_outputs[0].bytes===P.object.bytes&&state.quarantined_outputs[0].sha256===P.object.sha256);
check("actual quarantined indexed Git/bytes/SHA",["blob","bytes","sha256"].every(k=>P.object[k]===index.files[P.object.member][k]));
check("actual source indexed Git/bytes/SHA",["blob","bytes","sha256"].every(k=>P.source[k]===index.files[P.source_member][k]));
check("stage qualification not acceptance",Q.acceptance===null&&Q.post_replay_same_object_check_reached===true&&Q.final_original_post_audit_check_reached===false);
for(const prefix of["compile-","official-replay-","imported-type-audit-"]){
 const p=P.original_stage_receipts[prefix],r=json(p.receipt),log=box(p.log).raw,original=Q.original_stage_receipts[prefix];
 check("literal original stage "+prefix,U.eq(r,original.record)&&U.eq(p.receipt,original.receipt)&&U.eq(p.log,original.log));
 check("actual original stage result "+prefix,r.status===(prefix==="imported-type-audit-"?"failed":"passed")&&r.returncode===(prefix==="imported-type-audit-"?1:0)&&!r.timeout);
 check("actual original log identity "+prefix,r.log_bytes===U.bytes(log)&&r.log_sha256===U.sha256(log));
 check("original action caps "+prefix,r.wall_seconds_limit===1200&&r.address_space_bytes===8589934592&&r.stack_bytes===67108864&&U.eq(r.cpu_affinity,[0]));
 if(prefix!=="official-replay-")check("original strict flags "+prefix,["-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"].every(f=>r.command.includes(f)));else check("original checker target",r.command.at(-1)===module);
}
const post=json(P.original_import_postcheck);check("original147 postcheck",post.status==="passed"&&post.selected_original_count===147&&post.accepted_dependency_rebuilds===0&&post.accepted_dependency_replays===0);
const checker=json(P.original_checker_identity);check("original official checker",checker.source_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f"&&checker.toolchain==="leanprover/lean4:v4.19.0"&&checker.executable_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
check("literal audit author source and subject",U.eq(author.selected_source,P.source)&&U.eq(author.selected_audit,P.audit)&&author.source_changed===false&&author.public_type_or_argument_changed===false);
check("distinct Root38 peer bound",peer.status==="BOUNDED_SOURCE_PEER_PASSED_NATIVE_NOT_RUN"&&peer.subjects.eight_repair===P.audit_author.blob&&peer.check_count===38&&peer.findings.length===0&&peer.checks.every(c=>c.pass));
check("complete audit inverse inputs",auditInverse.full_source_raw===box(P.source).raw&&auditInverse.original_audit_raw===box(P.original_failed_audit).raw&&auditInverse.selected_audit_raw===box(P.audit).raw&&U.eq(auditInverse.source,P.source));
let audit=auditInverse.original_audit_raw;for(const e of auditInverse.edits){check("audit exact original span "+e.offset,audit.slice(e.offset,e.offset+e.before.length)===e.before);audit=audit.slice(0,e.offset)+e.after+audit.slice(e.offset+e.before.length);}check("whole corrected audit",audit===box(P.audit).raw&&auditInverse.edits.length===2);
for(const e of auditInverse.edits.slice().reverse()){check("audit inverse span "+e.offset,audit.slice(e.offset,e.offset+e.after.length)===e.after);audit=audit.slice(0,e.offset)+e.before+audit.slice(e.offset+e.after.length);}check("whole original audit inverse",audit===box(P.original_failed_audit).raw);
const auditRaw=box(P.audit).raw;
check("full two imported examples",Array.from(auditRaw.matchAll(/^example\b/gm)).length===2);
check("exact two axiom queries",U.eq(Array.from(auditRaw.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),endpoints));
check("registry literal selected target",registry.targets.length===1&&registry.targets[0].module===module&&U.eq(registry.targets[0].restored_object,P.object)&&U.eq(registry.targets[0].source,P.source)&&U.eq(registry.targets[0].imported_audit,P.audit)&&U.eq(registry.targets[0].endpoints,endpoints)&&registry.targets[0].full_explicit_inputs===14&&registry.project_provider_count===133);
const inverse=json(M.selected_control_inverse);
for(const kind of["runner","publisher"]){
 const s=inverse[kind];check(kind+" full prior hash",U.git(s.prior_raw)===s.prior.blob&&U.bytes(s.prior_raw)===s.prior.bytes&&U.sha256(s.prior_raw)===s.prior.sha256);check(kind+" full selected hash",s.selected_raw===box(s.selected).raw);
 let text=s.prior_raw;for(const e of s.edits){check(kind+" forward "+e.label,text.slice(e.offset,e.offset+e.before.length)===e.before);text=text.slice(0,e.offset)+e.after+text.slice(e.offset+e.before.length);}check(kind+" whole forward",text===s.selected_raw);
 for(const e of s.edits.slice().reverse()){check(kind+" inverse "+e.label,text.slice(e.offset,e.offset+e.after.length)===e.after);text=text.slice(0,e.offset)+e.before+text.slice(e.offset+e.after.length);}check(kind+" whole prior restored",text===s.prior_raw);
}
const runner=inverse.runner.selected_raw,publisher=inverse.publisher.selected_raw,workflow=byPath.get(".github/workflows/serotine94-c382-future-sixth.yml").raw;
check("runner exact schema join",runner.includes('assert MANIFEST["schema"]=='+JSON.stringify(M.schema)));
check("publisher exact schema join",publisher.includes('manifest["schema"]=='+JSON.stringify(M.schema)));
check("publisher evidence destination",publisher.includes('PREFIX='+JSON.stringify(M.evidence_prefix)));
check("one audit-only run call",Array.from(runner.matchAll(/log=run\("imported-type-audit-"/g)).length===1&&!runner.includes('run("compile-')&&!runner.includes('run("official-replay-'));
check("only audit-only command entrypoints",runner.includes('sys.argv[1] in {"preflight","restore","audit","collect"}'));
check("only frozen run and axioms loaded",runner.includes('for name in ("run","audit_axioms"):')&&!runner.includes('for name in ("run","audit_axioms","official_checker","verify"):'));
check("exact native limits",M.limits.seconds_per_action===1200&&M.limits.address_space_bytes===8589934592&&M.limits.stack_bytes===67108864&&M.limits.threads===1);
check("same permitted finite branch",M.finite_branch==="ci/serotine94-c382-future-sixth-native"&&workflow.includes("    branches: ["+M.finite_branch+"]"));
check("workflow exact manifest hash",workflow.includes("P196_EXPECTED_MANIFEST_SHA256: "+manifestBox.pin.sha256));
check("workflow audit-only entry",workflow.includes('run_gate.py" audit')&&!workflow.includes('run_gate.py" verify')&&!workflow.includes('run_gate.py" official_checker'));
check("workflow actual full14 result",workflow.includes('acceptance["endpoint_count"]==2 and acceptance["full_explicit_inputs"]==14'));
check("workflow same original object result",workflow.includes('acceptance["new_audit_invocations"]==1 and acceptance["same_original_object_preserved"] is True'));
const triggerBlock=workflow.split("    paths:\n")[1].split("\npermissions:")[0];
const triggers=Array.from(triggerBlock.matchAll(/^      - '([^']+)'$/gm),m=>m[1]);
check("exact selected four workflow triggers",U.eq(triggers,[gate+"**",P.source.path,P.audit.path,".github/workflows/serotine94-c382-future-sixth.yml"]));
const workflowInverse=JSON.parse(byPath.get(gate+"workflow-whole-inverse.json").raw);
check("whole selected workflow bound",workflowInverse.selected.raw===workflow&&U.git(workflow)===workflowInverse.selected.pin.blob);
check("literal unactivated workflow preserved",U.git(workflowInverse.previous_unactivated_candidate.raw)===workflowInverse.previous_unactivated_candidate.pin.blob);
let wf=workflowInverse.audit_only_basis.raw;
for(const e of workflowInverse.basis_sequential_edits){check("workflow whole forward "+e.label,wf.slice(e.offset,e.offset+e.before.length)===e.before);wf=wf.slice(0,e.offset)+e.after+wf.slice(e.offset+e.before.length);}
check("workflow whole basis forward",wf===workflow);
for(const e of workflowInverse.basis_sequential_edits.slice().reverse()){check("workflow whole inverse "+e.label,wf.slice(e.offset,e.offset+e.after.length)===e.after);wf=wf.slice(0,e.offset)+e.before+wf.slice(e.offset+e.after.length);}
check("workflow whole basis restored",wf===workflowInverse.audit_only_basis.raw);
check("exact actual previous whole workflow inverse",workflowInverse.actual_previous_forward_inverse.offset===0&&workflowInverse.actual_previous_forward_inverse.before===workflowInverse.actual_previous.raw&&workflowInverse.actual_previous_forward_inverse.after===workflow);
const correction=workflowInverse.current_correction.edits;
check("one stale source trigger correction",correction.length===1&&correction[0].before==="sources/c413-COneNineThirteenSeventeenZeroExclusion-explicit-contradiction-width-R1.lean.txt"&&correction[0].after==="sources/c410-COneNineEightSixFourteenSeven.lean.txt");
const transportPeer=JSON.parse(byPath.get(root+"reviews/c422-EightSeven-audit-only-transport-boundary-physical3190-complete.json").raw);
check("external BP3190 transport receipt bound",transportPeer.status==="BOUNDED_STATIC_TRANSPORT_CALLER_PASS_NATIVE_NOT_RUN"&&transportPeer.complete_result.check_count===3190&&transportPeer.complete_result.failed.length===0&&transportPeer.findings.length===0&&transportPeer.selected_inputs.runner.blob===inverse.runner.selected.blob);
check("all44 manifest files unique",M.files.length===44&&new Set(M.files.map(p=>p.path)).size===44);
for(const p of M.files){const part=P.archive.parts.find(q=>q.path===p.path);if(part)check("exact payload metadata "+p.path,U.eq(part,p));else box(p);}
check("prepared tree actual15 additions one workflow modification",I.prepared.diff.counts.ADD===15&&I.prepared.diff.counts.MOD===1&&I.prepared.diff.counts.DEL===0&&I.prepared.diff.changes.filter(c=>c.kind==="MOD").every(c=>c.path===".github/workflows/serotine94-c382-future-sixth.yml"));
check("all47 actual prepared paths",I.prepared.count===47&&I.prepared.checks.every(c=>c.pass&&c.actual.sha===c.expected.blob&&c.actual.size===c.expected.bytes));
return{schema:"R94_C422_EIGHTSEVEN_CURRENT_AUTHOR_METADATA_RESULT_R1",status:"PASS_CURRENT_METADATA_NATIVE_NOT_RUN",checks,count:checks.length,scope,context_counts:C.counts,original133_provider_rows_literal:true,quarantined_object:P.object,source_compilations:0,official_replay_invocations:0,current_audit_invocations:0,python_ast_or_codec_invocations:0,payload_acquisitions:0,old_validator_or_proof_reexecution:0,ref_mutations:0,qualification:"New current metadata/control checks only. Python AST/selftests and the one repaired imported Lean audit remain actual CI obligations. Historical source and original stage authorities are reused without reexecution."};
}