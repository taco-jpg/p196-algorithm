(function verifyPostLatePreparation(B,H,G){
const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
const ck=(name,pass)=>checks.push({name,pass:!!pass});
const F=B.files,C=B.controls,O=C.outer.value,P=C.proofplan.value,D=C.descriptor.value,A=C.control_api.value;
const order=["P196.NeutralNineCap.EightBulkPostSevenPrefixRestrictions","P196.NeutralNineCap.EightBulkFifteenPrefixExclusion"];
const sourceIds=["b18db9fe7a60d84ec401377757ac5625a4758b99","983f1c5b55cd6fc4ba1a695eba1711f5db886d92"];
ck("fixed selected parent",B.handoff.selected_candidate.sole_parent==="d9a4c95d2f69ea0bb2f846fa3430ba0f1c22c494");
ck("actual executed baseline",B.packet.executed_baseline.commit==="8d179bdb1a6bafc63f926a0f25d8b027e798a494"&&B.packet.executed_baseline.run===52177884080&&B.packet.executed_baseline.job===161348171619&&B.packet.executed_baseline.conclusion==="success");
for(const r of B.readbacks)ck("full ordinary readback "+r.expected.git_blob,eq(r.expected,r.actual));
ck("all ordinary bodies",B.readbacks.length===97&&B.readbacks.reduce((s,x)=>s+x.actual.bytes,0)===13091250);
ck("source pair genuine already closed",F.pairgenuine.pin.git_blob==="0bfc91820c5d45b2f5f9798a5ee1963ac66f94d9"&&F.pairgenuine.value.failed===0&&F.pairgenuine.value.blockers.length===0);
ck("ordered targets and no accepted target",eq(P.target_order,order)&&eq(D.target_order,order)&&order.every(m=>!Object.hasOwn(F.actualmap.value,m)));
ck("actual one admitted input",F.admission.pin.git_blob==="2dbfb2e41099fc30194f13cd8d89a5f3a2307143"&&F.actualmap.pin.git_blob==="3cc46da283f1806ef380d1b7051f1c139d3e2cbf"&&Object.keys(F.actualmap.value).length===624);
ck("exact actual input bindings",O.accepted_input.modules_sha256===F.actualmap.pin.sha256&&O.accepted_input.intake_receipt_sha256===F.actualreceipt.pin.sha256&&O.accepted_input.source_plan_sha256===F.actualplan.pin.sha256&&eq(P.native_input,O.accepted_input));
for(const [m,r]of Object.entries(F.parentmap.value))ck("unchanged accepted parent "+m,eq(F.actualmap.value[m],r));
const foundation=F.admission.value.actual.added_module;
ck("only accepted Foundation added",Object.keys(F.parentmap.value).length===623&&eq(Object.keys(F.actualmap.value).filter(m=>!Object.hasOwn(F.parentmap.value,m)),[foundation])&&!order.includes(foundation));
ck("all exact102 dependencies",F.required.value.record_count===102&&Object.keys(F.required.value.records).length===102&&F.required.value.new_input_union_inferred===false);
for(const [m,r]of Object.entries(F.required.value.records))ck("complete required record "+m,eq(F.actualmap.value[m],r));
for(let z=0;z<2;z++){
const source=z?F.latesource:F.postsource,mod=order[z],target=P.modules[mod],desc=D.targets[z],review=F.pairgenuine.value.sources[z],api=F.pairAPI.value.targets[z];
ck("exact current source "+mod,source.pin.git_blob===sourceIds[z]&&target.sha256===source.pin.sha256&&target.bytes===source.pin.bytes&&eq(api.source,source.pin)&&eq(review.source,source.pin));
ck("exact public types "+mod,eq(api.public_types.map(x=>x.header),desc.intended_types.map(x=>x.source_header)));
ck("printed endpoints "+mod,target.endpoints.length===2&&eq(target.endpoints,review.endpoints)&&eq(target.endpoints,api.printed_endpoints)&&eq(target.imports,api.imports));
ck("no proof holes "+mod,!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(source.text));
ck("pending predecessor "+mod,eq(desc.pending_same_cohort,z?[order[0]]:[]));
const seen=new Set(),pending=new Set();function visit(m){if(order.includes(m)){ck("ordered same-cohort "+mod+" -> "+m,order.indexOf(m)<z);if(pending.has(m))return;pending.add(m);for(const x of P.modules[m].imports)if(x.startsWith("P196."))visit(x);return;}ck("accepted supplier "+mod+" -> "+m,Object.hasOwn(F.actualmap.value,m));if(seen.has(m))return;seen.add(m);for(const x of F.actualmap.value[m].imports)if(x.startsWith("P196."))visit(x);}
for(const x of target.imports)visit(x);
ck("full accepted closure "+mod,seen.size===102&&eq([...seen].sort(),Object.keys(F.required.value.records).sort())&&eq([...pending].sort(),desc.pending_same_cohort));
}
ck("exact single internal edge",eq(O.staging.same_cohort_imports,[{module:order[1],imports:[order[0]]}])&&O.staging.same_batch_predecessors_require_successful_strict_gates===true);
ck("unchanged proof budget",eq(P.limits,F.oldproofplan.value.limits)&&P.limits.cpu_affinity_count===1&&P.limits.threads===1&&P.limits.address_space_bytes===8589934592&&P.limits.proof_action_cpu_seconds===1200&&P.limits.proof_action_wall_seconds===1210);
ck("unchanged compiler checker",eq(P.runtime,F.oldproofplan.value.runtime)&&P.runtime.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&P.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
ck("unchanged source-only wrapper limits",eq(O.limits,F.oldouter.value.limits));
ck("operative exact restore and validator",O.helpers.delta_content.sha256===F.foundationrestore.pin.sha256&&F.foundationrestore.pin.git_blob==="6c2687255db826d7738b0284360124805c1c6b29"&&O.original_intake.controller_sha256===F.df79.pin.sha256&&P.intake_sha256===F.df79.pin.sha256&&P.required_result_intake.sha256===F.df79.pin.sha256);
ck("whole packed archive remains unavailable",B.packet.actual_input.whole_archive_blob_status==="UNCREATED_NEVER_FETCH"&&O.artifacts.delta.archive.bytes===277294302&&B.packet.actual_input.packed_parts===67);
ck("fresh output descriptors",Object.values(A.null_future).every(x=>x===null)&&["actual_source_commit","actual_source_tree","actual_source_plan","actual_bundle","actual_freeze","run","job"].every(k=>B.handoff.actual_future_outputs[k]===null)&&B.handoff.actual_future_outputs.accepted_targets===0);
const cur=A.full_function_sources.find(x=>x.role==="current_driver"),old=A.full_function_sources.find(x=>x.role==="executed_driver");
ck("full driver function count",cur.declarations.length===42&&old.declarations.length===42);
let sameBodies=0;
for(const d of cur.declarations){const b=old.declarations.find(x=>x.name===d.name);ck("unchanged signature "+d.name,!!b&&b.header===d.header);ck("exact current function "+d.name,C.driver.text.slice(d.start_utf16,d.end_utf16)===d.definition);if(b.definition===d.definition)sameBodies++;}
ck("31 complete functions unchanged",sameBodies===31);
const fn=n=>cur.declarations.find(x=>x.name===n).definition;
for(const n of ["resource_limits","command","first_attempt","exact_native_bundle","copy_file","scoped_endpoints","limited_source_command","source_maintenance"])ck("unchanged operative safeguard "+n,fn(n)===old.declarations.find(x=>x.name===n).definition);
ck("actual metadata zero proof calls",fn("accepted_metadata").includes('all(receipt[key] == 0 for key in ("compilers_invoked", "checkers_invoked", "graph_queries_invoked"))')&&fn("accepted_metadata").includes('receipt["parent_master_status"] == "failed"'));
ck("new destination guards",fn("prepare").includes("not os.path.lexists(destination)")&&fn("prepare").includes("not os.path.lexists(object_path)")&&fn("prepare").includes('== 31,'));
ck("frozen parent and actual bundle",fn("freeze").includes('tree == candidate_tree')&&fn("freeze").includes('["rev-parse", "HEAD^"]')&&fn("freeze").includes('"all_new_targets_uncompiled": True, "compiler_invocations": 0, "checker_invocations": 0'));
ck("two-level runner binding",C.workflow.text.includes(C.outer.pin.sha256)&&O.runner.sha256===C.driver.pin.sha256&&O.runner.bytes===C.driver.pin.bytes&&C.workflow.text.includes("hashlib.sha256(source.read_bytes()).hexdigest()==runner['sha256']"));
ck("single-attempt push-only workflow",C.workflow.text.includes("assert os.environ['GITHUB_RUN_ATTEMPT']=='1'")&&C.workflow.text.includes("assert os.environ['GITHUB_EVENT_NAME']=='push'")&&!C.workflow.text.includes("workflow_dispatch:")&&C.workflow.text.includes("cancel-in-progress: false"));
ck("failure archives retained",C.workflow.text.includes("id: fallback")&&C.workflow.text.includes("if: always() && steps.prepare.outcome != 'skipped' && steps.freeze.outcome != 'success'"));
ck("complete checkout selectors",C.checkout_manifest.value.path_count===124&&C.checkout_manifest.value.exact_paths.length===124&&new Set(C.checkout_manifest.value.exact_paths.map(x=>typeof x==="string"?x:x.path)).size===124);
ck("canonical candidate and sole parent",B.whole.status==="PASS"&&B.whole.candidate===B.handoff.selected_candidate.commit&&B.whole.tree===B.handoff.selected_candidate.tree&&B.whole.additions.length===93&&B.whole.reused.length===0&&B.whole.complete_nodes.length===28&&B.whole.overwrites===0&&B.whole.deletions===0);
ck("complete exact original graft",B.whole.entries.filter(x=>x.type==="tree").length===1&&B.whole.entries.find(x=>x.type==="tree").sha==="caace39b02de5b8fa9449d8e11598330036adda2");
ck("full detached author closure",B.closure.status==="PASS"&&B.closure.parent===B.handoff.selected_candidate.commit&&B.closure.additions.length===7&&B.closure.reused.length===0);
return {schema:"p196.e8.postseven-late.preparation-root-independent-checks.v1",status:checks.every(x=>x.pass)?"PASS_STATIC_CONTROL_ONLY":"BLOCKED",checks,check_count:checks.length,failed:checks.filter(x=>!x.pass),source_kernel_acceptance:false};
})

