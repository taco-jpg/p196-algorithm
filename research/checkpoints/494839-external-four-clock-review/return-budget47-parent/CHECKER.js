function checkRootFour47ParentOverlay(I,R,inverses,authorReport,H) {
 const checks=[],findings=[],ck=(label,pass)=>{checks.push({label,pass:!!pass});if(!pass)findings.push({label});},eq=H.equal,clone=x=>JSON.parse(JSON.stringify(x));
 const module="P196.OriginalMotifScalarBoundaryReturnBudget",oldC=JSON.parse(I.contracts.raw),oldL=JSON.parse(I.closure.raw),oldAPI=JSON.parse(I.API.raw),parentAPI=JSON.parse(I.parent_API.raw);
 ck("author122_exact_closed",authorReport.comparisons===122&&authorReport.findings.length===0);
 for(const [kind,oldDoc,newDoc,oldWrap]of [["contracts",oldC,R.contracts,I.contracts],["closure",oldL,R.closure,I.closure]]) {
  const inv=inverses[kind];ck(kind+".before_pin",eq(inv.before.pin,oldWrap.pin));
  ck(kind+".before_raw",inv.before.raw===oldWrap.raw);ck(kind+".after_raw",inv.after.raw===JSON.stringify(newDoc,null,2)+"\n");
  ck(kind+".before_identity",eq(H.textPin(inv.before.raw),inv.before.pin));ck(kind+".after_identity",eq(H.textPin(inv.after.raw),inv.after.pin));
  ck(kind+".forward_whole",eq(JSON.parse(inv.after.raw),newDoc));ck(kind+".reverse_whole",eq(JSON.parse(inv.before.raw),oldDoc));
 }
 const C=clone(R.contracts),L=clone(R.closure);
 const oldContracts=oldC.contracts.filter(r=>r.module===module),newContracts=R.contracts.contracts.filter(r=>r.module===module);
 ck("single_used_contract",oldContracts.length===1&&newContracts.length===1);
 ck("sole_used_header_literal",oldContracts[0].full_header===newContracts[0].full_header);
 ck("sole_used_body_literal",oldContracts[0].full_declaration===newContracts[0].full_declaration);
 C.contracts=C.contracts.map((r,i)=>r.module===module?oldC.contracts[i]:r);
 C.whole_sources=C.whole_sources.map((r,i)=>r.module===module?oldC.whole_sources[i]:r);
 ck("whole_contract_document_inverse_outside_exact_parent",eq(C,oldC));
 L.nodes=L.nodes.map((r,i)=>r.module===module?oldL.nodes[i]:r);
 L.edges=L.edges.map((e,i)=>e.to===module?oldL.edges[i]:e);
 L.reviewed_pending_parents=L.reviewed_pending_parents.map((p,i)=>p.module===module?oldL.reviewed_pending_parents[i]:p);
 ck("whole_closure_inverse_outside_exact_parent",eq(L,oldL));
 const p=R.binding.after_parent,b=R.binding.before_parent;
 ck("failed_old_source_explicit",b.source.git_blob==="b032298803ab699689d6ec3a17e48e74a085523a");
 ck("fresh_exact_source",p.source.git_blob==="b747622cb3665b8774b4a0dfc85523dd53f290bb"&&eq(p.source,parentAPI.subject.source));
 ck("fresh_API",p.API.git_blob==="83a810a06165dd70350e27ddfc0866a637ec4e4d"&&eq(p.API,I.parent_API.pin));
 ck("fresh_closure",p.closure.git_blob==="453433f59a0f2032b17cd10b73b65cc95dd1de12"&&eq(p.closure,parentAPI.dependency_closure));
 ck("pending_parent_honest",p.peer===null&&p.native_qualification===false&&p.status==="CURRENT_MEASURED_REPAIR_PEER_PENDING");
 ck("pending_233_honest",R.binding.status==="PENDING_ACTUAL233_QUALIFICATION_JOIN");
 ck("all_full_types_literal",eq(R.binding.full_public_types,oldAPI.public_types));
 ck("subject_source_frozen",eq(R.binding.frozen_subject.source,I.source.pin)&&I.source.pin.git_blob==="7f4096f3195edb54d6b6d57b341378519e778828");
 ck("subject_driver_frozen",eq(R.binding.frozen_subject.driver,I.driver.pin)&&I.driver.pin.git_blob==="c16ed6e74ca995c74a767d58c6432463966ab171");
 ck("subject_API_frozen",eq(R.binding.frozen_subject.API,I.API.pin)&&I.API.pin.git_blob==="c53755db169bbb0284d44d175d04148eb4f22725");
 ck("full_root_peer_retained",R.binding.frozen_subject.full_peer.git_blob==="88c1d8193639d783553ce36d433c32e326bef53e");
 ck("source_driver_API_not_rewritten",!R.binding.source_changed&&!R.binding.driver_changed&&!R.binding.API_changed);
 ck("no_math_or_native_reexecution",R.binding.theorem_reproofs===0&&R.binding.graph_evaluations===0&&R.binding.native_invocations===0);
 return {schema:"P196_ROOT_FOURCLOCK_PARENT_OVERLAY_PEER_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_NARROW_STATIC_OVERLAY_REVIEW",author_reproduced:122,independent:checks.length,comparisons:122+checks.length,checks,findings,scope:"Complete original subject and API stay frozen. Exact effective contracts/closure admit only the one measured parent substitution; new parent peer and actual233 join remain explicit obligations.",execution:{source:0,driver:0,graph:0,native:0,original_endpoint:0}};
}