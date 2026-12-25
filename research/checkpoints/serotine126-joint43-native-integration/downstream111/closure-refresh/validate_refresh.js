function validateRefresh(input) {
  const checks = [];
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const check = (name,ok) => { checks.push({name,pass:!!ok}); if (!ok) throw new Error(name); };
  const base = input.base, next = input.next, delta = input.delta;
  const forward = JSON.parse(JSON.stringify(base));
  check("six exact changed module records", delta.changes.length === 6);
  for (const patch of delta.changes) {
    const at = forward.records.findIndex(x => x.module === patch.module);
    check("record before " + patch.module, at >= 0 && eq(forward.records[at],patch.before));
    check("unchanged import edges " + patch.module, eq(patch.before.imports,patch.after.imports));
    forward.records[at] = patch.after;
  }
  for (const p of delta.top_level_changes) {
    check("top before " + p.key, Object.hasOwn(forward,p.key) === p.before_exists && (!p.before_exists || eq(forward[p.key],p.before)));
    forward[p.key] = p.after;
  }
  check("whole forward metadata equality", eq(forward,next));
  const inverse = JSON.parse(JSON.stringify(next));
  for (const p of [...delta.top_level_changes].reverse()) { if(p.before_exists) inverse[p.key]=p.before; else delete inverse[p.key]; }
  for (const p of [...delta.changes].reverse()) {
    const at = inverse.records.findIndex(x=>x.module===p.module);
    check("record after " + p.module, at>=0 && eq(inverse.records[at],p.after));
    inverse.records[at]=p.before;
  }
  check("whole inverse metadata equality",eq(inverse,base));
  check("all 49 modules ordered identically", eq(base.records.map(r=>r.module),next.records.map(r=>r.module)) && next.records.length===49);
  check("unique upstream modules",new Set(next.records.map(r=>r.module)).size===49);
  check("all 43 other records identical",base.records.filter(r=>!delta.changes.some(p=>p.module===r.module)).every(r=>eq(r,next.records.find(n=>n.module===r.module))));
  check("all 49 import lists identical",base.records.every(r=>eq(r.imports,next.records.find(n=>n.module===r.module).imports)));
  check("nine target descriptors identical",eq(input.reuse.targets,input.scope.targets)&&input.reuse.targets.length===9);
  check("nine target objects remain absent",input.reuse.targets.every(t=>t.compiled_object===null&&t.native_acceptance===false));
  check("source snapshot unchanged",input.reuse.source_snapshot_commit===input.scope.source_snapshot_commit);
  check("fixed 9/9/27/49/58 scope",eq(input.reuse.counts,{new_modules:9,new_endpoints:9,new_stages_if_ready:27,upstream_modules:49,full_project_modules:58}));
  check("no executable activation",input.reuse.controller===null&&input.reuse.workflow===null&&input.reuse.activation_base===null&&input.reuse.root_control_review===null&&!input.reuse.activation_allowed);
  check("26 restoration bindings",next.records.filter(r=>r.custody_bound).length===26);
  check("11 accepted awaiting complete custody",next.records.filter(r=>!r.custody_bound&&r.native_acceptance===true).length===11);
  check("12 without bound native acceptance",next.records.filter(r=>!r.custody_bound&&r.native_acceptance!==true).length===12);
  for (const d of input.acceptedDescriptors) {
    const r=next.records.find(r=>r.module===d.expected.module);
    check("accepted original descriptor " + r.module,r.native_acceptance===true&&r.custody_bound===true&&eq(r.object,d.object)&&eq(r.accepted_module_receipt,d.accepted_module)&&eq(r.original_stage_receipts,d.stage_receipts));
    check("original failed cohort retained " + r.module,d.original_cohort_status==="FAILED"&&r.original_cohort_status==="FAILED");
    check("author source identity retained " + r.module,r.last_source_candidate.commit===d.expected.source_origin_commit&&r.last_audit_candidate.commit===d.expected.audit_origin_commit);
    check("source/audit bytes retained " + r.module,r.last_source_candidate.sha256===d.expected.source.sha256&&r.last_audit_candidate.sha256===d.expected.audit.sha256);
  }
  const h=next.records.find(r=>r.module.endsWith(".OuterSevenFourThirdSupport")),p=input.partialDescriptor,o=input.head74Observation;
  check("Head74 full acceptance uses original object",h.native_acceptance===true&&!h.custody_bound&&eq(h.object,p.object)&&h.object.sha256===o.object.sha256);
  check("Head74 generic composite descriptor remains null",h.byte_intake_descriptor===null&&h.accepted_module_receipt===null&&p.accepted_module===null);
  check("Head74 corrected audit exactly identified",h.last_audit_candidate.bytes===1184&&h.last_audit_candidate.sha256==="6c144bb916cdc99e978c4f64acc376f63337b7ebd3dfbe835431d04348aa2910");
  check("Head74 three pass receipt observations",o.stage_receipts.length===3&&o.stage_receipts.every(r=>r.status==="PASS"));
  check("Head74 provenance distinguishes both original runs",o.stage_receipt_provenance[0].run_id===51812133932&&o.stage_receipt_provenance[1].run_id===51812133932&&o.stage_receipt_provenance[2].run_id===51821057275);
  check("Head74 original compile and replay hashes exact",p.stage_receipts[0].sha256===o.stage_receipts[0].sha256&&p.stage_receipts[1].sha256===o.stage_receipts[1].sha256);
  check("Head74 original failed audit retained",o.original_failed_audit.sha256===p.stage_receipts[2].sha256&&o.original_failed_audit.status==="FAILED");
  check("Head74 no recompile/replay",o.current_strict_compilations===0&&o.current_official_replays===0&&o.current_imported_audits===1);
  for(const o of input.final2Observations){
    const r=next.records.find(r=>r.module===o.module);
    check("Final2 native acceptance exact "+o.module,r.native_acceptance&&!r.custody_bound&&eq(r.accepted_module_observation,o));
    check("Final2 original three passes "+o.module,o.stage_receipts.length===3&&o.stage_receipts.every(s=>s.status==="PASS"));
    check("Final2 custody remains null "+o.module,r.byte_intake_descriptor===null&&r.accepted_module_receipt===null&&r.object.git_blob===null);
    check("Final2 source identity exact "+o.module,r.last_source_candidate.sha256===o.source_sha256&&r.last_source_candidate.bytes===o.source_bytes);
  }
  const q=next.records.find(r=>r.module.endsWith(".OuterElevenNineFourthColumnPhysical")),v=input.fourthReview;
  check("FourthPhysical repair exact and pending",!q.native_acceptance&&!q.custody_bound&&eq(q.last_source_candidate,v.source)&&eq(q.last_audit_candidate,v.audit));
  check("FourthPhysical genuine review passes",v.checks_failed===0&&v.blockers.length===0&&v.reviewed_commit==="98c3213f7eea26657a9c99c3646b763c09f748d6");
  check("required categories partition all upstream modules",input.required.existing_restoration_binding_count+input.required.accepted_original_results_waiting_for_custody.length+input.required.modules_without_bound_native_acceptance.length===49);
  check("no native or original-byte validator invocation",delta.original_native_or_validator_calls===0&&delta.artifact_payload_downloads===0);
  return {schema:"p196-downstream111-refresh-static-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,scope:"Metadata linkage and exact inheritance only; no mathematical proof or original-byte intake is rerun."};
}
