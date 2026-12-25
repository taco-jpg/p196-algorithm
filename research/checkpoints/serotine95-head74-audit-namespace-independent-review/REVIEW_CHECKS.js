function reviewHead74AuditRepair(input,U,G) {
 const checks=[];const pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob_sha1:G(b,U)};};
 const ok=(id,p,observed)=>checks.push({id,status:p?"PASS":"FAIL",observed});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const samePin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
 for(const key of Object.keys(input.bodies))ok("identity."+key,samePin(pin(input.bodies[key]),input.pins[key]),{actual:pin(input.bodies[key]),expected:input.pins[key]});
 const S=input.bodies["new-source"],OS=input.bodies["original-source"],A=input.bodies["new-audit"],OA=input.bodies["original-audit"];
 const before="open Lychrel196 DecimalDigits FoldedDecimal\n",after="open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization\n";
 const module="P196.Actual196NongrowthAdjacency.OuterSevenFourThirdSupport";
 const shorts=["three_step_head74_third_support","actual196_head74_third_support"],endpoints=shorts.map(x=>module+"."+x);
 const sourceTypes=shorts.map(n=>S.match(new RegExp("\\ntheorem "+n+"([\\s\\S]*?) := by\\n"))[1]);
 const audits=[...A.matchAll(/\nexample([\s\S]*?) :=\n  ([^\n]+)/g)],originalAudits=[...OA.matchAll(/\nexample([\s\S]*?) :=\n  ([^\n]+)/g)];
 const options=t=>t.match(/^set_option .+$/gm)||[];
 const queries=t=>(t.match(/^#print axioms .+$/gm)||[]).map(x=>x.slice(14));
 const prior=JSON.parse(input.bodies["historical-source-review"]),ev=JSON.parse(input.bodies["original-evidence"]),progress=ev.head74_completed_actions;
 ok("source.whole.byte.identical",S===OS,pin(S));
 ok("audit.old.open.unique",OA.split(before).length===2,{occurrences:OA.split(before).length-1});
 ok("audit.new.open.unique",A.split(after).length===2,{occurrences:A.split(after).length-1});
 ok("audit.exact.forward.one.line",OA.replace(before,after)===A,{before,after});
 ok("audit.exact.inverse.one.line",A.replace(after,before)===OA,{before,after});
 ok("audit.exact.byte.increase27",pin(A).bytes-pin(OA).bytes===27,{before:pin(OA).bytes,after:pin(A).bytes});
 ok("audit.lines.unchanged",A.split("\n").length===OA.split("\n").length,{old:OA.split("\n").length,new:A.split("\n").length});
 ok("audit.patch.offset68",OA.indexOf(before)===68&&U.utf8encode(OA.slice(0,OA.indexOf(before))).length===68,{character:OA.indexOf(before),utf8:U.utf8encode(OA.slice(0,OA.indexOf(before))).length});
 ok("audit.import.unchanged",same(A.match(/^import .+$/gm),OA.match(/^import .+$/gm)),A.match(/^import .+$/gm));
 ok("audit.import.exact.module",same(A.match(/^import .+$/gm),["import "+module]),A.match(/^import .+$/gm));
 ok("audit.strict.options.unchanged",same(options(A),options(OA))&&same(options(A),options(S)),options(A));
 ok("source.existing.namespace.open",S.includes("\nopen OverflowCarryNormalization CarryHistory\n"),"unchanged source already opens the defining namespace");
 ok("audit.exactly.two.examples",audits.length===2&&originalAudits.length===2,{old:originalAudits.length,new:audits.length});
 const args=["three_step_head74_third_support s L ha h0 h1","actual196_head74_third_support t q W ht hq h0 h1"];
 const typeMap={},expandedMap={},rawTypes={};
 for(let j=0;j<2;j++){
  const t=sourceTypes[j],a=audits[j][1],oa=originalAudits[j][1],ep=endpoints[j];
  ok("type."+j+".source.audit.raw.exact",t===a,{source:pin(t),audit:pin(a)});
  ok("type."+j+".old.new.audit.raw.exact",a===oa,{old:pin(oa),new:pin(a)});
  ok("type."+j+".historical.review.exact",t.trim()===prior.full_public_types[ep]&&a.trim()===prior.full_expanded_types[ep],{trimmed:pin(t.trim())});
  ok("type."+j+".expected.size",pin(t.trim()).bytes===[269,245][j],{trimmed:pin(t.trim()).bytes,raw:pin(t).bytes});
  ok("audit."+j+".application.unchanged",audits[j][2]===originalAudits[j][2]&&audits[j][2]===args[j],audits[j][2]);
  typeMap[ep]=t.trim();expandedMap[ep]=a.trim();rawTypes[ep]={type:t,pin:pin(t),trimmed_pin:pin(t.trim())};
 }
 ok("source.exact.public.inventory",same([...S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),shorts),shorts);
 ok("source.axiom.queries.unchanged",same(queries(S),queries(OS))&&same(queries(S),endpoints),queries(S));
 ok("audit.axiom.queries.unchanged",same(queries(A),queries(OA))&&same(queries(A),endpoints),queries(A));
 ok("audit.six.iterPairs.references",([...A.matchAll(/\biterPairs\b/g)]).length===6,([...A.matchAll(/\biterPairs\b/g)]).length);
 ok("audit.no.new.declarations",!(A.match(/^(?:private )?(?:def|theorem|axiom|opaque|instance)\b/gm)||[]).length,[]);
 ok("audit.no.holes.native.flags",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(A),[]);
 ok("native.original.audit.exact",input.bodies["native-original-audit"]===OA,input.pins["native-original-audit"]);
 ok("native.head749.audit.namespace.already.present",input.bodies["native-head749-audit"].split("\n").some(x=>x.startsWith("open ")&&x.split(/\s+/).includes("OverflowCarryNormalization")),input.pins["native-head749-audit"]);
 ok("historical.review.paired.original",prior.reviewed_commit==="504d9d302e1797146758dcceb954bb05c1871735",prior.reviewed_commit);
 ok("historical.review.source.audit.pins",samePin(pin(OS),prior.source)&&samePin(pin(OA),prior.audit),{source:prior.source,audit:prior.audit});
 ok("evidence.original.run.head",ev.original_run.id===51812133932&&ev.original_run.head_sha==="0bdecf294837b0a0b832667d4cd336b687209385",{run:ev.original_run.id,head:ev.original_run.head_sha});
 ok("evidence.partial.status.preserved",ev.status==="TWO_MODULES_ACCEPTED_HEAD74_COMPILE_REPLAY_PASS_AUDIT_NAMESPACE_FAILED",ev.status);
 ok("evidence.two.accepted.modules.only",same(ev.accepted_modules.map(x=>x.module),["P196.Actual196NongrowthAdjacency.OuterThreeTwelvePriorClockMatrix","P196.Actual196NongrowthAdjacency.Head117FourthIncoming"]),ev.accepted_modules.map(x=>x.module));
 ok("evidence.Head74.not.accepted",!ev.accepted_modules.some(x=>x.module===module),progress.status);
 ok("evidence.Head74.source.actual.identity",progress.source.source_sha256===pin(S).sha256&&progress.source.source_bytes===pin(S).bytes&&progress.source.source_git_blob===pin(S).git_blob_sha1,progress.source.source_sha256);
 ok("evidence.failed.audit.actual.identity",progress.source.audit_sha256===pin(OA).sha256&&progress.source.audit_bytes===pin(OA).bytes&&progress.source.audit_git_blob===pin(OA).git_blob_sha1,progress.source.audit_sha256);
 ok("evidence.compile.pass.original",progress.original_compile.status==="PASS"&&progress.original_compile.returncode===0,{status:progress.original_compile.status,elapsed_seconds:progress.original_compile.elapsed_seconds});
 ok("evidence.replay.pass.original",progress.original_replay.status==="PASS"&&progress.original_replay.returncode===0,{status:progress.original_replay.status,elapsed_seconds:progress.original_replay.elapsed_seconds});
 ok("evidence.audit.failed.original",progress.failed_original_audit.status==="FAILED"&&progress.failed_original_audit.returncode===1,{status:progress.failed_original_audit.status,elapsed_seconds:progress.failed_original_audit.elapsed_seconds});
 const errors=progress.diagnostic.split("\n").filter(x=>x.includes("error:"));
 ok("evidence.six.missing.identifier.diagnostics",errors.length===6&&errors.every(x=>x.endsWith("error: unknown identifier 'iterPairs'")),errors);
 ok("evidence.original.object.observation",progress.object.bytes===702992&&progress.object.sha256==="50b58260cd8a92e2e97354ab11235a0917ed1067a2dd43a3984ece2a19d28707",progress.object);
 ok("evidence.original.object.same.across.stages",[progress.original_compile.object_hashes_after,progress.original_replay.object_hashes_before,progress.original_replay.object_hashes_after,progress.failed_original_audit.object_hashes_before,progress.failed_original_audit.object_hashes_after].every(x=>same(x[module],progress.object)),progress.object);
 ok("evidence.Head749.unattempted",same(ev.unattempted_modules,["P196.Actual196NongrowthAdjacency.OuterSevenFourNinePredecessorThirds"]),ev.unattempted_modules);
 ok("evidence.no.source.or.replay.rerun.required",progress.source_rerun_required===false&&progress.kernel_replay_rerun_required===false&&progress.corrected_imported_audit_required===true,{source:progress.source_rerun_required,replay:progress.kernel_replay_rerun_required,audit:progress.corrected_imported_audit_required});
 ok("evidence.audit.only.continuation",ev.continuation_rule.includes("Never rerun")&&ev.continuation_rule.includes("run that audit on the original object"),ev.continuation_rule);
 const failed=checks.filter(x=>x.status==="FAIL");
 return{schema:"p196-independent-audit-repair-static-checks-v1",reviewed_commit:"de037bffc457c9242c3c38939cc79930afb17ef1",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,full_public_types:typeMap,full_expanded_types:expandedMap,raw_type_records:rawTypes,source_pin:pin(S),audit_pin:pin(A),one_line_delta:{character_offset:68,utf8_offset:68,before,after,added_bytes:27,whole_forward_exact:OA.replace(before,after)===A,whole_inverse_exact:A.replace(after,before)===OA},original_progress_observed_only:{run:ev.original_run.id,head:ev.original_run.head_sha,module,status:progress.status,object:progress.object,original_stage_receipt_bindings:progress.original_stage_receipt_bindings,diagnostic:progress.diagnostic},native_calls:0,accepted_proof_reruns:0,original_validator_calls:0,terminal_log_calls:0,artifact_payload_reads:0,source_edits:0};
}

function checkHead74RepairDocuments(input,result,U,G) {
 const checks=[];const pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob_sha1:G(b,U)};};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pSame=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
 const ok=(id,p,observed)=>checks.push({id,status:p?"PASS":"FAIL",observed});
 const d=JSON.parse(input.docs["SOURCE_DELTA.json"]),api=JSON.parse(input.docs["API_BINDINGS.json"]),cp=JSON.parse(input.docs["CHECKPOINT.json"]);
 ok("doc.pair.source.audit",d.paired_snapshot===result.reviewed_commit&&api.paired_snapshot===result.reviewed_commit&&cp.pair===result.reviewed_commit&&pSame(d.source,result.source_pin)&&pSame(api.source,result.source_pin)&&pSame(cp.source,result.source_pin)&&pSame(d.audit,result.audit_pin)&&pSame(api.audit,result.audit_pin)&&pSame(cp.audit,result.audit_pin),{pair:result.reviewed_commit});
 ok("doc.exact.one.patch",d.patches.length===1&&d.patches[0].before===result.one_line_delta.before&&d.patches[0].after===result.one_line_delta.after&&d.patches[0].offset_utf16===68&&d.patches[0].offset_utf8===68&&d.patches[0].bytes_added===27,d.patches);
 ok("doc.full.type.maps",same(api.full_public_types,result.full_public_types)&&same(api.full_expanded_types,result.full_expanded_types),Object.keys(result.full_public_types));
 for(const [ep,v]of Object.entries(result.raw_type_records)){
  const declared=d.full_source_audit_raw_type_identity[ep],framed=pin(v.type+" ");
  ok("doc.raw.separator.frame."+ep,pSame(framed,declared.source_raw_pin)&&pSame(framed,declared.audit_raw_pin),{author_frame_includes_space_before_colon_equals:framed,review_frame_excludes_space:v.pin});
 }
 ok("doc.original.evidence.exact",d.original_evidence.commit===input.originalEvidencePin.commit&&d.original_evidence.path===input.originalEvidencePin.path&&d.original_evidence.bytes===input.originalEvidencePin.bytes&&d.original_evidence.sha256===input.originalEvidencePin.sha256,d.original_evidence);
 ok("doc.Head749.audit.identity",pSame(api.next_target_audit_inspection,input.head749AuditPin)&&api.next_target_audit_inspection.audit_change_required===false,input.head749AuditPin);
 ok("doc.continuation.no.replay.no.custody.claim",cp.continuation_obligations.new_native_stage_count===4&&cp.continuation_obligations.head74_compile_replay_calls===0&&cp.continuation_obligations.fully_accepted_target_repeats===0&&cp.continuation_obligations.head74_original_object.carrier===null&&cp.continuation_obligations.head74_original_object.intake===null,cp.continuation_obligations);
 ok("doc.corrected.audit.result.pending",api.actual_new_audit_result===null&&api.independent_repair_review===null&&cp.independent_review===null,{corrected_audit:api.actual_new_audit_result});
 return checks;
}
