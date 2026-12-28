function checkContextRepair(oldApi, api, inverse, scope, H) {
 const checks=[]; const add=(id,pass)=>checks.push({id,pass:!!pass});
 const samePin=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const mod="P196.W20ScalarT240.Terminal13LowTwoSixSixthActual";
 const oldDs=oldApi.own.filter(d=>d.module===mod);
 const currentDs=api.own.filter(d=>d.module===mod);
 const current=inverse.current_source_text,old=inverse.old_source_text;
 const changes=new Set(scope.changed_declarations);
 for (const d of oldDs) {
  const n=currentDs.find(n=>n.name===d.name);
  add("inherited-type:"+d.name,!!n&&n.type===d.type);
  add("six-body-boundary:"+d.name,!!n&&(changes.has(d.name)?n.full!==d.full:n.full===d.full));
 }
 for (const d of currentDs.filter(n=>!oldDs.some(d=>d.name===n.name))) {
  add("added-private:"+d.name,d.visibility==="private");
  add("added-inverse:"+d.name,inverse.added_private_declarations.some(x=>x.full===d.full));
 }
 let forward=old,reverse=current;
 for (const e of inverse.edits) {
  add("edit-old-type:"+e.declaration,e.old_type===e.current_type);
  add("edit-old-full-pin:"+e.declaration,samePin(H.pin(e.old_full),e.old_full_pin));
  add("edit-new-full-pin:"+e.declaration,samePin(H.pin(e.new_full),e.new_full_pin));
  forward=forward.replace(e.old_full,e.new_full);
  reverse=reverse.replace(e.new_full,e.old_full);
 }
 add("whole-forward",forward===current);add("whole-reverse",reverse===old);
 add("old-whole-pin",samePin(H.pin(old),inverse.old_source));
 add("current-whole-pin",samePin(H.pin(current),inverse.current_source));
 for(const p of [/^import .*$/gm,/^set_option .*$/gm,/^#print axioms .*$/gm])
  add("control:"+p,JSON.stringify(old.match(p))===JSON.stringify(current.match(p)));
 for(const s of api.whole_sources) {
  add("whole-source-pin:"+s.module,samePin(H.pin(s.source_text),s.pin));
  add("unique-whole-source:"+s.module,api.whole_sources.filter(x=>x.module===s.module).length===1);
 }
 for(const d of [...api.own,...api.called]) {
  const s=api.whole_sources.find(s=>s.module===d.module);
  add("source-path:"+d.qualified_name,s.path===d.source_file);
  add("source-identity:"+d.qualified_name,samePin(s.pin,d.source));
  add("character-span:"+d.qualified_name,s.source_text.slice(d.span.char_start,d.span.char_end)===d.full);
  const bs=d.span.byte_start??d.span.start_byte,be=d.span.byte_end??d.span.end_byte;
  add("byte-span:"+d.qualified_name,H.utf8(s.source_text.slice(0,d.span.char_start)).length===bs&&H.utf8(s.source_text.slice(0,d.span.char_end)).length===be);
  add("full-pin:"+d.qualified_name,samePin(H.pin(d.full),d.full_pin));
  add("type-pin:"+d.qualified_name,samePin(H.pin(d.type),d.type_pin));
  add("body-pin:"+d.qualified_name,samePin(H.pin(d.body),d.body_pin));
  add("assembly:"+d.qualified_name,d.type+d.separator+d.body===d.full);
 }
 const small=new Set(["base_phase_lt","seven_of_six_ne","other_two_six","two_index","six_index","six_of_index_one","six_value_conflict","cover_nine_index","cover_remove_nine"]);
 for(const d of currentDs) {
  add("omega-context:"+d.name,!d.body.includes("omega")||small.has(d.name));
  if(small.has(d.name))add("scalar-signature:"+d.name,!/capsB|List Nat|highCarryAt|row1[4-7]/.test(d.type));
 }
 const oldPure=oldApi.whole_sources.find(x=>x.module==="P196.W20ScalarT240.Terminal13LowTwoSixSixthAlgebra");
 const pure=api.whole_sources.find(x=>x.module===oldPure.module);
 add("accepted-pure-exact",pure.source_text===oldPure.source_text&&samePin(pure.pin,scope.accepted_pure));
 add("pure-receipt-source",JSON.parse(api.native_adoption.pure_receipt.text).source_git_blob===pure.pin.git_blob);
 add("rejected-source-receipt",scope.previous_failure.source_git_blob===inverse.old_source.git_blob);
 add("exit-minus-nine",scope.previous_failure.exit_code===-9);
 add("elapsed-exact",scope.previous_failure.elapsed_seconds===466.767348);
 add("no-failure-object",scope.previous_failure.object_bytes===null&&scope.previous_failure.object_sha256===null);
 add("empty-logs",api.native_adoption.failed_projection_stdout.text===""&&api.native_adoption.failed_projection_stderr.text==="");
 add("unchanged-limits",scope.limits.wall_seconds===1200&&scope.limits.address_space_bytes===6442450944&&scope.limits.threads===1);
 add("one-subject",scope.new_subjects.length===1&&scope.new_subjects[0]===mod);
 add("root-owner",scope.native_owner==="/root"&&scope.author_invocations===0);
 add("profile-def-exact",currentDs.find(d=>d.name==="ActualProfile").full===oldDs.find(d=>d.name==="ActualProfile").full);
 add("refined-def-exact",currentDs.find(d=>d.name==="RefinedSixthCover").full===oldDs.find(d=>d.name==="RefinedSixthCover").full);
 add("no-unsafe-proof",!current.match(/\bsorry\b|\badmit\b|native_decide|implemented_by|unsafe\s+def/));
 add("carry-gate-same-word",currentDs.find(d=>d.name==="carry_gate").body.includes("rw [hold,hnext,hvalue] at h"));
 add("endpoint-exits-same-stock",currentDs.find(d=>d.name==="exits_zero_one").body.includes("hlow.symm.trans (hloExit.trans (hhiExit.symm.trans hhigh))"));
 add("same-six-nine-tail",currentDs.find(d=>d.name==="caps_six_nine_at_four").body.includes("literal13 literal14 high13 high14 high15"));
 return {schema:"frontier.context-repair-static-comparison.v1",checks,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,
 qualification:"Static byte, declaration, caller, and proof-decomposition checks only. No finite predicate, numerical query, or Lean invocation. Prior empty logs do not localize the failure."};
}
