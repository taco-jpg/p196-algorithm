function reviewFiniteCopy(I, U, D) {
  const checks = [];
  const check = (name, ok, detail = null) => checks.push({name, status: ok ? "PASS" : "FAIL", detail});
  const eq = (name, a, b) => check(name, a === b);
  const H = s => { const b=U.utf8encode(s),g=D.gitCreate(b.length); D.update(g,b); return {bytes:b.length,sha256:U.sha256(b),git_blob_sha1:D.finish(g)}; };
  const pin = (name, record, expected) => {const h=H(record.content); for(const k of ["bytes","sha256","git_blob_sha1"]) eq(name+"."+k,h[k],expected[k]); eq(name+".remote_git_identity",record.sha,h.git_blob_sha1); return h;};
  const S=I.source.content, O=I.old_source.content, A=I.audit.content, F=I.foundation.content;
  const delta=JSON.parse(I.delta.content), api=JSON.parse(I.api.content), correction=JSON.parse(I.correction.content), fapi=JSON.parse(I.corrected_foundation_apis.content), prior=JSON.parse(I.prior_review.content);
  const pins = {};
  pins.source=pin("source",I.source,api.roles.source);
  pins.audit=pin("audit",I.audit,api.roles.audit);
  pins.baseline_source=pin("baseline_source",I.old_source,delta.baseline);
  pins.foundation=pin("foundation",I.foundation,fapi.source);
  for(const [name,record] of Object.entries(I.documents)) {pins[name]=H(record.content); eq("document_git."+name,record.sha,pins[name].git_blob_sha1);}
  pins.prior_review=H(I.prior_review.content); eq("prior_review.git",pins.prior_review.git_blob_sha1,I.prior_review.sha);
  eq("prior_review.origin",prior.reviewed_commit,delta.baseline.commit);
  eq("prior_review.status",prior.status,"SOURCE_API_PASS_NATIVE_PENDING");
  eq("prior_review.source_only",prior.source_only,true);
  check("prior_review.no_native_acceptance",prior.new_native_acceptance !== true);
  const priorModule=prior.modules.find(m=>m.module===api.module);
  check("prior_review.exact_module",!!priorModule);
  eq("prior_review.original_source_git",priorModule.source.git_blob_sha1,pins.baseline_source.git_blob_sha1);
  eq("prior_review.original_audit_git",priorModule.audit.git_blob_sha1,pins.audit.git_blob_sha1);
  const auditEntry=I.original_directory.find(e=>e.name==="FiniteSeparatedCopy.ImportedAudit.lean.txt");
  eq("original_directory.audit_path",auditEntry.path,priorModule.audit.path);
  eq("original_directory.audit_git",auditEntry.sha,pins.audit.git_blob_sha1);
  eq("original_directory.audit_bytes",auditEntry.size,pins.audit.bytes);
  eq("delta.four_regions",delta.patches.length,4);
  let forward=O, inverse=S; const patchResults=[];
  for(let i=0;i<delta.patches.length;i++){
    const p=delta.patches[i],count=forward.split(p.before).length-1,at=forward.indexOf(p.before);
    eq("forward.unique."+i,count,1);
    const before=H(forward); forward=forward.replace(p.before,p.after);
    patchResults.push({name:p.name,offset_utf16:at,before_pin:H(p.before),after_pin:H(p.after),whole_before:before,whole_after:H(forward)});
  }
  eq("forward.complete_source",forward,S);
  for(let i=delta.patches.length-1;i>=0;i--){
    const p=delta.patches[i]; eq("inverse.unique."+i,inverse.split(p.after).length-1,1); inverse=inverse.replace(p.after,p.before);
  }
  eq("inverse.complete_source",inverse,O);
  const decls=text=>[...text.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)/gm)].map(m=>({name:m[3],kind:m[2],private:!!m[1],start:m.index,end:m.index+m[0].length}));
  const SD=decls(S),OD=decls(O);
  const block=(text,ds,name)=>{const i=ds.findIndex(d=>d.name===name); if(i<0) return null; return text.slice(ds[i].start,i+1<ds.length?ds[i+1].start:text.indexOf("#print axioms",ds[i].end));};
  const type=(text,ds,name)=>{const d=ds.find(d=>d.name===name); return text.slice(d.end,text.indexOf(":=",d.end));};
  eq("source.declarations",SD.length,14);
  eq("source.private_theorems",SD.filter(d=>d.private&&d.kind==="theorem").length,12);
  eq("source.public_theorems",SD.filter(d=>!d.private&&d.kind==="theorem").length,1);
  eq("source.public_definitions",SD.filter(d=>!d.private&&d.kind==="def").length,1);
  const retained=["copied_bounded","copied_canonical","copied_reverse","copied_step","copied_palindrome","copied_column_low","copied_column_gap","copied_column_high","copied_low"];
  const blockPins={};
  for(const n of ["copiedDigits",...retained]) {const a=block(S,SD,n),b=block(O,OD,n); eq("unchanged_block."+n,a,b); blockPins[n]=H(a);}
  for(const n of ["copied_value","copied_reflected_value","finite_history_copy"]) eq("unchanged_type."+n,type(S,SD,n),type(O,OD,n));
  check("old_copied_as_join_removed",!SD.some(d=>d.name==="copied_as_join"));
  check("new_copied_initial_value_present",SD.some(d=>d.name==="copied_initial_value"));
  const publicRaw=type(S,SD,"finite_history_copy");
  const ai=A.indexOf("example")+"example".length, auditRaw=A.slice(ai,A.indexOf(":=",ai));
  eq("full_raw_public_audit",publicRaw,auditRaw);
  eq("full_raw_public_author_api",publicRaw,api.full_public_type);
  eq("full_trim_public_map",api.full_public_types[api.endpoints[0]],publicRaw.trim());
  eq("full_trim_expanded_map",api.full_expanded_types[api.endpoints[0]],auditRaw.trim());
  eq("baseline_review_full_type",priorModule.public_types[0].full_public_type,publicRaw.trimEnd());
  eq("public_api_argument_order",JSON.stringify(api.argument_order[api.endpoints[0]]),JSON.stringify(["n","M","T","d","W","hcan","hwidth"]));
  check("expanded_audit_exact_application",A.includes("exact "+api.endpoints[0]+"\n    n M T d W hcan hwidth"));
  eq("expanded_audit_one_example",(A.match(/^example\b/gm)||[]).length,1);
  eq("audit_axiom_query",(A.match(/^#print axioms .+$/gm)||[]).join("\n"),"#print axioms "+api.endpoints[0]);
  eq("source_axiom_query",(S.match(/^#print axioms .+$/gm)||[]).join("\n"),"#print axioms "+api.endpoints[0]);
  eq("source.one_foundation_import",(S.match(/^import .+$/gm)||[]).join("\n"),"import P196.Foundations.LychrelDigitSums");
  eq("audit.import",(A.match(/^import .+$/gm)||[]).join("\n"),"import "+api.module);
  eq("source.options",(S.match(/^set_option .+$/gm)||[]).join("\n"),(O.match(/^set_option .+$/gm)||[]).join("\n"));
  eq("source.expected_options",(S.match(/^set_option .+$/gm)||[]).join("\n"),"set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000");
  for(const forbidden of ["sorry","admit","native_decide","run_tac","implemented_by","canonical_step_width","joinDigits","ExactLengthResidues","Agent105WidthSupport9df76b"]) check("source.forbidden_absent."+forbidden,!new RegExp("\\b"+forbidden+"\\b").test(S));
  check("source.no_new_axiom_or_unsafe",!/^\s*(?:axiom|constant|opaque|unsafe)\b/m.test(S));
  check("audit.no_proof_gap",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b)/.test(A));
  eq("source.namespace_open","open DecimalDigits Lychrel196 FoldedDecimal OverflowCarryNormalization",(S.match(/^open .+$/m)||[])[0]);
  eq("source.module",S.match(/^namespace (.+)$/m)[1],api.module);
  const newPub=block(S,SD,"finite_history_copy"),oldPub=block(O,OD,"finite_history_copy");
  eq("public_body_only_clock_delta",oldPub.replace(delta.patches[3].before,delta.patches[3].after),newPub);
  const clock=delta.patches[3].after;
  eq("clock.two_representation_calls",(clock.match(/:= representation_next/g)||[]).length,2);
  eq("clock.four_canonical_length_calls",(clock.match(/DecimalQuantitativeMass\.decimalLength_of_canonical/g)||[]).length,4);
  eq("clock.two_actual_carry_bounds",(clock.match(/carry_bounded _ _/g)||[]).length,2);
  check("clock.actual_successor_width",clock.includes("W (t + 1) = nextWidth")&&clock.includes("M + W (t + 1) ="));
  check("clock.four_case_comparison",clock.includes("split at hw₀ <;> split at hw₁ <;> omega"));
  check("value.padding_uses_nonstrict_spacing",block(S,SD,"copied_initial_value").includes("(hLM : L ≤ M)")&&block(S,SD,"copied_initial_value").includes("k ≤ M - L"));
  check("value.padding_final_index",block(S,SD,"copied_initial_value").includes("Nat.add_sub_of_le hLM"));
  check("value.high_block_finite_bound",block(S,SD,"copied_value").includes("∀ k, k ≤ L"));
  check("value.high_block_power_identity",block(S,SD,"copied_value").includes("Nat.pow_add, Nat.mul_add"));
  check("value.high_block_multiplication_direction",block(S,SD,"copied_value").includes("Nat.mul_left_comm (d k) (10 ^ M) (10 ^ k)"));
  check("reflection.only_finite_interval",block(S,SD,"copied_reflected_value").includes("∀ i, i < M + L →"));
  check("reflection.three_interval_cases",block(S,SD,"copied_reflected_value").includes("by_cases hlo : i < L")&&block(S,SD,"copied_reflected_value").includes("by_cases hgap : i < M"));
  check("reflection.finite_value_congr",block(S,SD,"copied_reflected_value").includes("value_congr _ _ _ hpoint"));
  check("reflection.reuses_new_copied_value",block(S,SD,"copied_reflected_value").includes("copied_value (reflected d L) L M hLM"));
  const foundationApis=[];
  for(const x of fapi.newly_used_apis){
    const ns=x.endpoint.split(".").slice(0,-1).join("."),name=x.endpoint.split(".").pop();
    const matches=[...F.matchAll(new RegExp("^theorem "+name+"(?=\\s|:)","gm"))];
    eq("foundation.api_unique."+x.endpoint,matches.length,1);
    const m=matches[0],raw=F.slice(m.index+m[0].length,F.indexOf(":=",m.index));
    eq("foundation.full_type."+x.endpoint,raw,x.full_type);
    const open=F.lastIndexOf("\nnamespace "+ns+"\n",m.index),close=F.indexOf("\nend "+ns,m.index);
    check("foundation.namespace."+x.endpoint,open>=0&&close>m.index&&F.indexOf("\nend "+ns,open)>m.index);
    foundationApis.push({endpoint:x.endpoint,line:F.slice(0,m.index).split("\n").length,full_type:raw,pin:H(raw)});
  }
  check("foundation.representation_correct_namespace",fapi.newly_used_apis.some(x=>x.endpoint==="FoldedDecimal.representation_next"));
  check("foundation.nextWidth_actual_carry",F.includes("def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1"));
  check("foundation.value_recursion",F.includes("| L + 1 => value d L + d L * 10 ^ L"));
  check("foundation.orbit_definitional_successor",F.includes("| k + 1 => step (orbit n k)"));
  eq("toolchain.version",I.toolchain.content,"leanprover/lean4:v4.19.0\n");
  check("core.Nat.add_sub_of_le",I.core.content.includes("theorem add_sub_of_le {a b : Nat} (h : a ≤ b) : a + (b - a) = b"));
  check("core.Nat.mul_left_comm",I.core.content.includes("theorem mul_left_comm (n m k : Nat) : n * (m * k) = m * (n * k)"));
  eq("correction.original_docs_commit",correction.baseline,"cd34cbb56a94be1269dae8f98c8b701d98f76f33");
  eq("correction.source_pair_unchanged",correction.paired_source_and_audit_unchanged,api.paired_source_audit_commit);
  eq("correction.two_docs",correction.corrections.length,2);
  for(const c of correction.corrections){
    const before=I.original_docs[c.name].content,after=I.corrected_docs[c.name].content;
    eq("correction.unique_before."+c.name,before.split(c.before).length-1,1);
    eq("correction.forward."+c.name,before.replace(c.before,c.after),after);
    eq("correction.inverse."+c.name,after.replace(c.after,c.before),before);
    for(const k of ["bytes","sha256","git_blob_sha1"]){eq("correction.before_pin."+c.name+"."+k,H(before)[k],c.beforePin[k]);eq("correction.after_pin."+c.name+"."+k,H(after)[k],c.afterPin[k]);}
  }
  return {schema:"p196-r134-finite-copy-foundation-static-review-v1",status:checks.every(c=>c.status==="PASS")?"PASS":"FAIL",reviewed_commit:api.paired_source_audit_commit,checks_passed:checks.filter(c=>c.status==="PASS").length,checks_failed:checks.filter(c=>c.status==="FAIL").length,checks,pins,patch_results:patchResults,retained_block_pins:blockPins,foundation_apis:foundationApis,full_public_type_raw:publicRaw,full_expanded_type_raw:auditRaw,full_public_type_trimmed:publicRaw.trim(),type_pins:{raw:H(publicRaw),trimmed:H(publicRaw.trim()),baseline_trim_end:H(publicRaw.trimEnd())},native_calls:0,accepted_proof_replays:0};
}
