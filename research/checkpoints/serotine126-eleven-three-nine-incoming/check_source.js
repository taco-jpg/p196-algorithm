function checkSource(I,U) {
  const checks=[];
  function ck(name,ok,details){checks.push({name,pass:!!ok,...(details===undefined?{}:{details})});}
  function eq(name,a,b){ck(name,JSON.stringify(a)===JSON.stringify(b));}
  function decl(t,n){
    const a=[...t.matchAll(/^(?:private )?(?:def|theorem|structure) ([A-Za-z0-9_]+)\b/gm)];
    const j=a.findIndex(x=>x[1]===n);
    return j<0?null:t.slice(a[j].index,a[j+1]?.index??t.length);
  }
  function balanced(t){
    const stack=[],pairs={")":"(","]":"[","}":"{"};
    for(const c of t){if("([{".includes(c))stack.push(c);else if(c in pairs&&stack.pop()!==pairs[c])return false;}
    return stack.length===0;
  }
  function args(t){
    const out=[];let pos=0;
    while(pos<t.length){
      while(/\s/.test(t[pos]||"")&&pos<t.length)pos++;
      if(t[pos]!=="(")break;
      let end=pos+1,depth=1;
      for(;end<t.length&&depth;end++){if(t[end]==="(")depth++;if(t[end]===")")depth--;}
      const body=t.slice(pos+1,end-1),colon=body.indexOf(":");
      if(colon<0)throw Error("Binder without colon");
      out.push(...body.slice(0,colon).trim().split(/\s+/));pos=end;
    }
    return out;
  }
  const C=I.candidate,s=C.source,a=C.audit,fqn=C.module+"."+C.endpoint;
  eq("source_pin",U.pin(s),C.source_pin);
  eq("audit_pin",U.pin(a),C.audit_pin);
  eq("only_Foundation_direct_import",[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]);
  eq("audit_only_import",[...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[C.module]);
  ck("namespace_open",s.includes("namespace "+C.module+"\n"));
  ck("namespace_end",s.endsWith("end "+C.module+"\n"));
  eq("one_public_endpoint",[...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[C.endpoint]);
  eq("eight_private_declarations",[...s.matchAll(/^private (?:def|theorem) (\w+)/gm)].map(x=>x[1]),C.donors.map(d=>d.name));
  ck("autoImplicit_false",s.includes("set_option autoImplicit false"));
  ck("async_false",s.includes("set_option Elab.async false"));
  ck("no_placeholder_or_added_axiom",!/\b(sorry|admit|sorryAx|axiom)\b/.test(s.replace(/^#print axioms.*$/gm,"")));
  ck("no_native_or_evaluation_command",!/#(?:eval|reduce|check)|native_decide|run_tac/.test(s));
  ck("no_unimported_by_contra",!/\bby_contra\b/.test(s));
  ck("no_warning_suppression",!/warningAsError false|linter\..*false/.test(s));
  const start=s.indexOf("theorem "+C.endpoint)+("theorem "+C.endpoint).length;
  const stop=s.indexOf(":=",start),raw=s.slice(start,stop);
  const am=/^example\b/m.exec(a),ae=a.indexOf(":=",am.index),araw=a.slice(am.index+"example".length,ae);
  eq("literal_source_type",raw,C.raw_type);
  eq("literal_audit_type",araw,C.raw_type);
  eq("raw_source_audit_equality",raw,araw);
  eq("raw_type_pin",U.pin(raw),C.raw_type_pin);
  eq("trimmed_type_pin",U.pin(raw.trim()),C.trimmed_type_pin);
  ck("raw_type_delimiters_balanced",balanced(raw));
  eq("nine_explicit_caller_names",args(raw),C.callers);
  eq("one_audit_example",[...a.matchAll(/^example\b/gm)].length,1);
  eq("one_source_axiom_command",[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[C.endpoint]);
  eq("one_full_audit_axiom_command",[...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[fqn]);
  ck("full_direct_audit_application",a.endsWith(":= "+fqn+" "+C.callers.join(" ")+"\n"));
  ck("positive_clock_only",raw.includes("(hk : 0 < k)"));
  ck("width_four_input",raw.includes("(hW : 4 ≤ W)"));
  ck("current_canonical_input",raw.includes("(hcanon : Canonical (orbit 196 k) d W)"));
  eq("three_current_column_premises",[...raw.matchAll(/\(h([012]) : columnSum d W ([012]) = (\d+)\)/g)].map(x=>x.slice(1)),[["0","0","11"],["1","1","3"],["2","2","9"]]);
  ck("no_fourth_column_premise",!/\(h3\b|columnSum d W 3/.test(raw));
  ck("no_current_carry_or_extra_history_premise",!raw.slice(0,raw.indexOf(" :\n")).includes("carry"));
  ck("conclusion_width_seven",raw.includes("7 ≤ W ∧ ∃ r : Nat → Nat,"));
  ck("same_predecessor_clock",raw.includes("Canonical (orbit 196 (k-1)) r W"));
  ck("same_admissible_row",raw.includes("Admissible W (columnSum r W)"));
  ck("same_ng_mode",raw.includes("carry (columnSum r W) W = 0"));
  ck("same_next_width",raw.includes("nextWidth (columnSum r W) W = W"));
  ck("complete_all_column_join",raw.includes("(∀ i : Nat, i < W →\n        nextColumns (columnSum r W) W i = columnSum d W i)"));
  ck("prefix_5_11_14",raw.includes("[columnSum r W 0,columnSum r W 1,columnSum r W 2] = [5,11,14]"));
  ck("low_0011",raw.includes("carry (columnSum r W) 2,carry (columnSum r W) 3] = [0,0,1,1]"));
  ck("reflected_0110",raw.includes("carry (columnSum r W) (W-2),carry (columnSum r W) (W-3)] = [0,1,1,0]"));
  const tail="\n#print axioms "+C.endpoint+"\n\nend "+C.module+"\n";
  eq("whole_source_assembly",s,C.preamble+C.donors.map(x=>x.body).join("")+C.header+C.proof+tail);
  eq("whole_audit_assembly",a,"import "+C.module+"\n\n#print axioms "+fqn+"\n\nexample"+raw+":= "+fqn+" "+C.callers.join(" ")+"\n");
  for(const d of C.donors){
    eq("donor_"+d.name+"_exact_source",d.body,decl(I.donor_sources[d.key],d.name));
    eq("donor_"+d.name+"_exact_current",d.body,decl(s,d.name));
    ck("donor_"+d.name+"_private",d.body.startsWith("private "));
  }
  eq("same_NgCell_definition_across_donors",decl(I.donor_sources.eleven,"NgCell"),decl(I.donor_sources.two,"NgCell"));
  eq("same_NgCell_pending_donor",decl(I.donor_sources.eleven,"NgCell"),decl(I.donor_sources.main,"NgCell"));
  for(const [key,o] of Object.entries(I.origins)){
    const p=U.pin(I.donor_sources[key]),expected=o.source_origin;
    eq("source_"+key+"_bytes",p.bytes,expected.bytes);
    eq("source_"+key+"_sha256",p.sha256,expected.sha256);
    eq("source_"+key+"_git",p.git_blob_sha1,expected.git_blob);
  }
  const accepted=JSON.parse(I.acceptance_text);
  eq("saved_acceptance_pin",U.pin(I.acceptance_text),I.acceptance_origin.pin);
  eq("saved_acceptance_status",accepted.status,"TRANSCRIPT_VALID_FULL_NATIVE_RESULT");
  eq("saved_acceptance_passed",accepted.checks_passed,429);
  eq("saved_acceptance_failed",accepted.checks_failed,0);
  eq("saved_acceptance_run",accepted.identity.run_id,52032726183);
  for(const key of ["eleven","two"]){
    const o=I.origins[key],r=accepted.accepted.find(x=>x.module===o.module),p=U.pin(I.donor_sources[key]);
    ck("accepted_"+key+"_present",!!r);
    if(r){eq("accepted_"+key+"_source_bytes",r.source_bytes,p.bytes);eq("accepted_"+key+"_source_sha256",r.source_sha256,p.sha256);eq("accepted_"+key+"_three_PASS",r.stage_receipts.map(x=>x.status),["PASS","PASS","PASS"]);}
  }
  const mp=JSON.parse(I.main_peer_text);
  eq("pending_main_genuine_report_pin",U.pin(I.main_peer_text),I.main_peer_origin.pin);
  eq("pending_main_genuine_status",mp.status,"SOURCE_API_PASS_NATIVE_PENDING");
  eq("pending_main_source_origin",mp.source.commit,I.origins.main.source_origin.commit);
  eq("pending_main_source_sha256",mp.source.sha256,U.pin(I.donor_sources.main).sha256);
  ck("pending_main_no_native_inference",mp.native_acceptance===false);
  eq("reuse_status_seven_accepted_one_pending",I.reuse_status,{accepted_private_declarations:7,source_reviewed_native_pending_private_declarations:1,new_scalar_proofs:0,new_scalar_diagnostics:0});
  eq("current_activity_zero",I.activity,{lean_invocations:0,accepted_proof_replays:0,scalar_diagnostic_invocations:0,native_actions:0,original_endpoint_requests:0,binary_reads:0,ref_mutations:0});
  const p=C.proof;
  ck("width_four_current_reflection",p.includes("have hi : W-1-1 = 2 := by omega\n      rw [hi,h1,h2] at hs"));
  ck("single_actual_predecessor_selection",(p.match(/actual_predecessor k W d hk hcanon hW5/g)||[]).length===1);
  ck("complete_join_used_for_three_cells",[0,1,2].every(i=>p.includes("(hcols "+i+" (by omega)).trans h"+i)));
  ck("growing_outer_excluded",p.includes("growing_outer_at_most_ten (columnSum r L) L ha hg"));
  ck("width_identity_from_nextWidth",p.includes("simpa only [nextWidth,if_pos hng] using hstep"));
  ck("no_destructive_width_substitution",!/\bsubst\b/.test(p));
  ck("first_cell_accepted_eleven",p.includes("ng_cell (columnSum r L) L 0 0 0 11 ha"));
  ck("second_cell_accepted_specialization",p.includes("ng_cell (columnSum r L) L 1 0 1 3 ha"));
  ck("second_specialization_literals",p.includes("change columnSum r L 1 = 11 at hp1")&&p.includes("change carry (columnSum r L) (L-2) = 1 at hh2"));
  ck("third_cell_generic_specialization",p.includes("ng_cell (columnSum r L) L 2 1 1 9 ha"));
  ck("third_specialization_literals",p.includes("change columnSum r L 2 = 14 at hp2")&&p.includes("change carry (columnSum r L) (L-3) = 0 at hh3"));
  ck("width_five_same_index_explicit",p.includes("have hL5 : L = 5 := by omega")&&p.includes("have hl2n : carry (columnSum r L) 2 = 1 := hl2")&&p.includes("hl2n.symm.trans hsame"));
  ck("width_six_same_index_explicit",p.includes("have hL6 : L = 6 := by omega")&&p.includes("have hl3n : carry (columnSum r L) 3 = 1 := hl3")&&p.includes("hl3n.symm.trans hsame"));
  eq("two_explicit_false_eliminations",(p.match(/    cases hbad/g)||[]).length,2);
  ck("width_seven_from_bounds",p.includes("have hW7 : 7 ≤ W := by omega"));
  eq("all_eight_witness_fields_transported",(p.match(/simpa only \[hwidth\] using /g)||[]).length,8);
  for(const field of ["hprev","ha","hng","hstep","hcols","hprefix","hlow","hhigh"])ck("transport_"+field,p.includes("simpa only [hwidth] using "+field));
  eq("novelty_comment_count",I.novelty.comments_retrieved,205);
  eq("novelty_search_count",I.novelty.queries.length,3);
  ck("reservation_actual_readback",I.novelty.reservation_comment.id===8067752510&&I.novelty.reservation_comment.body.includes("R126 reserved continuation: actual [11,3,9]"));
  eq("fresh_provenance_reads_exact",I.provenance_reads.map(x=>x.exact),[true,true,true,true,true]);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-eleven-three-nine-author-checks-v1",status:failed.length?"FAIL":"SOURCE_STATIC_PASS_NATIVE_PENDING",checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,blockers:failed,scope:"Executed textual source/API, donor-identity, provenance and assembly checks. No Lean parsing, proof checking or scalar census.",activity:I.activity};
}
