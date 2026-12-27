"use strict";
/* Current single-line source correction DATA. No historical or native execution. */
function verifyFifteenZeroCorrection(files,H) {
 const checks=[],seen=new Set(),J=p=>JSON.parse(files[p]),same=(a,b)=>H.canon(a)===H.canon(b);
 const check=(name,pass)=>{if(seen.has(name))throw Error("duplicate check "+name);seen.add(name);checks.push({name,passed:!!pass});};
 const base="inputs/current/",sp="draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirrorFifteenExclusion.lean.txt";
 const source=files[base+sp],before=files[base+"prior/EXACT_SOURCE.lean.txt"],audit=files[base+"draft/FullTypeAudit.lean.txt"],d=J(base+"SHARED_REWRITE_CORRECTION.json"),p=J(base+"prior/GENUINE_SOURCE_REVIEW.json");
 const raw=J("evidence/CANDIDATE_COMMIT.json"),tree=J("evidence/CANDIDATE_PACKET.json"),delta=J("evidence/CANDIDATE_DELTA.json"),diag=J(base+"evidence/ACTUAL_SHARED_DIAGNOSTIC.json");
 check("candidate.commit",raw.sha==="822a0f972651c8160dda7b38548804953caaa597");
 check("candidate.tree",raw.tree.sha==="a8180b1831860cf4533b427442bf016adf8c9b11");
 check("candidate.two_ordered_parents",same(raw.parents.map(x=>x.sha),["a4ab3021f1a41780a8aee8798ffe35fcbc80847e","541caa067baaa512d9b591fb93fa75de27248ca8"]));
 check("packet.complete",tree.sha==="a36f08c0642a3b13c76cf2786b0b8ff454db66b2"&&tree.truncated===false&&tree.tree.filter(x=>x.type==="blob").length===7);
 const paths=["README.md","SHARED_REWRITE_CORRECTION.json",sp,"draft/FullTypeAudit.lean.txt","evidence/ACTUAL_SHARED_DIAGNOSTIC.json","prior/EXACT_SOURCE.lean.txt","prior/GENUINE_SOURCE_REVIEW.json"];
 for(const path of paths){const fp=H.fingerprint(files[base+path]),r=tree.tree.find(x=>x.path===path);check("whole_current."+path,!!r&&fp.bytes===r.size&&fp.git_blob_sha1===r.sha&&fp.mode===r.mode);}
 check("delta.exact_seven_additions",delta.files.length===7&&delta.files.every(x=>x.status==="added")&&same(delta.files.map(x=>x.filename).sort(),paths.map(x=>"research/checkpoints/f86-middle-eleven-twelve-ten-fifteen-zero-normalization-source-20261225/"+x).sort()));
 check("source.exact",same(H.fingerprint(source),d.source)&&d.source.bytes===37086&&d.source.sha256==="87917384edcf7c5bc9bad9135d13346a26dd5e647f59b3ef42a7da83b1d49c51");
 check("prior.source_exact",same(H.fingerprint(before),d.prior_source)&&d.prior_source.bytes===37079&&d.prior_source.sha256==="29a07158b5631caa9ef82b3fa22726ac9de5085c4a1917eba6f016270b575a55");
 check("audit.exact",same(H.fingerprint(audit),d.audit)&&d.audit.bytes===26901&&d.audit.sha256==="608ab80afc52588ce5e5629a05a715da5ad4353099cb2a40a966027c3e9722a1");
 check("patch.exact_old_line",d.before==="rw [cl21, Nat.add_zero, ch22] at he");
 check("patch.exact_new_line",d.after==="simp only [cl21, Nat.add_zero, ch22] at he");
 check("patch.unique_forward",before.split(d.before).length===2);
 check("patch.unique_inverse",source.split(d.after).length===2);
 check("patch.whole_forward",before.replace(d.before,d.after)===source);
 check("patch.whole_inverse",source.replace(d.after,d.before)===before);
 check("patch.seven_byte_difference",H.fingerprint(source).bytes-H.fingerprint(before).bytes===7);
 const decls=s=>[...s.matchAll(/^(?:private\s+)?(?:theorem|lemma|def|abbrev)\s+([^\s]+)/gm)].map((m,i,a)=>({name:m[1],start:m.index,text:s.slice(m.index,a[i+1]?.index||s.length)}));
 const oldDecls=decls(before),newDecls=decls(source);
 check("declarations.count",oldDecls.length===13&&newDecls.length===13);
 check("declarations.names",same(oldDecls.map(x=>x.name),newDecls.map(x=>x.name)));
 for(let i=0;i<oldDecls.length;i++){
  const b=oldDecls[i],a=newDecls[i],signature=x=>x.text.slice(0,x.text.indexOf(":="));
  check("declaration.header."+b.name,signature(a)===signature(b));
  check("declaration.body."+b.name,b.name==="fifteen_future23_exclusion"?b.text.replace(d.before,d.after)===a.text:b.text===a.text);
 }
 const changed=newDecls.find(x=>x.name==="fifteen_future23_exclusion"),pub=newDecls[newDecls.length-1],oldpub=oldDecls[oldDecls.length-1];
 check("patch.private_scope",changed.text.split(d.after).length===2&&pub.name===p.endpoint.split(".").pop());
 check("public.complete_suffix",pub.text===oldpub.text);
 check("imports.prefix_unchanged",source.slice(0,newDecls[0].start)===before.slice(0,oldDecls[0].start));

 check("prior.genuine_identity",H.fingerprint(files[base+"prior/GENUINE_SOURCE_REVIEW.json"]).sha256==="16f745a6fd49b902e9f901e4fd42e8ca14013e45f3bb855bcb346fa8e7be08b1");
 check("prior.genuine_candidate",p.candidate.commit===d.prior_candidate&&d.prior_candidate==="a4ab3021f1a41780a8aee8798ffe35fcbc80847e"&&d.prior_genuine_review==="47aa385e473845e89c3f66008094bc9281556fe1");
 check("prior.genuine_status",p.schema===1&&p.status==="PASS_UNCOMPILED");
 check("prior.readback_identity",H.fingerprint(files["authority/PRIOR_SOURCE_READBACK.json"]).sha256==="9960a47a4c044c77c135b7fe6c25c6e65cd9ceb85280475ec0bfa8b2faeb36ac");
 check("public.complete_source_type",source.includes(p.complete_source_type)&&p.complete_source_type===p.full_type);
 check("public.expanded_literal_audit",audit.includes(p.complete_literal_audit_type)&&p.complete_literal_audit_type===p.full_literal_type);
 check("public.telescope",source.includes(p.public_telescope));
 check("public.original_17_14_5",p.original_binders===17&&p.original_premises===14&&p.conclusion_implications===5&&p.original_conclusion_implications===5&&d.original_binders===17&&d.original_premises===14&&d.conclusion_implications===5);
 check("public.no_added_premises",p.additional_public_premises===0&&same(p.new_public_premises,[]));
 check("public.entire_parent_retained",p.whole_prior_conclusion_preserved===true&&d.full_public_type_unchanged===true);
 check("audit.unchanged_prior_approval",p.audit.sha256===d.audit.sha256&&p.audit.bytes===d.audit.bytes);
 check("graph.frozen_inherited_scope",p.scope.total_nodes===68&&p.scope.project_edges===105&&p.scope.standard_edges===5&&p.scope.frozen_source_basis===true);
 check("diagnostic.complete_origin",files[base+"evidence/ACTUAL_SHARED_DIAGNOSTIC.json"]===files["authority/ACTUAL_DIAGNOSTIC_ORIGIN.json"]);
 check("diagnostic.origin_locator",d.diagnostic.commit==="541caa067baaa512d9b591fb93fa75de27248ca8"&&d.diagnostic.path==="prior/FAILED_STAGE.json");
 check("diagnostic.actual_compile_failure",diag.stage==="compile"&&diag.returncode===1&&diag.seconds===5.194676162000178);
 check("diagnostic.log_hash",H.fingerprint(diag.log).sha256===diag.log_sha256&&diag.log_sha256==="73e8a4db005a2605671f28ebc52d866bc5e8bee0352e058a28079d50d504cb2d");
 check("diagnostic.exact_rewrite_error",diag.log.includes("SeventeenFuture24.lean:183:8: error: tactic 'rewrite' failed")&&diag.log.includes("he : nextColumns C (L + 1) 21 = (C 21 + 0) % 10")&&diag.log.includes("⊢ C 21 % 10"));
 check("diagnostic.other_errors_preserved",diag.log.includes("SeventeenFuture24.lean:222:5: error: unknown tactic")&&diag.log.includes("sorryAx"));
 check("diagnostic.distinct_q22_17",diag.log.includes("h22 : q 22 = 17")&&changed.text.includes("(h22 : q 22 = 15)"));
 check("diagnostic.no_fifteen_failure_claim",d.diagnostic.observation_scope.includes("not a new Fifteen full-endpoint failure"));
 check("local.same_zero_fact",changed.text.includes("have cl21 : carry C 21 = 0 := by"));
 check("local.same_high_cut_fact",changed.text.includes("have ch22 : carry C ((L + 1) - 22) ="));
 check("local.same_emission",changed.text.includes("have he := row_ng C (L + 1) 21 hC (by omega) hC0\n    simp only [cl21, Nat.add_zero, ch22] at he\n    rw [← he]\n    exact hsmall 21 (by omega)"));
 check("qualification.source_only",d.full_endpoint_compiled===false&&d.P196==="UNDECIDED");
 const failed=checks.filter(x=>!x.passed);
 return {schema:1,status:failed.length?"FAIL_BOUNDED_FIFTEEN_ZERO_CORRECTION_DATA":"PASS_BOUNDED_FIFTEEN_ZERO_CORRECTION_DATA",check_count:checks.length,failed,checks,scope:"One current private zero-normalization line and exact retained public/audit/source boundary.",execution:{historical_suite_reruns:0,Lean:0,native:0,original_provider:0,controller:0,codec:0,original_verifier:0}};
}
