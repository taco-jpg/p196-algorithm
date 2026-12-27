(function checkThirteenSevenZero(I,U){
 const checks=[];const ck=(id,ok)=>checks.push({id,pass:ok===true});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(id,t,p)=>{const q=U.pin(t);for(const k of ["bytes","sha256","git_blob_sha1"])ck(id+"."+k,q[k]===p[k]);};
 const C=I.candidate,A=I.api,F=C.endpoint,N=F.split(".").at(-1);
 ck("schema",I.schema==="p196-thirteen-seven-zero-source-author-inputs-v1");
 pin("source",C.source,C.source_pin);pin("audit",C.audit,C.audit_pin);pin("raw_type",C.raw_type,C.raw_type_pin);pin("trimmed_type",C.raw_type.trim(),C.trimmed_type_pin);
 ck("source.full_assembly",C.source===C.preamble+C.donors.map(x=>x.text).join("")+C.header+C.proof+C.postamble);
 ck("source.only_foundation",eq([...C.source.matchAll(/^import\s+([^\n]+)/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 ck("source.no_placeholders",!(/\b(sorry|admit)\b|^axiom\s/m.test(C.source)));
 ck("source.no_by_contra",!(/\bby_contra\b/.test(C.source)));
 ck("source.sole_public",eq([...C.source.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]),[N]));
 ck("source.eight_private_declarations",[...C.source.matchAll(/^private (?:def|theorem)\b/gm)].length===8);
 ck("source.options",C.preamble.includes("set_option autoImplicit false")&&C.preamble.includes("set_option Elab.async false"));
 ck("audit.exact_scoped_prelude",C.audit.startsWith("import "+C.module+"\n\nopen DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\n\n"));
 ck("audit.sole_import",eq([...C.audit.matchAll(/^import\s+([^\n]+)/gm)].map(m=>m[1]),[C.module]));
 ck("audit.sole_axiom_print",eq([...C.audit.matchAll(/^#print axioms\s+([^\n]+)/gm)].map(m=>m[1]),[F]));
 ck("audit.sole_example",[...C.audit.matchAll(/^example\b/gm)].length===1);
 const sm="theorem "+N,si=C.source.indexOf(sm)+sm.length,ai=C.audit.indexOf("example")+7;
 const sr=C.source.slice(si,C.source.indexOf(":=",si)),ar=C.audit.slice(ai,C.audit.indexOf(":=",ai));
 ck("type.source_literal",sr===C.raw_type);ck("type.audit_literal",ar===C.raw_type);ck("type.raw_equality",sr===ar);ck("type.trimmed_equality",sr.trim()===ar.trim());
 ck("callers.nine",C.callers.length===9);ck("callers.order",eq(C.callers,["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
 ck("audit.direct_full_application",C.audit.slice(C.audit.indexOf(":=",ai)+2).trim()===F+" "+C.callers.join(" "));
 let depth=0,low=0;for(const c of sr){if(c==="(")depth++;if(c===")")depth--;low=Math.min(low,depth);}ck("type.parentheses",depth===0&&low===0);
 ck("type.raw_832",U.pin(sr).bytes===832);ck("type.trim_826",U.pin(sr.trim()).bytes===826);
 for(const f of ["raw_public_types","raw_expanded_types"])ck("api."+f,A[f][F]===sr);
 for(const f of ["full_public_types","full_expanded_types"])ck("api."+f,A[f][F]===sr.trim());
 ck("api.caller_vector",eq(A.argument_order[F],C.callers));ck("api.caller_count",A.explicit_argument_counts[F]===9);
 ck("api.full1",A.explicit_imported_types===1&&A.full_type_count===1);
 ck("api.paired_origins",A.source.commit===C.source_commit&&A.audit.commit===C.source_commit);
 ck("api.source_pin",eq({bytes:A.source.bytes,sha256:A.source.sha256,git_blob_sha1:A.source.git_blob_sha1},C.source_pin));
 ck("api.audit_pin",eq({bytes:A.audit.bytes,sha256:A.audit.sha256,git_blob_sha1:A.audit.git_blob_sha1},C.audit_pin));
 ck("api.required_flags",A.raw_public_and_audit_byte_identical===true&&A.full_expanded_audit_matches_public_type_byte_for_byte===true);
 ck("api.no_native",A.native_acceptance===false&&A.lean_parse_verified===false&&A.current_genuine_review===null);
 function decl(s,n){const re=new RegExp("^private (?:def|theorem) "+n+"\\b","m"),m=re.exec(s);if(!m)return null;const rest=s.slice(m.index);const after=/\n(?:private (?:def|theorem)|theorem) /g.exec(rest);return after?rest.slice(0,after.index+1):null;}
 ck("donors.eight",C.donors.length===8);
 for(const d of C.donors){const key=d.origin==="ThirteenSevenOneZeroObstruction"?"thirteen_source":"main_source",p=I.providers[key];ck("donor."+d.name+".origin_exact",decl(p.text,d.name)===d.text);ck("donor."+d.name+".candidate_exact",decl(C.source,d.name)===d.text);}
 ck("donor.NgCell_definitions_equal",decl(I.providers.thirteen_source.text,"NgCell")===decl(I.providers.main_source.text,"NgCell"));
 for(const [k,p] of Object.entries(I.providers)){pin("provider."+k,p.text,p.pin);ck("provider."+k+".path_hash",p.binding.entry.sha===p.pin.git_blob_sha1);ck("provider."+k+".path_commit",p.binding.commit===p.origin.commit);ck("provider."+k+".path_name",p.binding.path===p.origin.path);}
 for(const label of ["thirteen","main"]){const S=I.providers[label+"_source"],R=JSON.parse(I.providers[label+"_acceptance"].text),E=I.accepted_entries[label];const actual=R.accepted.find(x=>x.module===E.module);
  ck("acceptance."+label+".actual_record",eq(actual,E));ck("acceptance."+label+".source_sha",E.source_sha256===S.pin.sha256);ck("acceptance."+label+".source_bytes",E.source_bytes===S.pin.bytes);ck("acceptance."+label+".accepted",E.status==="STANDALONE_ACCEPTED_MODULE");ck("acceptance."+label+".three_pass",E.stage_receipts.length===3&&E.stage_receipts.every(x=>x.status==="PASS"));ck("acceptance."+label+".parser_zero",R.checks_failed===0&&R.transcript_valid===true);
 }
 ck("public_gap.old_third_one",I.providers.thirteen_source.text.includes("(h2 : columnSum d W 2 = 1) (h3 : columnSum d W 3 = 0)"));
 ck("public_gap.current_third_zero",sr.includes("(h2 : columnSum d W 2 = 0)"));
 ck("public_gap.no_fourth_premise",!sr.includes("(h3 :")&&!C.callers.includes("h3"));
 ck("same.positive_clock",sr.includes("(hk : 0 < k)"));
 ck("same.current_canonical",sr.includes("(hcanon : Canonical (orbit 196 k) d W)"));
 ck("same.input_width4",sr.includes("(hW : 4 ≤ W)"));
 ck("same.minimum_width6",sr.includes("6 ≤ W ∧ ∃ r : Nat → Nat,"));
 const fields=[
 "Canonical (orbit 196 (k-1)) r W",
 "Admissible W (columnSum r W)",
 "carry (columnSum r W) W = 0",
 "nextWidth (columnSum r W) W = W",
 "(∀ i : Nat, i < W →\n        nextColumns (columnSum r W) W i = columnSum d W i)",
 "[columnSum r W 0,columnSum r W 1,columnSum r W 2] = [6,13,9]",
 "[carry (columnSum r W) 0,carry (columnSum r W) 1,\n       carry (columnSum r W) 2,carry (columnSum r W) 3] = [0,0,1,1]",
 "[carry (columnSum r W) W,carry (columnSum r W) (W-1),\n       carry (columnSum r W) (W-2),carry (columnSum r W) (W-3)] = [0,1,1,1]"];
 for(let i=0;i<fields.length;i++)ck("same.full_field_"+(i+1),sr.includes(fields[i]));
 ck("proof.single_predecessor",C.proof.split("actual_predecessor k W d hk hcanon hW5").length===2);
 ck("proof.no_reselected_rows",!C.proof.includes("canonical_exists"));
 ck("proof.width4_actual_reflection",C.proof.includes("columnSum_symmetric d W 1")&&C.proof.includes("rw [hi,h1,h2] at hs"));
 ck("proof.growing_outer13_excluded",C.proof.includes("growing_outer_at_most_ten (columnSum r L) L ha hg")&&C.proof.includes("rw [ht0] at hsmall"));
 ck("proof.same_width_from_actual_edge",C.proof.includes("simpa only [nextWidth,if_pos hng] using hstep"));
 ck("proof.first_cell",C.proof.includes("(ng_cell (columnSum r L) L 0 0 0 13"));
 ck("proof.second_cell",C.proof.includes("(ng_cell (columnSum r L) L 1 0 1 7"));
 ck("proof.third_cell",C.proof.includes("(ng_cell (columnSum r L) L 2 1 1 0"));
 ck("proof.third_generic_zero_specialization",C.proof.includes("(columnSum r L 2) 0 (carry (columnSum r L) 3)"));
 ck("proof.third_normalized",C.proof.includes("change columnSum r L 2 = 9 at hp2")&&C.proof.includes("change carry (columnSum r L) (L-3) = 1 at hh3"));
 ck("proof.width5_same_center",C.proof.includes("have hi : L-1-2 = 2 := by omega")&&C.proof.includes("columnSum r L 2 = r 2 + r 2"));
 ck("proof.width5_odd9",C.proof.includes("rw [hp2] at hcenter\n    omega"));
 for(const h of ["hprev","ha","hng","hstep","hcols","hprefix","hlow","hhigh"])ck("proof.final_transport."+h,C.proof.includes("simpa only [hwidth] using "+h));
 ck("claim.no_false",!sr.includes("False"));
 ck("claim.no_global_application",!C.source.includes("Actual196OuterOneGlobal")&&!C.proof.includes("actual196_outer_one_tail"));
 ck("claim.no_closure",I.claim_limit.impossibility_claim===false&&I.claim_limit.backward_closed_component_claim===false);
 ck("roles.root_outline",I.authorship.symbolic_outline==="Root95");ck("roles.source_author",I.authorship.source==="R126");ck("roles.genuine_pending",I.authorship.current_genuine_review===null);
 ck("ownership.root_reservation",I.ownership.comment_id===8067764867&&I.ownership.root_scope.includes("[13,7,0]"));
 for(const [k,v] of Object.entries(I.activity))ck("activity."+k,v===0);
 ck("pair.commit",I.pair_metadata.sha===C.source_commit);ck("pair.parent",eq(I.pair_metadata.parents.map(p=>p.sha),[I.pair_parent.sha]));
 ck("pair.exact_two_source_additions",I.pair_delta.length===2&&I.pair_delta.every(x=>x.status==="added")&&eq(I.pair_delta.map(x=>x.path).sort(),[A.source.path,A.audit.path].sort()));
 for(const role of ["source","audit"]){const r=I.pair_readbacks[role];pin("readback."+role,r.content,C[role+"_pin"]);ck("readback."+role+".complete",r.content===C[role]&&r.full_readback_equal===true);ck("readback."+role+".path",r.binding.entry.sha===C[role+"_pin"].git_blob_sha1);}
 return {schema:"p196-thirteen-seven-zero-static-author-checks-v1",scope:"Source/API/exact-donor/actual-saved-receipt checks only; no Lean execution or scalar census",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,native_acceptance:false,lean_parse_verified:false};
})
