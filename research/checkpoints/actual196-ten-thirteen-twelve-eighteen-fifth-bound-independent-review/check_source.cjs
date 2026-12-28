"use strict";
function checkSource(input,H) {
 const checks=[];const check=(name,pass,detail)=>{const r={name,pass:pass===true};if(detail!==undefined)r.detail=detail;checks.push(r);};
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const eq=(a,b)=>canon(a)===canon(b),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const refs=Object.fromEntries(input.references.map(r=>[r.role,r])),T=r=>refs[r].content,J=r=>JSON.parse(T(r)),C=input.constants;
 check("unique_reference_roles",input.references.length===Object.keys(refs).length);
 for(const r of input.references){check("whole_reference:"+r.role,eq(H(r.content),pin(r)));check("immutable_reference:"+r.role,typeof r.commit==="string"?/^[0-9a-f]{40}$/.test(r.commit)&&typeof r.path==="string":typeof r.url==="string"&&r.url.endsWith("/"+r.git_blob));}
 const source=T("sources/TenThirteenTwelveEighteenFifthBound.lean.txt"),audit=T("sources/ImportedAudit.lean.txt"),api=J("API_BINDINGS.json"),binding=J("ACTUAL_SOURCE_BINDING.json"),status=J("SOURCE_STATUS.json"),raw=J("RAW_PUBLIC_TYPES.json"),reuse=J("UTILITY_REUSE.json"),author=J("author_checks/AUTHOR_REPORT.json");
 check("source_exact_pin",eq(H(source),{bytes:10440,sha256:"c13eac0458ba4249370db028e58c206b3b14e2dced531c0cb6cb0928f02064c6",git_blob:"ed612fc2fda29e847498d7a475fb591acb2bb796"}));
 check("audit_exact_pin",eq(H(audit),{bytes:1883,sha256:"d51d940a30a86ec879237641e47b12d07619da121b2e6f77c4fccba0c55a3ff4",git_blob:"6787bdea1b23acdfe772d8f2976b9a660013ad60"}));
 check("exact_foundation_prefix_imports",eq([...source.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 check("audit_import_only_current_module",eq([...audit.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),[C.module]));
 check("api_exact_imports",eq(api.imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 check("source_namespace",source.includes("namespace "+C.module+"\n")&&source.includes("end "+C.module+"\n"));
 for(const [label,body]of [["source",source],["audit",audit]]) {
  check("strict_autoimplicit:"+label,body.includes("set_option autoImplicit false"));
  check("strict_async:"+label,body.includes("set_option Elab.async false"));
  check("no_admitted_or_new_axiom:"+label,!/\b(sorry|admit|sorryAx|native_decide|unsafe)\b|^\s*(axiom|opaque)\s/m.test(body));
  check("no_linter_or_strict_flag_bypass:"+label,!/warningAsError\s+false|set_option\s+linter\.[^\n]*false|maxHeartbeats\s+0/.test(body));
  check("no_known_unavailable_tactic:"+label,!/\b(by_contra|norm_num)\b/.test(body));
 }
 const declarations=[...source.matchAll(/^(private\s+)?(def|theorem)\s+([A-Za-z_][A-Za-z_0-9]*)\b/gm)].map(m=>({private:!!m[1],kind:m[2],name:m[3],start:m.index,end:m.index+m[0].length}));
 const publicDecls=declarations.filter(d=>!d.private),privateDecls=declarations.filter(d=>d.private);
 const endpoints=publicDecls.map(d=>C.module+"."+d.name);
 check("exact_seventeen_declarations",declarations.length===17&&new Set(declarations.map(d=>d.name)).size===17);
 check("exact_fourteen_private_three_public",privateDecls.length===14&&publicDecls.length===3);
 check("exact_public_endpoint_order",eq(endpoints,api.endpoints)&&eq(endpoints,status.endpoints)&&eq(endpoints,raw.endpoints.map(x=>x.name)));
 const examples=[...audit.matchAll(/^example\b/gm)];
 check("exact_three_full_examples",examples.length===3);
 const fullPublic={},fullExpanded={},rawPublic={},rawExpanded={},expectedBytes=[229,242,227],expectedCalls=[["p","L","ha","hL","h0","h1","h2","h3"],["k","W","d","hcanon","hW","h0","h1","h2","h3"],["k","W","d","hcanon","hW","h0","h1","h2","h3"]];
 for(let i=0;i<publicDecls.length;i++){
  const d=publicDecls[i],e=endpoints[i],r=source.slice(d.end,source.indexOf(":=",d.end)),x=examples[i],a=audit.slice(x.index+x[0].length,audit.indexOf(":=",x.index+x[0].length));
  rawPublic[e]=r;rawExpanded[e]=a;fullPublic[e]=r.trim();fullExpanded[e]=a.trim();
  check("whole_raw_type_source_audit:"+e,r===a);
  check("raw_type_utf8_bytes:"+e,H(r).bytes===expectedBytes[i]);
  check("raw_registry_exact:"+e,raw.endpoints[i].raw_type===r&&eq(raw.endpoints[i].explicit_argument_order,expectedCalls[i]));
  check("api_caller_order:"+e,eq(api.argument_order[e],expectedCalls[i])&&api.explicit_argument_counts[e]===expectedCalls[i].length);
  check("api_caller_record:"+e,api.calls[e].name===e&&eq(api.calls[e].args,expectedCalls[i]));
  const end=i+1<examples.length?examples[i+1].index:audit.indexOf("#print axioms");
  const block=audit.slice(x.index,end);
  check("literal_audit_call:"+e,block.includes("  exact "+e+" "+expectedCalls[i].join(" ")+"\n"));
  check("width_guard_present:"+e,r.includes(i===0?"(hL : 5 ≤ L)":"(hW : 5 ≤ W)"));
 }
 for(const [name,map]of Object.entries({full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded})){
  check("complete_api_map:"+name,eq(api[name],map));
  check("complete_actual_binding_map:"+name,eq(binding[name],map));
  check("complete_author_map:"+name,eq(author[name],map));
 }
 check("explicit_import_count_three",api.explicit_imported_types===3&&typeof api.explicit_imported_types==="number");
 check("exact_source_and_audit_origin_strings",api.source_origin===C.core&&api.audit_origin===C.core);
 check("complete_source_entry",api.source.path===C.prefix+"/sources/TenThirteenTwelveEighteenFifthBound.lean.txt"&&eq(pin(api.source),H(source)));
 check("complete_audit_entry",api.audit.path===C.prefix+"/sources/ImportedAudit.lean.txt"&&eq(pin(api.audit),H(audit)));
 check("binding_source_snapshot",binding.reviewed_commit===C.core&&binding.module===C.module);
 for(const [name,body]of [["source",source],["audit",audit]])check("full_axiom_prints:"+name,eq([...body.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),endpoints));
 check("twelve_literal_donors",reuse.donors.length===12&&new Set(reuse.donors.map(d=>d.name)).size===12);
 check("only_two_new_private_lemmas",eq(privateDecls.filter(d=>!reuse.donors.some(u=>u.name===d.name)).map(d=>d.name),["ng_zero_one_twelve","ng_one_zero_eighteen"]));
 for(const d of reuse.donors){
  const role=d.source_commit==="b30f67d84b8745f0c375d73d4712bcfabd19094e"?"donor:b30f":"donor:upper867",donor=refs[role];
  check("exact_donor_origin:"+d.name,donor.commit===d.source_commit&&donor.path===d.source_path);
  const literal=donor.content.slice(d.start_character,d.end_character);
  check("complete_donor_slice_pin:"+d.name,eq(H(literal),d.pin));
  check("one_literal_copy:"+d.name,source.split(literal).length-1===1);
 }
 const ngDonor=reuse.donors.find(d=>d.name==="NgCell"),ngLiteral=T("donor:b30f").slice(ngDonor.start_character,ngDonor.end_character);
 check("upper_helper_same_NgCell_definition",T("donor:upper867").includes(ngLiteral));
 const b30fG=J("donor:b30f:genuine"),upperG=J("donor:upper867:genuine");
 check("b30f_whole_genuine_current_source",b30fG.schema==="p196-independent-source-api-review-v1"&&b30fG.status==="SOURCE_API_PASS_NATIVE_PENDING"&&b30fG.reviewed_commit==="b30f67d84b8745f0c375d73d4712bcfabd19094e");
 check("upper867_whole_genuine_current_source",upperG.schema==="p196-independent-source-api-review-v1"&&upperG.status==="SOURCE_API_PASS_NATIVE_PENDING"&&upperG.reviewed_commit==="867bec28be7311526e5e9fccbe0543244bdecf54");
 const scalarOne=source.slice(source.indexOf("private theorem ng_zero_one_twelve"),source.indexOf("private theorem ng_one_zero_eighteen"));
 check("new_scalar_twelve_exact_ports",scalarOne.includes("(h : NgCell x 0 1 12 a b)")&&scalarOne.includes("x = 16 ∧ a = 1 ∧ b = 0"));
 check("new_scalar_twelve_all_assumptions",scalarOne.includes("rcases h with ⟨hx,ha,hb,hl,hh,he⟩")&&scalarOne.includes("refine ⟨?_,?_,?_⟩ <;> omega"));
 const scalarTwo=source.slice(source.indexOf("private theorem ng_one_zero_eighteen"),source.indexOf("/-- The SAME incoming"));
 check("new_scalar_eighteen_exact_ports",scalarTwo.includes("(h : NgCell x 1 0 18 a b)")&&scalarTwo.includes("x = 8 ∧ a = 0 ∧ b = 1"));
 check("new_scalar_eighteen_all_assumptions",scalarTwo.includes("rcases h with ⟨hx,ha,hb,hl,hh,he⟩")&&scalarTwo.includes("refine ⟨?_,?_,?_⟩ <;> omega"));
 const physical=source.slice(publicDecls[0].start,publicDecls[1].start),actual=source.slice(publicDecls[1].start,publicDecls[2].start),width=source.slice(publicDecls[2].start,source.indexOf("end "+C.module));
 const portFrames=[
  ["incoming00", "ng_cell p L 0 0 0 10 ha (by omega) hng rfl hh0 h0"],
  ["second00","ng_cell p L 1 0 0 13 ha (by omega) hng hl1 hh1' h1"],
  ["third01","ng_cell p L 2 0 1 12 ha (by omega) hng hl2 hh2' h2"],
  ["fourth10","ng_cell p L 3 1 0 18 ha (by omega) hng hl3 hh3 h3"],
  ["fifth01","ng_cell p L 4 0 1 (nextColumns p L 4)\n    ha (by omega) hng hl4 hh4 rfl"]
 ];
 for(const [name,frame]of portFrames)check("same_incoming_cell:"+name,physical.includes(frame));
 check("physical_final_upper_same_cell",physical.includes("exact ng_zero_one_emission_le_seventeen _ _ _ _ hc4"));
 check("physical_growth_exclusion_first_two_same_columns",physical.includes("ten_thirteen_forces_nongrowing p L ha (by omega) h0 h1"));
 check("actual_same_predecessor_canonical",actual.includes("obtain ⟨p,L,hp,ha,hL,hnext,hjoin⟩ := actual_predecessor\n    k W d (actual_positive_clock k W d hcanon hW) hcanon hW"));
 check("actual_growth_exclusion_same_first_two",actual.includes("ten_thirteen_forces_nongrowing (columnSum p L) L ha hL\n    ((hjoin 0 (by omega)).trans h0) ((hjoin 1 (by omega)).trans h1)"));
 check("actual_width_equality_exact_zero_carry",actual.includes("have hLW : L = W := by\n    simpa only [nextWidth,if_pos hng] using hnext\n  subst L"));
 check("width_join_before_fifth",actual.indexOf("have hLW")<actual.indexOf("have hbound")&&actual.indexOf("subst L")<actual.indexOf("hjoin 4"));
 check("actual_physical_bound_same_canonical_word",actual.includes("(columnSum p W) W ha hW")&&[0,1,2,3].every(i=>actual.includes("((hjoin "+i+" (by omega)).trans h"+i+")")));
 check("actual_final_same_column_transport",actual.includes("rw [hjoin 4 (by omega)] at hbound\n  exact hbound"));
 check("width8_same_current_admissibility",width.includes("NormalizationBridge.canonical_admissible (orbit 196 k) d W hcanon"));
 check("width8_exact_reflection",width.includes("have hs : columnSum d W 3 = columnSum d W 4 := by\n    simpa only [h8,Nat.reduceSub] using ha.2.2.2.1 3 (by omega)"));
 check("width8_same_actual_bound",width.includes("actual196_ten_thirteen_twelve_eighteen_fifth_le_seventeen\n    k W d hcanon hW h0 h1 h2 h3"));
 check("width8_contradiction",width.includes("rw [← hs,h3] at hbound\n  exact (by decide : ¬ (18 ≤ 17)) hbound"));
 const foundation=T("supplier:foundation"),prefix=T("supplier:prefix-supplier");
 check("foundational_width_definition",foundation.includes("def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1"));
 check("foundational_reflection_and_center_parity",foundation.includes("(∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
 check("canonical_admissibility_supplier",foundation.includes("theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)")&&foundation.includes("Admissible L (columnSum d L)"));
 check("all_columns_next_representation_supplier",foundation.includes("theorem representation_next")&&foundation.includes("∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i"));
 check("clock_width_supplier",prefix.includes("numeric196_width_bounds")||foundation.includes("numeric196_width_bounds"));
 check("strict_admission_numeric_and_origin_guards",T("supplier:strict-admission-adapter").includes('type(reviewed["explicit_imported_types"]) is int')&&T("supplier:strict-admission-adapter").includes('all(value == expected_commit for value in values)'));
 check("source_status_no_native",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.native_acceptance===false&&status.original196_status==="UNDECIDED");
 check("no_global_or_whole_row_claim",T("MATHEMATICS.md").includes("No entire-row obstruction or global P196 result is claimed"));
 check("author57_separately_attributed",author.checks_passed===57&&author.checks_failed===0&&author.independent_approval===false&&author.native_acceptance===false);
 check("author_no_diagnostic_rerun",author.operations.diagnostic_reruns===0&&author.operations.old_proof_replays===0&&author.operations.native_processes===0);
 const meta=input.metadata;
 for(const name of ["core","binding","final"]){const m=meta[name],segments=C.prefix.split("/");let sha=m.commit.tree.sha;
  check("actual_metadata_not_truncated:"+name,m.tree.truncated===false);
  check("actual_path_depth:"+name,m.chain.length===segments.length);
  for(let i=0;i<m.chain.length;i++){const e=m.chain[i];check("actual_path_chain:"+name+":"+i,e.parent_tree===sha&&e.path===segments[i]&&e.type==="tree"&&e.mode==="040000");sha=e.sha;}
  check("actual_subtree:"+name,sha===m.subtree&&m.tree.sha===m.subtree);
 }
 check("actual_source_commit",meta.core.commit.sha===C.core&&meta.core.commit.tree.sha==="0cc9c8f0ac061073c9e8292660223631b3767309");
 check("actual_binding_parent",meta.binding.commit.sha===C.binding&&eq(meta.binding.commit.parents.map(p=>p.sha),[C.core]));
 check("actual_author_final",meta.final.commit.sha===C.author_final&&meta.final.commit.tree.sha==="5e0d2e0598257bf62f388b31ef6bf3937d78734a");
 const core=meta.core.tree.tree.filter(e=>e.type==="blob"),bound=meta.binding.tree.tree.filter(e=>e.type==="blob"),final=meta.final.tree.tree.filter(e=>e.type==="blob");
 check("exact_six_core_eight_bound_sixteen_final_files",core.length===6&&bound.length===8&&final.length===16);
 for(const e of core)check("actual_source_leaf:"+e.path,refs[e.path]&&e.mode==="100644"&&e.size===refs[e.path].bytes&&e.sha===refs[e.path].git_blob);
 check("binding_additive_only",core.every(e=>bound.some(b=>b.path===e.path&&b.sha===e.sha&&b.size===e.size))&&eq(bound.filter(b=>!core.some(e=>e.path===b.path)).map(e=>e.path).sort(),["ACTUAL_SOURCE_BINDING.json","API_BINDINGS.json"]));
 for(const e of bound)check("actual_bound_leaf:"+e.path,refs[e.path]&&e.mode==="100644"&&e.size===refs[e.path].bytes&&e.sha===refs[e.path].git_blob);
 check("final_preserves_all_eight_source_binding_leaves",bound.every(e=>final.some(f=>f.path===e.path&&f.sha===e.sha&&f.size===e.size)));
 for(const role of ["author_checks/INPUTS.json","author_checks/AUTHOR_REPORT.json","author_checks/PUBLICATION_READBACK.json"]){const e=final.find(f=>f.path===role);check("actual_author_document:"+role,!!e&&e.sha===refs[role].git_blob&&e.size===refs[role].bytes);}
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-native117-fifth-bound-source-api-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(x=>x.name),full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,operations:{scalar_enumerations:0,old_scalar_suite_replays:0,author_suite_replays:0,native_processes:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0}};
}
module.exports={checkSource};
