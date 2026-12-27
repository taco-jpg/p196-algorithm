function verifyMirrorEighteenPacket(files,H) {
  const checks=[];
  const canon=H.canon, fp=H.fingerprint;
  const ck=(id,pass)=>checks.push({id,pass:!!pass});
  const J=p=>JSON.parse(files[p]);
  const recipe=J("AUTHOR_DATA_INPUT_RECIPE.json");
  for(const r of recipe.inputs){ck("input:"+r.path,typeof files[r.path]==="string"&&canon(fp(files[r.path]))===canon({bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode}));}
  const scope=J("SOURCE_SCOPE.json"),types=J("PUBLIC_TYPES.json"),manifest=J("SOURCE_MANIFEST.json"),composition=J("SOURCE_COMPOSITION.json");
  const sourceFile=manifest.files[0].file,auditFile=manifest.files[1].file,s=files[sourceFile],audit=files[auditFile];
  for(const r of manifest.files){ck("manifest:"+r.file,canon(fp(files[r.file]))===canon({bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1,mode:r.mode}));}
  ck("types_source_pin",canon(types.source)===canon(fp(s)));
  ck("types_audit_pin",canon(types.audit)===canon(fp(audit)));
  ck("source_type_literal",s.includes("theorem "+composition.public_endpoint+types.complete_source_type+composition.public_proof));
  ck("source_type_alias",types.full_type===types.complete_source_type);
  ck("audit_type_alias",types.full_literal_type===types.complete_literal_audit_type);
  ck("audit_type_literal",audit.includes("example"+types.complete_literal_audit_type+":= by"));
  ck("full_parent_source_type",files["reference/CurrentParentSource.lean.txt"].includes(types.complete_parent_source_type));
  ck("full_parent_audit_type",files["reference/CurrentParentAudit.lean.txt"].includes(types.complete_parent_literal_audit_type));
  const marker="columnSum d L 9 = 17 →\n";
  const split=t=>({intro:t.slice(0,t.indexOf(marker)+marker.length),conclusion:t.slice(t.indexOf(marker)+marker.length).trimEnd()});
  const ps=split(types.complete_parent_source_type),pa=split(types.complete_parent_literal_audit_type);
  ck("source_entire_parent_preserved",types.complete_source_type===ps.intro+"    (\n"+ps.conclusion+"\n    ) ∧\n    "+types.appendix+" ");
  ck("audit_entire_expanded_parent_preserved",types.complete_literal_audit_type===pa.intro+"    (\n"+pa.conclusion+"\n    ) ∧\n    "+types.appendix+" ");
  ck("source_audit_same_appendix",types.complete_source_type.endsWith(types.appendix+" ")&&types.complete_literal_audit_type.endsWith(types.appendix+" "));
  for(const name of ["NineteenSupport","NinePlateau","TwentiethMiddleRows"])ck("expanded_audit:"+name,!types.complete_literal_audit_type.includes(name));
  const telescope=types.public_telescope,binders=[];let depth=0,start=-1;
  for(let i=0;i<telescope.length;i++){if(telescope[i]==="("){if(depth===0)start=i+1;depth++;}else if(telescope[i]===")"){depth--;if(depth===0)binders.push(telescope.slice(start,i));}}
  const names=binders.map(x=>x.match(/^\s*([A-Za-z0-9_]+)\s*:/)?.[1]);
  ck("exact17_binders",canon(names)===canon(["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
  ck("fourteen_original_premises",names.filter(x=>x&&x.startsWith("h")).length===14);
  ck("five_outer_implications",(ps.intro.slice(telescope.length).match(/→/g)||[]).length===5);
  ck("original_scope_fields",scope.original_binders===17&&scope.original_premises===14&&scope.original_conclusion_implications===5&&scope.additional_public_premises===0);
  ck("no_new_public_premises",types.additional_public_premises===0&&canon(types.new_public_premises)===canon([]));
  ck("new_guard_Q22_eighteen",types.appendix.includes("Q (columnSum d L) L 22 = 18 →"));
  ck("preserved_same_frame",types.appendix.includes("Canonical (orbit 196 (t - 2)) a V")&&types.appendix.includes("Canonical (orbit 196 (t - 1)) p W")&&types.appendix.includes("nextColumns (columnSum a V) V i = columnSum p W i"));
  ck("exact_parent_import",canon([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===canon([composition.import]));
  ck("literal_audit_import",audit.startsWith("import "+scope.module+"\n"));
  ck("no_proof_placeholders",! /\b(sorry|admit|unsafe)\b/.test(s)&&!/^\s*(axiom|constant)\s/m.test(s));
  ck("source_axiom_print",s.includes("#print axioms "+composition.public_endpoint));
  ck("audit_axiom_print",audit.includes("#print axioms "+scope.module+"."+composition.public_endpoint));
  const made=composition.source_prefix+composition.copies.map(x=>x.text).join("")+"\n"+composition.scalar_private_copies.map(x=>x.text).join("\n")+"\n"+composition.project_private_proofs.map(x=>x.text).join("")+"theorem "+composition.public_endpoint+composition.public_type+composition.public_proof+composition.source_suffix;
  ck("complete_source_composition",made===s);
  const copies=J("EXACT_PRIVATE_COPIES.json").copies;
  ck("twelve_exact_copies",copies.length===12);
  for(const c of copies){const block=s.slice(c.current_char_start,c.current_char_end),provider=c.provider_commit===scope.historical_parent?files["reference/CurrentParentSource.lean.txt"]:files["reference/Mirror23Source.lean.txt"];ck("copy_hash:"+c.name,canon(fp(block))===canon(c.body_identity));ck("copy_provider:"+c.name,provider.includes(block));ck("copy_header:"+c.name,block.startsWith(c.current_header));}
  const fresh=J("NEW_LEMMA_BINDINGS.json");
  ck("new_counts",fresh.scalar_copies.length===3&&fresh.project_proofs.length===4);
  for(const c of fresh.scalar_copies){ck("scalar_private_copy:"+c.name,s.includes(c.private_current_text)&&c.private_current_text==="private "+c.scalar_public_text);ck("scalar_source_copy:"+c.name,files[c.source_file].includes(c.scalar_public_text));ck("scalar_public_pin:"+c.name,canon(fp(c.scalar_public_text))===canon(c.scalar_public_pin));}
  for(const c of fresh.project_proofs){const block=s.slice(c.current_char_start,c.current_char_end);ck("new_proof_pin:"+c.name,canon(fp(block))===canon(c.body_identity));ck("new_header:"+c.name,block.startsWith(c.header));}
  ck("shared_ancestor_exact",s.includes(files["early/SAME_MATCHED_A23.lean.txt"]));
  ck("shared_range",files["early/SAME_MATCHED_A23.lean.txt"].includes("(hP23low : 4 ≤ P 23) (hP23high : P 23 ≤ 9)"));
  ck("shared_existing_transfer_call",files["early/SAME_MATCHED_A23.lean.txt"].includes("matched_e_step A V 23 3 (P 23 - 3)"));
  const td=J("SOURCE_TERM_DELTA.json");let inv=s,fw=files[td.baseline_full_source_file];
  for(const op of td.operations){ck("term_unique_forward:"+op.name,fw.split(op.before).length===2);fw=fw.replace(op.before,op.after);}
  for(const op of [...td.operations].reverse()){ck("term_unique_inverse:"+op.name,inv.split(op.after).length===2);inv=inv.replace(op.after,op.before);}
  ck("term_full_forward",fw===s);ck("term_full_inverse",inv===files[td.baseline_full_source_file]);
  ck("term_public_unchanged",files[td.baseline_full_source_file].includes("theorem "+composition.public_endpoint+composition.public_type+composition.public_proof));
  const first=J("history/scalars/EXACT_FIRST_TERM_CORRECTION.json");let firstForward=files[first.baseline_file],firstInverse=files[first.current_file];
  for(const op of first.operations){ck("first_term_unique:"+op.name,firstForward.split(op.before).length===2);firstForward=firstForward.replace(op.before,op.after);}
  for(const op of [...first.operations].reverse())firstInverse=firstInverse.replace(op.after,op.before);
  ck("first_term_forward",firstForward===files[first.current_file]);ck("first_term_inverse",firstInverse===files[first.baseline_file]);
  const ac=J("AUDIT_LITERAL_CORRECTION.json");
  ck("literal_current_parent",ac.current_parent_commit===scope.parent.commit&&canon(fp(files[ac.current_parent_audit_file]))===canon(ac.current_parent_audit_pin));
  ck("literal_old_parent_preserved",canon(fp(files[ac.old_parent_audit_file]))===canon(ac.old_parent_audit_pin));
  ck("literal_old_target_preserved",canon(fp(files[ac.old_target_audit_file]))===canon(ac.old_target_audit_pin));
  ck("literal_current_target",canon(fp(audit))===canon(ac.current_target_audit_pin));
  const selected=J("SAVED_SCALAR_SELECTION.json"),saved=J(selected.provider_file);
  ck("saved_counts_unchanged",saved.predecessor_ports.length===100&&saved.forward_rows.length===39&&saved.future_ports.length===312&&saved.surviving_rows.length===26);
  ck("ten_rows_saved_selection",canon(selected.selected_surviving_rows)===canon(saved.surviving_rows.filter(x=>x.q22===18))&&selected.selected_surviving_rows.length===10);
  ck("fifteen_raw_rows_saved_selection",canon(selected.selected_forward_rows)===canon(saved.forward_rows.filter(x=>x.q22===18))&&selected.selected_forward_rows.length===15);
  ck("no_scalar_enumeration_rerun",selected.new_domain_enumerations===0);
  for(const r of selected.selected_surviving_rows){const target="(p = "+(r.u23-10)+" ∧ u = "+r.u23+" ∧ v = "+r.t23+" ∧ w = "+r.r23+" ∧ q = "+r.q23+" ∧\n      a = "+r.uh24+" ∧ b = "+r.th24+" ∧ c = "+r.rh24+")";ck("saved_row_literal:"+[r.u23,r.t23,r.r23,r.q23,r.uh24,r.th24,r.rh24].join(","),files["scalar/CurrentMirrorEighteenScalar.lean"].includes(target));}
  const graph=J("EXACT_SOURCE_CLOSURE.json"),old=J("reference/MIRROR_SOURCE_GRAPH.json");let pe=0,se=0;
  for(const [name,imports] of Object.entries(graph.graph)){for(const imp of imports){if(imp.startsWith("P196.")){pe++;ck("graph_resolves:"+name+":"+imp,Array.isArray(graph.graph[imp]));}else se++;}}
  ck("graph_counts",Object.keys(graph.graph).length===69&&pe===106&&se===5&&graph.total_nodes===69&&graph.project_edges===106&&graph.standard_edges===5);
  for(const [name,imports] of Object.entries(old.graph))ck("historical_graph_exact:"+name,canon(graph.graph[name])===canon(imports));
  ck("new_two_edges",canon(graph.graph[scope.module])===canon([composition.import])&&canon(graph.graph[composition.import])===canon([old.current_source?.module||"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirror"]));
  ck("historical_graph_basis",graph.basis.accepted_inputs===61&&graph.basis.pending_suppliers===7&&graph.basis.target_modules===1&&graph.new_native_admission===false);
  const ap=J("CURRENT_API_BINDINGS.json");
  for(const h of [...ap.core_primary_headers,...ap.project_primary_headers]){ck("primary_header:"+h.name,files[h.provider_file].includes(h.header)&&canon(fp(h.header))===canon(h.header_identity));}
  for(const d of ap.definitions)ck("primary_definition:"+d.name,files[d.provider_file].includes(d.definition)&&canon(fp(d.definition))===canon(d.identity));
  const ledger=J("EXECUTION_LEDGER.json");
  ck("two_distinct_failed_sources",ledger.attempts.length===2&&ledger.attempts[0].source_commit!==ledger.attempts[1].source_commit);
  for(let i=0;i<ledger.attempts.length;i++){const a=ledger.attempts[i];ck("failure:"+i,a.stages.length===1&&a.stages[0].stage==="compile"&&a.stages[0].returncode===124&&a.stages[0].timeout===true&&a.stages[0].log===""&&a.object===null);ck("same_scalar_limits:"+i,a.limits.cpu_seconds===60&&a.limits.wall_seconds===60&&a.limits.stack_bytes===67108864&&a.limits.address_space_bytes===8589934592&&a.limits.cpus===1);}
  ck("current_scalar_unexecuted",ledger.current_scalar_execution_count===0&&ledger.current_full_source_compilation_count===0);
  ck("no_extraneous_execution",ledger.official_replay_count===0&&ledger.imported_audit_execution_count===0&&ledger.Root_prior_scalar_reruns===0&&ledger.old_enumeration_reruns===0&&ledger.project_native===0&&ledger.original_provider_requests===0&&ledger.ref_mutations===0);
  const status=J("FINAL_STATUS.json");ck("source_only",status.compiled===false&&status.native_acceptance===false&&status.new_object===null&&status.independent_source_review===null&&status.Q22_18_excluded===false);
  ck("claim_exact",canon(J("ACTUAL_SOURCE_CLAIM.json"))===canon(scope.claim_snapshot));
  const failed=checks.filter(x=>!x.pass);
  return {schema:1,status:failed.length?"FAIL":"PASS_STRUCTURAL_DATA_ONLY",check_count:checks.length,failed:failed.length,checks};
}
