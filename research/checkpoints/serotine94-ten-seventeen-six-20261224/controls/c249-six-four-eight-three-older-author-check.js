(function checkSixFourEight(I,U,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass});
 const id=(raw,p)=>typeof raw==="string"&&U.git(raw)===p.blob&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256;
 const norm=x=>x.replace(/\s+/g," ").trim();
 const s=I.source.raw,a=I.audit.raw,c=I.conservation,p=c.source_parts,ds=H.declarations(s),pub=ds.filter(d=>d.header.startsWith("theorem ")),priv=ds.filter(d=>d.header.startsWith("private theorem "));
 ok("new_source_identity",id(s,I.source.pin));
 ok("new_audit_identity",id(a,I.audit.pin));
 ok("both_complete_readbacks",I.source.status==="FULL_READBACK_EXACT"&&I.audit.status==="FULL_READBACK_EXACT");
 ok("whole_old_source_identity",id(c.complete_donor_source.raw,c.complete_donor_source.pin));
 ok("whole_old_audit_identity",id(c.complete_donor_audit.raw,c.complete_donor_audit.pin));
 ok("whole_old_source_partition",Object.values(c.old_source_parts).join("")===c.complete_donor_source.raw);
 ok("whole_new_source_partition",Object.values(p).join("")===s);
 ok("one_public_full15",pub.length===1&&pub[0].header===I.interface.complete_header&&H.inputs(pub[0].header).length===15);
 ok("all15_ordered_inputs",U.eq(H.inputs(pub[0].header),["y","z","u","v","LY","LZ","LU","LV","haZ","haU","haV","zy","uz","vu","prefixData"]));
 ok("fixed_prefix_false_result",pub[0].header.endsWith("(prefixData : Prefix y LY 6 4 8) : False"));
 ok("no_added_fourth_clock_fit_or_bit",!/\b(Canonical|clock|fourth|fit|bit|B)\b/.test(pub[0].header));
 ok("same_three_edge_orientations",["zy : PhysicalStep z y LZ LY","uz : PhysicalStep u z LU LZ","vu : PhysicalStep v u LV LU"].every(x=>pub[0].header.includes(x)));
 ok("eleven_private_no_new_scalar",priv.length===11&&ds.length===12&&c.literal_helpers.length===11);
 for(const x of c.literal_helpers){
  const d=priv.find(d=>d.name===x.name),old=H.declarations(c.complete_donor_source.raw).find(d=>d.name===x.name);
  ok("literal_private_"+x.name,!!d&&!!old&&d.raw===x.complete_text&&old.raw===x.complete_text&&id(x.complete_text,x.pin)&&d.header===x.complete_header);
 }
 ok("all7502_helper_bytes_literal",U.bytes(p.helpers)===7502&&p.helpers===c.old_source_parts.helpers&&p.helpers===c.literal_helpers.map(x=>x.complete_text).join(""));
 const t=c.public_transformation;
 let f=t.old,forward=true;for(const op of t.operations){if(f.slice(op.offset_utf16,op.offset_utf16+op.before.length)!==op.before||U.bytes(op.before)!==op.before_utf8||U.bytes(op.after)!==op.after_utf8)forward=false;f=f.slice(0,op.offset_utf16)+op.after+f.slice(op.offset_utf16+op.before.length);}
 let b=t.new,back=true;for(const op of t.operations.slice().reverse()){if(b.slice(op.offset_utf16,op.offset_utf16+op.after.length)!==op.after)back=false;b=b.slice(0,op.offset_utf16)+op.before+b.slice(op.offset_utf16+op.after.length);}
 ok("whole_eight_span_forward_inverse",t.operations.length===8&&forward&&back&&f===t.new&&b===t.old&&id(t.old,t.old_pin)&&id(t.new,t.new_pin));
 ok("old_and_new_public_proofs_join",t.old===c.old_source_parts.main&&t.new===p.main);
 const oldpub=H.declarations(c.complete_donor_source.raw).find(d=>d.header.startsWith("theorem "));
 ok("old_full17_distinct",H.inputs(oldpub.header).length===17&&oldpub.header.includes("Prefix y LY 6 4 (4 + 5 * B)"));
 ok("exact_two_removed_formal_inputs",U.eq(H.inputs(oldpub.header).filter(x=>x!=="B"&&x!=="bit"),H.inputs(pub[0].header)));
 const ah=a.slice(a.indexOf("example\n"),a.indexOf(" := by")).trimEnd();
 ok("complete_audit_type",ah===I.interface.audit_complete_header&&norm(ah.replace(/^example/,"theorem "+I.interface.name))===norm(pub[0].header));
 ok("full15_audit_input_order",U.eq(H.inputs(ah),I.interface.outer_explicit_inputs));
 ok("ordered_application",a.includes("  exact "+I.interface.ordered_application+"\n"));
 ok("qualified_check",a.includes("#check @"+I.interface.qualified_name));
 ok("qualified_axioms_query",a.includes("#print axioms "+I.interface.qualified_name));
 ok("single_audit_example",(a.match(/^example\b/gm)||[]).length===1);
 ok("literal_source_options",U.eq([...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]),["set_option autoImplicit false","set_option Elab.async false"]));
 ok("no_unchecked_proof_or_resource_override",!/\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque|unsafe)\b|set_option (maxHeartbeats|maxRecDepth|linter)/m.test(s));
 ok("target_admissible_same_edge",p.main.includes("physical_step_admissible z y LZ LY haZ zy"));
 ok("target_width3_symmetry_exclusion",p.main.includes("have fitY : 4 ≤ LY")&&p.main.includes("have same : y 0 = y 2")&&p.main.includes("have thirdY := prefixData.2.2.2"));
 ok("target_fit_before_maps",p.main.indexOf("have fitY")<p.main.indexOf("(zy.2 0"));
 ok("first_source_fit_same_width_map",p.main.includes("source_fit_three z y LZ LY zy fitY"));
 ok("head6_second4_growth_excluded",p.main.includes("small_second_nongrowing z LZ 6 4 haZ fitZThree"));
 ok("same_even_inverse_first_two",p.main.includes("physical_even_head_second z y LZ LY 3 2 0 haZ zy prefixData.1"));
 ok("third_fixed_eight_inverse",p.main.includes("have thirdForm : y 2 = 2 * 4 + 0")&&p.main.includes("physical_zero_ports_third z y LZ LY 4 0\n    haZ zy fitY nongrowingZ lowTwoZ highTwoZ (by decide) thirdForm"));
 ok("same_next_emitted_third4",p.main.includes("have thirdU : nextColumns u LU 2 = 4")&&p.main.includes("(uz.2 2 (by omega)).symm.trans thirdZ.1"));
 ok("nongrowing_branch_byte_literal",p.main.slice(p.main.indexOf("  · have zero"),p.main.indexOf("  · have growingU"))===t.old.slice(t.old.indexOf("  · have zero"),t.old.indexOf("  · have growingU")));
 ok("same_older_head_one_bound",p.main.includes("one_head_second_le_ten v LV haV fitV headV")&&p.main.includes("(vu.2 1 (by omega)).symm.trans second.1"));
 ok("accepted_bound_called_once",(s.match(/\bone_head_second_le_ten\b/g)||[]).length===1);
 ok("growing_first_two_reused",p.main.includes("growing_three_second_two_scalar (u 1)")&&p.main.includes("next_column_overflow_interior u LU 2"));
 ok("growing_third_equation_fixed",p.main.includes("have out2 : 4 + 10 * carry u 3 = u 2 + 10"));
 ok("same_unbounded_delayed_lower",p.main.includes("exact growing_nine_delay_not_small (u 2) (carry u 3) 4\n      (by decide) low2 out2"));
 ok("no_free_B_in_new_public_body",!/\bB\b/.test(p.main));
 const names=new Set(I.context.map(r=>r.module)),edges=[],external=[];
 for(const r of I.context){
  ok("context_source_identity_"+r.module,id(r.complete_text,r.pin));
  const imp=[...r.complete_text.matchAll(/^import\s+([^\s]+)/gm)].map(x=>x[1]);ok("context_imports_"+r.module,U.eq(imp,r.direct_imports));
  for(const dep of imp)(names.has(dep)?edges:external).push({from:r.module,to:dep});
 }
 ok("complete_minimal_five_five",I.context.length===5&&edges.length===5&&U.eq(edges,I.graph.edges)&&U.eq(external,I.graph.external_edges)&&U.eq([...names],I.graph.nodes));
 ok("whole_original_basis_inverse",U.eq(I.context.slice(0,4),c.whole_original_basis)&&c.whole_original_record_hashes.every((x,i)=>x.module===I.context[i].module&&x.record_sha256===U.sha256(U.canonical(I.context[i]))));
 ok("sole_new_record",U.eq(I.context[4],c.new_record)&&I.context[4].complete_text===s);
 ok("sole_direct_import",U.eq(I.context[4].direct_imports,["P196.Direct196Nongrowth.ThreeElevenFifteenSixOlderIncoming"]));
 ok("four_original_descriptors_exact",I.original_basis.complete_original_descriptors.length===4&&I.context.slice(0,4).every(r=>I.original_basis.complete_original_descriptors.some(d=>d.module===r.module&&d.source.bytes===r.pin.bytes&&d.source.sha256===r.pin.sha256)));
 for(const x of I.called_apis){const r=I.context.find(r=>r.module===x.module),d=r&&H.declarations(r.complete_text).find(d=>d.name===x.name);ok("called_public_api_"+x.name,!!d&&d.header===x.complete_header&&U.eq(H.inputs(d.header),x.outer_explicit_inputs)&&r.pin.blob===x.source.blob&&s.includes(x.name));}
 ok("all_nine_complete_public_api_headers",I.called_apis.length===9);
 for(const x of I.imported_definitions){const r=I.context.find(r=>r.module===x.module);ok("imported_definition_"+x.name,!!r&&r.complete_text.includes(x.complete_declaration)&&r.pin.blob===x.source.blob);}
 const peer=JSON.parse(c.donor_peer.raw);
 ok("genuine_donor_peer_identity",id(c.donor_peer.raw,c.donor_peer.pin)&&c.donor_peer.status==="FULL_READBACK_EXACT");
 ok("genuine_donor_source_and_contract_join",peer.genuine_independent_review===true&&peer.subject.blob===c.donor_contract.blob&&peer.source.blob===c.complete_donor_source.pin.blob&&peer.complete_source===c.complete_donor_source.raw);
 ok("donor40_15_not_new_peer",peer.check_count===40&&peer.source_assessment_count===15&&peer.all_checks_pass===true&&peer.native==="NOT_RUN");
 const ev=I.accepted_head_one_evidence;
 ok("accepted_saved_ordinary_receipt",id(ev.receipt.raw,ev.receipt.pin)&&ev.receipt.status==="FULL_READBACK_EXACT");
 ok("accepted_saved_full_audit",id(ev.audit.raw,ev.audit.pin)&&ev.audit.status==="FULL_READBACK_EXACT");
 ok("accepted18379_binding",I.context[3].pin.blob==="18379bfb0083776f7c822eb47e1e5be929e55076"&&ev.receipt.raw.includes(I.context[3].pin.sha256));
 ok("no_new_originals",I.original_basis.new_original_rows.length===0&&I.original_basis.new_original_admissions===0&&I.original_basis.new_object_acquisitions===0);
 ok("no_execution_actions",Object.values(I.actions).every(x=>x===0));
 ok("source_remains_not_run",I.status==="SOURCE_ONLY_NOT_RUN"&&I.context.at(-1).status==="SOURCE_ONLY_NOT_RUN");
 return{schema:"p196-six-four-eight-three-older-author-result-v1",role:"AUTHOR_NOT_INDEPENDENT",source:I.source.pin,audit:I.audit.pin,checks,checks_total:checks.length,checks_passed:checks.filter(c=>c.pass).length,pass:checks.every(c=>c.pass),native:"NOT_RUN",performance:"UNMEASURED"};
})
