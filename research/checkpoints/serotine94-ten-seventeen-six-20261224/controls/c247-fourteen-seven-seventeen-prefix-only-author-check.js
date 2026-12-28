(function checkFourteenSevenSeventeenPrefixOnly(I,U,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass});
 const id=(raw,p)=>typeof raw==="string"&&U.git(raw)===p.blob&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256;
 const s=I.source.raw,a=I.audit.raw,c=I.conservation,ds=H.declarations(s),pub=ds.filter(d=>d.header.startsWith("theorem ")),priv=ds.filter(d=>d.header.startsWith("private theorem "));
 const norm=x=>x.replace(/\s+/g," ").trim();
 ok("selected_complete_source_identity",id(s,I.source.pin));
 ok("selected_complete_audit_identity",id(a,I.audit.pin));
 ok("source_and_audit_full_readback",I.source.status==="FULL_READBACK_EXACT"&&I.audit.status==="FULL_READBACK_EXACT");
 ok("historical_donor_complete_identity",id(c.donor.raw,c.donor.pin)&&c.donor.status==="FULL_READBACK_EXACT");
 ok("old_whole_partition_exact",Object.values(c.old_parts).join("")===c.donor.raw);
 ok("new_whole_partition_exact",Object.values(c.new_parts).join("")===s);
 ok("one_public_full19_endpoint",pub.length===1&&pub[0].header===I.interface.complete_header&&H.inputs(pub[0].header).length===19);
 ok("public_names_and_order_exact",U.eq(H.inputs(pub[0].header),["a","b","c","d","e","LA","LB","LC","LD","LE","haB","haC","haD","haE","ba","cb","dc","ed","prefixA"]));
 ok("public_result_false",/\n\s*False$/.test(pub[0].header));
 ok("fourth_not_a_public_hypothesis",!pub[0].header.includes("fourth")&&!pub[0].header.includes(" 3 = "));
 ok("historical_full20_kept_distinct",H.inputs(c.old_public_header).length===20&&c.old_public_header.includes("fourthA : a 3 = 9")&&c.old_public_header.includes("_nine"));
 ok("exact_original_input_removal",U.eq(H.inputs(c.old_public_header).filter(x=>x!=="fourthA"),H.inputs(pub[0].header)));
 ok("four_private_helpers",priv.length===4&&ds.length===5);
 ok("literal_fitted_width_helper",priv[0].raw===c.literal_width_helper.complete_text&&id(priv[0].raw,c.literal_width_helper.pin)&&priv[0].raw===c.old_parts.width_helper);
 const ah=a.slice(a.indexOf("example\n"),a.indexOf(" := by")).trimEnd();
 ok("full_audit_header_exact",ah===I.interface.audit_complete_header);
 ok("audit_input_order_exact",U.eq(H.inputs(ah),I.interface.outer_explicit_inputs));
 ok("audit_full_type_matches_source",norm(ah.replace(/^example/,"theorem "+I.interface.name))===norm(I.interface.complete_header));
 ok("audit_exact_ordered_application",a.includes("  exact "+I.interface.ordered_application+"\n"));
 ok("audit_qualified_check",a.includes("#check @"+I.interface.qualified_name));
 ok("audit_qualified_axioms_query",a.includes("#print axioms "+I.interface.qualified_name));
 ok("one_audit_example",(a.match(/^example\b/gm)||[]).length===1);
 ok("only_two_preserved_source_options",U.eq([...s.matchAll(/^set_option .+$/gm)].map(m=>m[0]),["set_option autoImplicit false","set_option Elab.async false"]));
 ok("no_admitted_or_unsafe_proof",!/\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque|unsafe)\b/m.test(s));
 const txs=Object.entries(c.transformations);
 for(const [name,t]of txs){
  let f=t.old,forward=true;for(const op of t.operations){if(f.slice(op.offset_utf16,op.offset_utf16+op.before.length)!==op.before)forward=false;f=f.slice(0,op.offset_utf16)+op.after+f.slice(op.offset_utf16+op.before.length);}
  let b=t.new,back=true;for(const op of t.operations.slice().reverse()){if(b.slice(op.offset_utf16,op.offset_utf16+op.after.length)!==op.after)back=false;b=b.slice(0,op.offset_utf16)+op.before+b.slice(op.offset_utf16+op.after.length);}
  ok("whole_forward_inverse_"+name,forward&&back&&f===t.new&&b===t.old&&id(t.old,t.old_pin)&&id(t.new,t.new_pin)&&s.includes(t.new)&&c.donor.raw.includes(t.old));
 }
 ok("eighteen_exact_changed_spans",txs.reduce((n,[,t])=>n+t.operations.length,0)===18&&U.eq(txs.map(([,t])=>t.operations.length),[8,5,1,4]));
 ok("third_helper_body_byte_literal",c.transformations.third.old.slice(c.transformations.third.old.indexOf(":= by"))===c.transformations.third.new.slice(c.transformations.third.new.indexOf(":= by")));
 ok("same_final_head_one_contradiction_literal",c.transformations.main.old.slice(c.transformations.main.old.indexOf("  have eFit"))===c.transformations.main.new.slice(c.transformations.main.new.indexOf("  have eFit")));
 ok("first_profile_and_lower",c.new_parts.first.includes("4 ≤ LB ∧ carry b LB = 0 ∧ Prefix b LB 7 3 18 ∧ 9 ≤ b 3")&&c.new_parts.first.includes("have high3 : 1 = (b 3 + carry b (LB - 4)) / 10")&&c.new_parts.first.includes("have bFourth : 9 ≤ b 3 := by omega"));
 ok("second_profile_and_lower",c.new_parts.second.includes("(fourthLower : 9 ≤ b 3)")&&c.new_parts.second.includes("Prefix c LC 3 11 18 ∧ 14 ≤ c 3")&&c.new_parts.second.includes("have cFourth : 14 ≤ c 3 := by omega"));
 ok("second_actual_fourth_map",c.new_parts.second.includes("have fourth : nextColumns c LC 3 = b 3 :=\n    (cb.2 3 (by omega)).symm"));
 ok("third_uses_retained_lower",c.new_parts.third.includes("(fourthLower : 14 ≤ c 3)")&&!c.new_parts.third.includes("fourthC : c 3 = 16"));
 ok("third_growing_fixed_ports_retained",c.new_parts.third.includes("d 2 = 9 ∧ carry d (LD - 2) = 1 ∧\n        carry d (LD - 3) = 1 ∧ carry d 3 = 0")&&c.new_parts.third.includes("physical_fourth_growth d c LD LC dc haD growing"));
 ok("third_growing_remainder_bound_retained",c.new_parts.third.includes("Nat.mod_lt (d 3) (by decide : 0 < 10)"));
 ok("source_fit_precedes_fourth_local_access",["first","second","third"].every(k=>c.new_parts[k].indexOf("have fit := physical_input_four")>=0&&c.new_parts[k].indexOf("have fit := physical_input_four")<c.new_parts[k].indexOf("local_facts")));
 ok("target_fit_precedes_second_fourth_map",c.new_parts.second.indexOf("have targetWide := prefix_width_ge_five")<c.new_parts.second.indexOf("have fourth : nextColumns"));
 ok("same_four_physical_edges_retained",["ba : PhysicalStep b a LB LA","cb : PhysicalStep c b LC LB","dc : PhysicalStep d c LD LC","ed : PhysicalStep e d LE LD"].every(x=>pub[0].header.includes(x)));
 ok("same_lower_bounds_passed_in_order",c.new_parts.main.includes("fourteen_seven_seventeen_incoming_lower b a LB LA haB ba prefixA")&&c.new_parts.main.includes("seven_three_eighteen_incoming_lower c b LC LB haC cb prefixB fourthB")&&c.new_parts.main.includes("d c LD LC haD dc prefixC fourthC"));
 ok("accepted_full5_called_once",(s.match(/\bone_head_second_le_ten\b/g)||[]).length===1&&s.includes("one_head_second_le_ten e LE haE eFit head"));
 const names=new Set(I.context.map(r=>r.module)),edges=[],external=[];
 for(const r of I.context){
  ok("context_source_identity_"+r.module,id(r.complete_text,r.pin));
  const imp=[...r.complete_text.matchAll(/^import\s+([^\s]+)/gm)].map(m=>m[1]);
  ok("context_imports_"+r.module,U.eq(imp,r.direct_imports));
  for(const dep of imp)(names.has(dep)?edges:external).push({from:r.module,to:dep});
 }
 ok("complete_minimal_five_five_graph",I.context.length===5&&edges.length===5&&U.eq(edges,I.graph.edges)&&U.eq(external,I.graph.external_edges)&&U.eq([...names],I.graph.nodes));
 ok("four_whole_original_records_literal",U.eq(I.context.slice(0,4),c.whole_basis)&&c.old_basis_record_hashes.every((r,i)=>r.module===I.context[i].module&&r.record_sha256===U.sha256(U.canonical(I.context[i]))));
 ok("new_record_inverse",U.eq(I.context.at(-1),c.new_record)&&I.context.at(-1).complete_text===s);
 ok("sole_selected_dependency",U.eq(I.context.at(-1).direct_imports,["P196.Direct196Nongrowth.ThreeElevenFifteenSixOlderIncoming"]));
 ok("four_original_bindings",I.original_basis.complete_original_descriptors.length===4&&I.context.slice(0,4).every(r=>I.original_basis.complete_original_descriptors.some(d=>d.module===r.module&&d.source.bytes===r.pin.bytes&&d.source.sha256===r.pin.sha256)));
 for(const x of I.called_apis){const r=I.context.find(r=>r.module===x.module),d=r&&H.declarations(r.complete_text).find(d=>d.name===x.name);ok("complete_called_api_"+x.name,!!d&&d.header===x.complete_header&&U.eq(H.inputs(d.header),x.outer_explicit_inputs)&&r.pin.blob===x.source.blob&&s.includes(x.name));}
 ok("twelve_called_public_apis",I.called_apis.length===12);
 for(const x of I.imported_definitions){const r=I.context.find(r=>r.module===x.module);ok("imported_definition_"+x.name,!!r&&r.complete_text.includes(x.complete_declaration)&&r.pin.blob===x.source.blob);}
 const ev=I.accepted_head_one_evidence,receipt=JSON.parse(ev.receipt.raw);
 ok("accepted_head_one_ordinary_receipt_identity",id(ev.receipt.raw,ev.receipt.pin)&&ev.receipt.status==="FULL_READBACK_EXACT");
 ok("accepted_head_one_audit_identity",id(ev.audit.raw,ev.audit.pin)&&ev.audit.status==="FULL_READBACK_EXACT");
 ok("accepted18379_body_binding",I.context[3].pin.blob==="18379bfb0083776f7c822eb47e1e5be929e55076"&&JSON.stringify(receipt).includes(I.context[3].pin.sha256)&&JSON.stringify(ev.descriptor).includes(I.context[3].pin.sha256));
 ok("no_new_original_or_object",I.original_basis.new_original_rows.length===0&&I.original_basis.new_original_admissions===0&&I.original_basis.new_object_acquisitions===0);
 let highCount=0,highOK=true,lowerRows=[];for(let X=0;X<=18;X++)for(let J=0;J<=1;J++){if(Math.floor((X+J)/10)===1){highCount++;if(X<9)highOK=false;const Y=(X+1)%10+(X+J)%10;if(Y>=9)lowerRows.push([X,J,Y]);}}
 ok("bounded_high_quotient_lower",highCount===19&&highOK);
 ok("bounded_positive_fourth_lower",lowerRows.length===10&&lowerRows.every(([X])=>X>=14));
 const thirdRows=[];for(let A=0;A<=1;A++)for(let B=0;B<=1;B++)for(let J=0;J<=1;J++)for(let X=0;X<=18;X++){const second=8+9*A,K=Math.floor((X+A)/10);if(A===Math.floor((second+B)/10)&&B===Math.floor((X+J)/10)&&(X+A)%10+(second+B)%10===18)thirdRows.push([A,B,J,X,K]);}
 ok("bounded_retained_growing_third_ports",U.eq(thirdRows,[[0,1,1,9,0]]));
 ok("all_fourth_remainders_below_ten",Array.from({length:19},(_,X)=>X%10).every(Y=>Y<=9));
 ok("no_execution_actions",Object.values(I.actions).every(x=>x===0));
 ok("new_source_remains_uncompiled",I.status==="SOURCE_ONLY_NOT_RUN"&&I.context.at(-1).status==="SOURCE_ONLY_NOT_RUN");
 return{schema:"p196-fourteen-seven-seventeen-prefix-only-author-result-v1",role:"AUTHOR_NOT_INDEPENDENT",source:I.source.pin,audit:I.audit.pin,checks,checks_total:checks.length,checks_passed:checks.filter(c=>c.pass).length,pass:checks.every(c=>c.pass),scalar_sanity:{scope:"Supplementary bounded Nat equations only; not word enumeration, prefix census, actual occurrence or native proof.",high_quotient_cases:highCount,positive_fourth_rows:lowerRows,retained_growing_third_rows:thirdRows},native:"NOT_RUN",performance:"UNMEASURED"};
})
