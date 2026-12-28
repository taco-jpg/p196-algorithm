(function checkFourteenSevenEightFourOlder(I,U,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass});
 const id=(raw,p)=>typeof raw==="string"&&U.git(raw)===p.blob&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256;
 const norm=x=>x.replace(/\s+/g," ").trim();
 const s=I.source.raw,a=I.audit.raw,c=I.conservation,p=c.source_parts;
 const ds=H.declarations(s),pub=ds.filter(d=>d.header.startsWith("theorem ")),priv=ds.filter(d=>d.header.startsWith("private theorem ")),defs=ds.filter(d=>d.header.startsWith("def "));
 ok("selected_complete_source_identity",id(s,I.source.pin));
 ok("selected_complete_audit_identity",id(a,I.audit.pin));
 ok("source_and_audit_full_readback",I.source.status==="FULL_READBACK_EXACT"&&I.audit.status==="FULL_READBACK_EXACT");
 ok("whole_source_partition_exact",Object.values(p).join("")===s);
 for(const[k,d]of Object.entries(c.donors))ok("complete_donor_identity_"+k,id(d.raw,d.pin));
 ok("one_public_full19",pub.length===1&&pub[0].header===I.interface.complete_header&&H.inputs(pub[0].header).length===19);
 ok("public_input_order",U.eq(H.inputs(pub[0].header),["a","b","c","d","e","LA","LB","LC","LD","LE","haB","haC","haD","haE","ba","cb","dc","ed","prefixA"]));
 ok("prefix_only_target",pub[0].header.includes("Prefix a LA 14 7 8")&&!pub[0].header.includes("fourth")&&!pub[0].header.includes(" 3 = "));
 ok("no_added_width_clock_or_canonical_premise",!/\(.*(?:Clock|Canonical|fit[A-E]|4 ≤|t :|K :)/.test(pub[0].header));
 ok("whole_result_type",pub[0].header.endsWith("FourteenSevenEightFourOlderData a b c d e LA LB LC LD LE"));
 ok("nine_private_two_definitions",priv.length===9&&defs.length===2&&ds.length===12);
 const data=defs.find(d=>d.name==="FourteenSevenEightFourOlderData"),ports=defs.find(d=>d.name==="ThreeCarryPorts");
 const fields=data.raw.slice(data.raw.indexOf(":=")+2).trim().split("∧").map(norm);
 ok("all33_result_fields_exact",fields.length===33&&U.eq(fields,I.field_ledger.map(f=>norm(f.statement))));
 ok("result_field_indices_exact",I.field_ledger.every((f,i)=>f.index===i+1));
 ok("whole_nine_caller_fields_first",U.eq(I.field_ledger.slice(0,9).map(f=>f.name),["haB","haC","haD","haE","ba","cb","dc","ed","prefixA"]));
 ok("six_exact_carry_ports",norm(ports.raw.slice(ports.raw.indexOf(":=")+2))==="carry p 1 = l1 ∧ carry p 2 = l2 ∧ carry p 3 = l3 ∧ carry p (L - 1) = h1 ∧ carry p (L - 2) = h2 ∧ carry p (L - 3) = h3");
 ok("all_modes_widths_and_fits_retained",U.eq(I.field_ledger.slice(9,22).map(f=>f.name),["bNongrowing","cNongrowing","dGrowing","eNongrowing","sameAB","sameBC","growthCD","sameDE","fitA","fitB","fitC","fitD","fitE"]));
 ok("free_reflected_third_retained",fields.at(-1)==="carry d (LD - 3) ≤ 1"&&!data.raw.includes("carry d (LD - 3) = 0")&&!data.raw.includes("carry d (LD - 3) = 1"));
 ok("no_new_bit_relation",!data.raw.includes("carry d (LD - 1) ≤ carry d (LD - 2)")&&!pub[0].header.includes("related"));
 const ah=a.slice(a.indexOf("example\n"),a.indexOf(" := by")).trimEnd();
 ok("full_audit_header",ah===I.interface.audit_complete_header);
 ok("audit_full19_input_order",U.eq(H.inputs(ah),I.interface.outer_explicit_inputs));
 const auditLocal=ah.replace(/^example/,"theorem "+I.interface.name).replaceAll("Direct196Nongrowth.FourteenSevenEightFourOlderIncoming.FourteenSevenEightFourOlderData","FourteenSevenEightFourOlderData");
 ok("qualified_audit_type_matches_source",norm(auditLocal)===norm(I.interface.complete_header));
 ok("ordered_audit_application",a.includes("  exact "+I.interface.ordered_application+"\n"));
 ok("one_audit_example",(a.match(/^example\b/gm)||[]).length===1);
 ok("qualified_audit_check",a.includes("#check @"+I.interface.qualified_name));
 ok("qualified_audit_axioms",a.includes("#print axioms "+I.interface.qualified_name));
 ok("two_literal_source_options",U.eq([...s.matchAll(/^set_option .+$/gm)].map(m=>m[0]),["set_option autoImplicit false","set_option Elab.async false"]));
 ok("no_admitted_unsafe_or_native_proof",!/\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque|unsafe)\b/m.test(s));
 for(const x of c.literal_helpers){
  const d=priv.find(d=>d.name===x.name),donor=Object.values(c.donors).find(d=>d.pin.blob===x.source.blob);
  ok("literal_helper_"+x.name,!!d&&d.raw===x.complete_text&&id(x.complete_text,x.pin)&&!!donor&&donor.raw.includes(x.complete_text));
 }
 ok("exact_three_literal_helpers",c.literal_helpers.length===3);
 for(const[k,t]of Object.entries(c.transformations)){
  let f=t.old,forward=true;for(const op of t.operations){if(f.slice(op.offset_utf16,op.offset_utf16+op.before.length)!==op.before||U.bytes(op.before)!==op.before_utf8||U.bytes(op.after)!==op.after_utf8)forward=false;f=f.slice(0,op.offset_utf16)+op.after+f.slice(op.offset_utf16+op.before.length);}
  let b=t.new,back=true;for(const op of t.operations.slice().reverse()){if(b.slice(op.offset_utf16,op.offset_utf16+op.after.length)!==op.after)back=false;b=b.slice(0,op.offset_utf16)+op.before+b.slice(op.offset_utf16+op.after.length);}
  ok("complete_forward_inverse_"+k,forward&&back&&f===t.new&&b===t.old&&id(t.old,t.old_pin)&&id(t.new,t.new_pin)&&s.includes(t.new)&&Object.values(c.donors).some(d=>d.raw.includes(t.old)));
 }
 ok("thirty_five_exact_spans",U.eq(Object.values(c.transformations).map(t=>t.operations.length),[11,11,6,7])&&Object.values(c.transformations).reduce((n,t)=>n+t.operations.length,0)===35);
 ok("two_new_isolated_scalars",c.new_scalar_helpers.length===2&&c.new_scalar_helpers.every(x=>s.includes(x))&&p.scalar_growing===c.new_scalar_helpers[0]&&p.scalar_third===c.new_scalar_helpers[1]);
 ok("two_new_output_definitions",c.new_output_definitions.length===2&&c.new_output_definitions[0]===p.ports&&c.new_output_definitions[1]===p.data);
 ok("new_public_composition_exact",c.new_public_proof===p.main&&s.includes(c.new_public_proof));
 ok("first_target_fit_before_maps",p.first.indexOf("have targetFit")<p.first.indexOf("ba.2 0")&&p.first.indexOf("physical_input_four")<p.first.indexOf("local_facts"));
 ok("second_target_fit_before_maps",p.second.indexOf("have targetFit")<p.second.indexOf("cb.2 0")&&p.second.indexOf("physical_input_four")<p.second.indexOf("local_facts"));
 ok("third_target_fit_before_maps",p.third.indexOf("have targetFit")<p.third.indexOf("dc.2 0")&&p.third.indexOf("physical_input_four")<p.third.indexOf("local_facts"));
 ok("first_exact_profile_ports",p.first.includes("Prefix b LB 7 3 14")&&p.first.includes("ThreeCarryPorts b LB 0 0 1 0 1 0")&&p.first.includes("b 2 = 14 ∧ carry b 3 = 1 ∧ carry b (LB - 3) = 0"));
 ok("second_exact_profile_ports",p.second.includes("Prefix c LC 3 11 16")&&p.second.includes("ThreeCarryPorts c LC 0 1 1 1 1 1")&&p.second.includes("c 2 = 16 ∧ carry c 3 = 1 ∧ carry c (LC - 3) = 1"));
 ok("second_growth_delay_obstruction",p.second.includes("6 ≤ (16 + carry c (LC - 1)) % 10")&&p.second.includes("physical_growth_shifted c b LC LB 0 cb haC growing"));
 ok("third_same_older_bound",p.third.includes("one_head_second_le_ten e LE haE eFit eHead")&&p.third.includes("nextColumns e LE 1 = 15")&&p.third.includes("(ed.2 1 (by omega)).symm.trans dSecond"));
 ok("accepted_full5_called_once",(s.match(/\bone_head_second_le_ten\b/g)||[]).length===1);
 ok("third_growing_scalar_same_ports",p.third.includes("growing_third_sixteen (d 2) (carry d (LD - 1))\n      (carry d (LD - 2)) (carry d (LD - 3))")&&p.third.includes("cell2.coefficient_le hi1Bound hi2Bound hi3Bound high2 emissionThird"));
 ok("third_shifted_index_one",p.third.includes("physical_growth_shifted d c LD LC 1\n      dc haD growing"));
 ok("fourth_no_false_distinctness_width",!p.fourth.includes("prefix_width_ge_five")&&!p.fourth.includes("physical_input_four")&&!p.fourth.includes("related"));
 ok("fourth_head_mode_before_source_fit",p.fourth.indexOf("have positiveZ")<p.fourth.indexOf("local_facts z LZ 0")&&p.fourth.indexOf("have nongrowing")<p.fourth.indexOf("have fitZThree")&&p.fourth.indexOf("have fitZThree")<p.fourth.indexOf("local_facts z LZ 1"));
 ok("fourth_same_width_derived",p.fourth.includes("have sameWidth : LT = LZ := zt.1.trans (if_pos nongrowing)"));
 ok("fourth_symmetric_emissions_same_word",[1,2].every(i=>p.fourth.includes("physical_nongrowth z t LZ LT "+i+" zt haZ")));
 ok("fourth_exact_scalar_instantiation",p.fourth.includes("eight_seventeen_third_scalar (z 2) A B (carry z (LZ - 3))")&&p.fourth.includes("thirdFacts.coefficient_le bitA bitB highThreeBit thirdHigh emissionTwo"));
 ok("coefficient_bound_projections_all_valid",!/\bcarry_bounded [^\n]*ha[A-Z]\.1\b/.test(s)&&[...s.matchAll(/\bcarry_bounded ([a-z]) ([A-Z]+) (ha[A-Z])(\.[0-9.]+)/g)].every(m=>m[4]===".2.2.1"));
 ok("main_same_b_call",p.main.includes("fourteen_seven_eight_incoming b a LB LA haB ba prefixA"));
 ok("main_same_c_call",p.main.includes("seven_three_fourteen_incoming c b LC LB haC cb prefixB"));
 ok("main_same_d_two_edge_call",p.main.includes("three_eleven_sixteen_with_older e d c LE LD LC haE haD ed dc prefixC"));
 ok("main_same_e_call",p.main.includes("twelve_eight_eight_seventeen_incoming e d LE LD\n      (carry d (LD - 1)) (carry d (LD - 2)) haE ed bitA bitB prefixD"));
 const constructor="⟨haB, haC, haD, haE, ba, cb, dc, ed, prefixA, bNongrowing, cNongrowing, dGrowing, eNongrowing, sameAB, sameBC, growthCD, sameDE, by omega, bFit, cFit, dFit, by omega, prefixB, prefixC, prefixD, prefixE, portsB, portsC, portsD, portsE, bitA, bitB, bitC⟩";
 ok("main_all33_returned_in_order",norm(p.main.slice(p.main.lastIndexOf("  exact ")+8))===constructor);
 ok("same_four_original_edges",["ba : PhysicalStep b a LB LA","cb : PhysicalStep c b LC LB","dc : PhysicalStep d c LD LC","ed : PhysicalStep e d LE LD"].every(x=>pub[0].header.includes(x)));
 const names=new Set(I.context.map(r=>r.module)),edges=[],external=[];
 for(const r of I.context){
  ok("context_source_identity_"+r.module,id(r.complete_text,r.pin));
  const imp=[...r.complete_text.matchAll(/^import\s+([^\s]+)/gm)].map(m=>m[1]);
  ok("context_imports_"+r.module,U.eq(imp,r.direct_imports));
  for(const dep of imp)(names.has(dep)?edges:external).push({from:r.module,to:dep});
 }
 ok("minimal_five_nodes_five_edges",I.context.length===5&&edges.length===5&&U.eq(edges,I.graph.edges)&&U.eq(external,I.graph.external_edges)&&U.eq([...names],I.graph.nodes));
 ok("whole_four_original_records_preserved",U.eq(I.context.slice(0,4),c.whole_original_basis)&&c.whole_original_record_hashes.every((r,i)=>r.module===I.context[i].module&&r.record_sha256===U.sha256(U.canonical(I.context[i]))));
 ok("new_record_inverse",U.eq(I.context.at(-1),c.new_record)&&I.context.at(-1).complete_text===s);
 ok("sole_selected_import",U.eq(I.context.at(-1).direct_imports,["P196.Direct196Nongrowth.ThreeElevenFifteenSixOlderIncoming"]));
 ok("four_exact_original_bindings",I.original_basis.complete_original_descriptors.length===4&&I.context.slice(0,4).every(r=>I.original_basis.complete_original_descriptors.some(d=>d.module===r.module&&d.source.bytes===r.pin.bytes&&d.source.sha256===r.pin.sha256)));
 for(const x of I.called_apis){const r=I.context.find(r=>r.module===x.module),d=r&&H.declarations(r.complete_text).find(d=>d.name===x.name);ok("full_called_api_"+x.name,!!d&&d.header===x.complete_header&&U.eq(H.inputs(d.header),x.outer_explicit_inputs)&&r.pin.blob===x.source.blob&&s.includes(x.name));}
 ok("ten_called_public_apis",I.called_apis.length===10);
 for(const x of I.imported_definitions){const r=I.context.find(r=>r.module===x.module);ok("imported_definition_"+x.name,!!r&&r.complete_text.includes(x.complete_declaration)&&r.pin.blob===x.source.blob);}
 ok("eight_exact_definitions",I.imported_definitions.length===8);
 const ev=I.accepted_head_one_evidence,receipt=JSON.parse(ev.receipt.raw);
 ok("accepted_ordinary_receipt_identity",id(ev.receipt.raw,ev.receipt.pin)&&ev.receipt.status==="FULL_READBACK_EXACT");
 ok("accepted_full_audit_identity",id(ev.audit.raw,ev.audit.pin)&&ev.audit.status==="FULL_READBACK_EXACT");
 ok("accepted18379_exact_binding",I.context[3].pin.blob==="18379bfb0083776f7c822eb47e1e5be929e55076"&&JSON.stringify(receipt).includes(I.context[3].pin.sha256)&&JSON.stringify(ev.descriptor).includes(I.context[3].pin.sha256));
 ok("no_new_originals_or_object_acquisition",I.original_basis.new_original_rows.length===0&&I.original_basis.new_original_admissions===0&&I.original_basis.new_object_acquisitions===0);
 const g=[],o=[];
 for(let A=0;A<=1;A++)for(let B=0;B<=1;B++)for(let C=0;C<=1;C++)for(let X=0;X<=18;X++)if(B===Math.floor((X+C)/10)&&16===(X+A)%10+(8+9*A+B)%10)g.push([A,B,C,X,Math.floor((X+A)/10)]);
 for(let A=0;A<=1;A++)for(let B=0;B<=1;B++)for(let H=0;H<=1;H++)for(let X=0;X<=18;X++)if(A===Math.floor((X+H)/10)&&8+9*B===X%10+(X+H)%10)o.push([A,B,H,X,Math.floor(X/10)]);
 ok("all_eight_new_growing_scalar_rows",U.eq(g,[[0,0,0,8,0],[0,0,1,8,0],[0,1,0,17,1],[0,1,1,17,1],[1,0,0,8,0],[1,0,1,8,0],[1,1,0,17,1],[1,1,1,17,1]]));
 ok("all_four_new_nongrowing_scalar_rows",U.eq(o,[[0,0,0,4,0],[0,1,1,8,0],[1,0,0,14,1],[1,1,1,18,1]]));
 ok("no_execution_actions",Object.values(I.actions).every(x=>x===0));
 ok("new_source_not_run",I.status==="SOURCE_ONLY_NOT_RUN"&&I.context.at(-1).status==="SOURCE_ONLY_NOT_RUN");
 return{schema:"p196-fourteen-seven-eight-four-older-author-result-v1",role:"AUTHOR_NOT_INDEPENDENT",source:I.source.pin,audit:I.audit.pin,checks,checks_total:checks.length,checks_passed:checks.filter(c=>c.pass).length,pass:checks.every(c=>c.pass),scalar_sanity:{scope:"Supplementary bounded Nat equations only; no word census, occurrence inference, independent source review or native proof.",growing:g,older:o},native:"NOT_RUN",performance:"UNMEASURED"};
})
