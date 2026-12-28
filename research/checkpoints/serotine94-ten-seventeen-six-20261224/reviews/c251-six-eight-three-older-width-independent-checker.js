function reviewSixEightPair(U,A){
  "use strict";
  const checks=[];
  function add(id,test,detail){let pass=false,error=null;try{pass=!!(typeof test==="function"?test():test);}catch(e){error=String(e);}checks.push({id,pass,detail:detail??null,...(error?{reviewer_execution_error:error}:{})});}
  const eq=(a,b)=>U.eq(a,b), norm=s=>s.replace(/\s+/gu," ").trim();
  const pinOK=(raw,p)=>typeof raw==="string"&&p&&U.git(raw)===p.blob&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256;
  const samePin=(a,b)=>a&&b&&a.blob===b.blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const json=o=>JSON.stringify(o,null,2)+"\n";
  const strip=s=>s.replace(/\/-[\s\S]*?-\//g,x=>x.replace(/[^\n]/g," ")).replace(/--[^\n]*/g,x=>" ".repeat(x.length));
  const imports=s=>[...strip(s).matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const esc=s=>s.replace(/[.*+?^$()|[\]{}\\]/g,"\\$&");
  function decl(raw,name,kind){
    const code=strip(raw),re=new RegExp("^(?:private\\s+)?"+kind+"\\s+"+esc(name)+"\\b","m"),m=re.exec(code);
    if(!m)throw Error("missing declaration "+name);
    const sep=code.indexOf(":=",m.index),next=/^(?:(?:private\s+)?(?:def|theorem)\s|end\s)/gm;
    next.lastIndex=sep+2; const n=next.exec(code),end=n?n.index:code.length;
    return{header:raw.slice(m.index,sep).trim(),body:strip(raw.slice(sep+2,end)).trim(),offset:m.index};
  }
  function names(header){
    let s=header.replace(/^(?:private\s+)?(?:def|theorem)\s+\S+\s*/,"").replace(/^example\s*/,""),i=0,out=[];
    while(i<s.length){while(i<s.length&&/\s/.test(s[i]))i++;if(s[i]===":")break;
      const open=s[i],close={"(":")","{":"}","[":"]"}[open];if(!close)throw Error("unexpected binder text "+s.slice(i,i+30));
      let depth=1,j=i+1;for(;j<s.length&&depth;j++){if(s[j]===open)depth++;if(s[j]===close)depth--;}
      const b=s.slice(i+1,j-1),colon=b.indexOf(":");if(colon<0)throw Error("untyped outer binder");
      if(open!=="(")throw Error("unexpected implicit or instance premise");
      out.push(...b.slice(0,colon).trim().split(/\s+/));i=j;
    }return out;
  }
  function topConj(body){let depth=0,start=0,out=[];for(let i=0;i<body.length;i++){if("([{⟨".includes(body[i]))depth++;if(")]}⟩".includes(body[i]))depth--;if(body[i]==="∧"&&depth===0){out.push(norm(body.slice(start,i)));start=i+1;}}out.push(norm(body.slice(start)));return out;}
  function graph(context,root){const known=new Set(context.map(x=>x.module)),edges=[],external=[];for(const x of context)for(const y of imports(x.complete_text))(known.has(y)?edges:external).push({from:x.module,to:y});
    const active=new Set(),seen=new Set();let cycle=false;function visit(n){if(active.has(n)){cycle=true;return;}if(seen.has(n))return;active.add(n);for(const e of edges.filter(e=>e.from===n))visit(e.to);active.delete(n);seen.add(n);}visit(root);
    return{edges,external,cycle,reached:[...seen].sort(),modules:[...known].sort()};}
  const d=JSON.parse(A.full17.raw),w=JSON.parse(A.width10.raw),I=d.author_checker_inputs,C=I.conservation,Wi=w.author_checker_inputs,Wc=w.complete_conservation;
  const s=A.source17.raw,a=A.audit17.raw,ws=A.source10.raw,wa=A.audit10.raw;
  const context=I.context,wcontext=Wi.context,main="P196.Direct196Nongrowth.SixEightFourteenEighteenThreeOlderIncoming",width="P196.Direct196Nongrowth.SixEightFourteenEighteenOlderWidth";
  const expectedPins={
    full17:"035bd925c0ebf06193676065ca02697e4689fe8a",width10:"6411cb97be211dcc1065d15cae8dba2666c14e2e",
    source17:"8cfd030d7211b0abe9ec6a9c67fe6a1770524624",audit17:"aed534fa0ae50d9f700de1ab2388ca9ec3e8e434",
    source10:"b2c6d45627e5870ae868d60cc32fab840276c383",audit10:"b8bce3a98070465ca2063ea6ab969ecfd7a7dad2",
    priorSupport:"1b0d537a401ed6a7868aff39470117f343504f09"};
  for(const [key,blob] of Object.entries(expectedPins))add("raw."+key,()=>A[key].pin.blob===blob&&pinOK(A[key].raw,A[key].pin),{blob});
  add("source17.separate_readback_equals_embedded",s===d.complete_source&&samePin(A.source17.pin,d.source)&&I.source.raw===s);
  add("audit17.separate_readback_equals_embedded",a===d.complete_audit&&samePin(A.audit17.pin,d.audit)&&I.audit.raw===a);
  add("source10.separate_readback_equals_embedded",ws===w.complete_source&&samePin(A.source10.pin,w.source)&&Wi.source.raw===ws);
  add("audit10.separate_readback_equals_embedded",wa===w.complete_audit&&samePin(A.audit10.pin,w.audit)&&Wi.audit.raw===wa);
  add("scope.exact_two_sources_two_endpoints_27_inputs",d.scope.fresh_modules===1&&d.scope.public_endpoints===1&&d.scope.explicit_inputs===17&&w.scope.new_modules===1&&w.scope.new_endpoints===1&&w.scope.new_explicit_inputs===10&&w.scope.combined_fresh_explicit_inputs===27);
  add("context.exact_six_plus_one",context.length===6&&wcontext.length===7&&context[5].module===main&&wcontext[6].module===width&&new Set(wcontext.map(x=>x.module)).size===7);
  for(const [n,x] of wcontext.entries())add("context.identity."+n,pinOK(x.complete_text,x.pin),{module:x.module,blob:x.pin.blob});
  add("context.direct_imports_literal",wcontext.every(x=>eq(imports(x.complete_text),x.direct_imports)));
  add("context.parent_records_whole_inverse",eq(wcontext.slice(0,6),context)&&Wc.context_whole_record_hashes.every((x,n)=>x.module===context[n].module&&U.sha256(U.canonical(context[n]))===x.sha256));
  add("context.original_four_whole_inverse",I.original_four_record_hashes.length===4&&I.original_four_record_hashes.every((x,n)=>x.module===context[n].module&&U.sha256(U.canonical(context[n]))===x.sha256));
  add("context.original_bodies_and_sources_literal",I.original_four_basis.complete_original_descriptors.length===4&&I.original_four_basis.complete_original_descriptors.every((x,n)=>x.module===context[n].module&&x.source.bytes===context[n].pin.bytes&&x.source.sha256===context[n].pin.sha256)&&eq(C.unchanged_original_modules,context.slice(0,5).map(x=>x.module)));
  const g=graph(context,main),wg=graph(wcontext,width);
  add("graph.full17_complete_6_8_Std",g.modules.length===6&&g.edges.length===8&&eq(g.edges,d.literal_import_graph.edges)&&eq(g.external,d.literal_import_graph.external_edges)&&g.external.length===1&&g.external[0].to==="Std");
  add("graph.width_complete_7_9_Std",wg.modules.length===7&&wg.edges.length===9&&eq(wg.edges,w.graph.edges)&&eq(wg.external,w.graph.external_edges)&&wg.external.length===1&&wg.external[0].to==="Std");
  add("graph.acyclic_and_minimal_reachability",!g.cycle&&!wg.cycle&&eq(g.reached,g.modules)&&eq(wg.reached,wg.modules));
  add("context.original_five_fresh_two_separate",context.slice(0,5).every(x=>x.status.includes("ORIGINAL"))&&context[5].status==="SOURCE_ONLY_NOT_RUN"&&wcontext[6].status==="SOURCE_ONLY_NOT_RUN");
  const public17=[...strip(s).matchAll(/^theorem\s+(\S+)/gm)].map(x=>x[1]),public10=[...strip(ws).matchAll(/^theorem\s+(\S+)/gm)].map(x=>x[1]);
  add("public.exact_endpoint_names",eq(public17,["physical_three_older_six_eight_fourteen_eighteen"])&&eq(public10,["physical_six_eight_older_width"]));
  const ip=d.public_interfaces[0],wp=w.public_interfaces[0],h=decl(s,public17[0],"theorem").header,wh=decl(ws,public10[0],"theorem").header;
  const expected17=["y","z","u","v","LY","LZ","LU","LV","D","haZ","haU","haV","zy","uz","vu","bitD","prefixY"],expected10=["y","z","u","v","LY","LZ","LU","LV","D","data"];
  add("full17.binders_and_complete_header",()=>eq(names(h),expected17)&&eq(ip.outer_explicit_inputs,expected17)&&norm(h)===norm(ip.complete_header)&&ip.outer_explicit_count===17);
  add("full10.binders_and_complete_header",()=>eq(names(wh),expected10)&&eq(wp.outer_explicit_inputs,expected10)&&norm(wh)===norm(wp.complete_header)&&wp.outer_explicit_count===10);
  for(const [tag,raw,head,p,expected,ownNS] of [["full17",a,h,ip,expected17,"Direct196Nongrowth.SixEightFourteenEighteenThreeOlderIncoming."],["full10",wa,wh,wp,expected10,"Direct196Nongrowth.SixEightFourteenEighteenOlderWidth."]]){
    const m=/^example\b/m.exec(raw),sep=raw.indexOf(":=",m.index),ah=raw.slice(m.index,sep).trim(),body=raw.slice(sep+2).split(/\n#(?:check|print)/)[0].replace(/^\s*by\s+exact\s+/,"").trim();
    const htype=norm(head.replace(/^theorem\s+\S+\s*/,"")),atype=norm(ah.replace(/^example\s*/,"").replaceAll(ownNS,""));
    add(tag+".audit_complete_type_and_binders",()=>htype===atype&&eq(names(ah),expected)&&norm(ah)===norm(p.audit_complete_header)&&(raw.match(/^example\b/gm)||[]).length===1);
    add(tag+".audit_ordered_application",norm(body)===norm(p.qualified_name+" "+expected.join(" "))&&norm(body)===norm(p.ordered_application));
    add(tag+".audit_qualified_queries",raw.includes("#check @"+p.qualified_name)&&raw.includes("#print axioms "+p.qualified_name)&&imports(raw).length===1);
  }
  add("source.options_and_no_proof_shortcuts",[s,ws].every(raw=>eq([...strip(raw).matchAll(/^set_option\s+([^\n]+)/gm)].map(x=>norm(x[1])),["autoImplicit false","Elab.async false"])&&!/\b(?:sorry|admit|axiom|unsafe|partial|native_decide|by_contra)\b/.test(strip(raw))));
  add("source.no_new_canonical_or_clock_premise",![s,ws,h,wh].some(raw=>/\b(?:canonical_exists|orbit196|Canonical|Classical\.choose)\b/.test(strip(raw))));
  const fieldText=[
    "Admissible LZ z","Admissible LU u","Admissible LV v","PhysicalStep z y LZ LY","PhysicalStep u z LU LZ","PhysicalStep v u LV LU","D ≤ 1","Prefix y LY 6 8 (14 + 4 * D)",
    "4 ≤ LY","4 ≤ LZ","4 ≤ LU","4 ≤ LV","carry z LZ = 0","LY = LZ","Prefix z LZ 3 4 (7 + 2 * D)","ThreeCarryPorts z LZ 0 0 0 0 0 0",
    "carry u LU = 1","LZ = LU + 1","u 0 = 12","carry u 1 = 1","u 1 = 1 + 9 * carry u (LU - 1)","carry u 2 = carry u (LU - 1)",
    "carry u (LU - 1) ≤ 1","carry u (LU - 2) ≤ 1","carry u (LU - 3) ≤ 1","u 2 = 6 + 2 * D + 9 * carry u (LU - 2)","carry u 3 = carry u (LU - 2)",
    "carry v LV = 0","LU = LV","v 0 = 6","v 1 = 5 * carry u (LU - 1)","carry v 1 = 0","carry v (LV - 1) = 0","carry v 2 = 0",
    "carry v (LV - 2) + carry u (LU - 1) = 1","v 2 + 10 * carry u (LU - 1) = 13 + D + 4 * carry u (LU - 2)",
    "carry v 3 + carry u (LU - 1) = 1","carry v (LV - 3) = carry u (LU - 2)","(D = 0 → SevenOlderRows v u LV LU)","(D = 1 → OlderRows v u LV LU)"];
  const parsedFields=topConj(decl(s,"SixEightFourteenEighteenThreeOlderData","def").body);
  add("result.whole40_exact_same_words_widths_ports",eq(parsedFields,fieldText.map(norm))&&d.result_field_ledger.length===40&&d.result_field_ledger.every((x,n)=>x.ordinal===n+1&&norm(x.statement)===norm(fieldText[n])));
  add("result.three_carry_ports_exact",norm(decl(s,"ThreeCarryPorts","def").body)===norm("carry p 1 = l1 ∧ carry p 2 = l2 ∧ carry p 3 = l3 ∧ carry p (L - 1) = h1 ∧ carry p (L - 2) = h2 ∧ carry p (L - 3) = h3"));
  add("result.full_guarded_D0_and_D1_parents",parsedFields.at(-2)==="(D = 0 → SevenOlderRows v u LV LU)"&&parsedFields.at(-1)==="(D = 1 → OlderRows v u LV LU)"&&topConj(decl(s,"SevenOlderRows","def").body).length===13);
  const resultExpected="SixEightFourteenEighteenThreeOlderData y z u v LY LZ LU LV D ∧ 5 ≤ LV ∧ (D = 0 → 7 ≤ LV)";
  add("width.result_whole40_plus_exact_bounds",norm(decl(ws,"SixEightOlderWidthData","def").body)===norm(resultExpected)&&ws.includes("exact ⟨data, fitFive, zeroWidth⟩"));
  const destructure=/obtain\s+⟨([\s\S]*?)⟩\s*:=\s*data/.exec(ws)[1].split(",").map(x=>x.trim());
  add("width.all40_ordered_projection_bindings",destructure.length===40&&Wc.field_bindings.length===40&&Wc.field_bindings.every((x,n)=>x.ordinal===n+1&&x.binder===destructure[n]&&norm(x.statement)===norm(fieldText[n])));
  add("width.critical_projection_indices_exact",destructure[1]==="haU"&&destructure[2]==="haV"&&destructure[4]==="uz"&&destructure[15]==="portsZ"&&destructure[16]==="growingU"&&destructure[17]==="widthZU"&&destructure[25]==="thirdU"&&destructure[26]==="lowThreeU"&&destructure[28]==="widthUV"&&destructure[35]==="thirdV");
  add("width.same_growth_shifted_call",norm(ws).includes("physical_growth_shifted u z LU LZ 2 uz haU growingU (by omega)"));
  add("width.reflected_low_high_third_port_join",ws.includes("carry z 3 = 0 := portsZ.2.2.1")&&ws.includes("carry z (LZ - 3) = 0 := portsZ.2.2.2.2.2")&&ws.includes("carry z 4 = (z 3 + carry z 3) / 10 := rfl"));
  add("width.parent_full_source_audit_definition_literal",samePin(Wc.whole_parent_source,d.source)&&samePin(Wc.whole_parent_audit,d.audit)&&samePin(w.whole_parent.contract,A.full17.pin)&&norm(Wc.whole_parent_definition)===norm(d.exact_result_definitions.SixEightFourteenEighteenThreeOlderData));
  add("called_API.eleven_complete_original_headers",()=>d.complete_called_public_interfaces.length===11&&d.complete_called_public_interfaces.every(x=>{const owner=context.find(r=>r.module===x.module);return owner&&samePin(owner.pin,x.source)&&norm(decl(owner.complete_text,x.name,"theorem").header)===norm(x.complete_header)&&eq(names(x.complete_header),x.outer_explicit_inputs);}));
  add("called_API.carry_bound_namespace_and_forall",d.complete_called_public_interfaces[0].qualified_name==="DecimalDigits.carry_bounded"&&d.complete_called_public_interfaces[0].terminal_forall_arguments.length===2);
  add("imported_definitions.literal_current_basis",d.exact_imported_definitions.length===5&&d.exact_imported_definitions.every(x=>context.find(r=>r.module===x.module).complete_text.includes(x.complete_text)));
  add("width.Admissible_symmetry_parity_available",norm(decl(context[0].complete_text,"Admissible","def").body).startsWith(norm("0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧ (∀ i, i < L → q i = q (L - 1 - i)) ∧ (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)")));
  add("accepted_call.D1_full15_exact_same_v_u_z",norm(s).includes("physical_twelve_seventeen_older_rows v u z LV LU LZ haV haU vu uz targetPrefix growingU headU secondU lowTwoU")&&(strip(s).match(/\bphysical_twelve_seventeen_older_rows\b/g)||[]).length===1);
  add("accepted_call.head_one_exact_same_older_v",norm(s).includes("one_head_second_le_ten v LV haV (by omega) headV")&&(strip(s).match(/\bone_head_second_le_ten\b/g)||[]).length===1);
  add("D1.not_reproved_D0_distinct_rows",s.includes("have oneRows (oneD : D = 1) : OlderRows v u LV LU")&&s.includes("have zeroRows (zeroD : D = 0) : SevenOlderRows v u LV LU")&&!s.includes("private theorem physical_twelve_seventeen_older_rows"));
  add("ports.free_reflected_third_preserved",fieldText[24]==="carry u (LU - 3) ≤ 1"&&!parsedFields.some(x=>/^carry u \(LU - 3\) =/.test(x)));
  const profiles=[];
  for(const D of [0,1])for(const B1 of [0,1])for(const B2 of [0,1])profiles.push({D,A:B1,B:B2,z_prefix:[3,4,7+2*D],u_prefix:[12,1+9*B1,6+2*D+9*B2],v_prefix:[6,5*B1,13+D+4*B2-10*B1],v_low:[0,0,1-B1],v_reflected:[0,1-B1,B2],u_reflected_three:"C remains a free bounded bit"});
  add("display.eight_symbolic_parameter_substitutions",eq(profiles,d.scope.all_displayed_profiles)&&d.scope.profile_table_precision.includes("No admissible-completion"));
  add("conservation.full17_complete_identity",pinOK(json(C),d.conservation));
  add("conservation.full10_complete_identity",pinOK(json(Wc),w.conservation));
  const parts=C.source_parts,reassembled=parts.order.map(k=>{const t=parts.parts[k];return k!=="footer"&&!t.endsWith("\n\n")?t+"\n":t;}).join("");
  add("conservation.full_source_reconstruction",reassembled===s&&parts.order.length===14);
  add("conservation.literal_nine_private_helpers",C.literal_helpers.length===9&&C.literal_helpers.every(x=>{const donor=C.donor_sources.find(z=>samePin(z.source,x.source));return donor&&pinOK(x.complete_text,x.pin)&&donor.complete_source.includes(x.complete_text)&&s.includes(x.complete_text);}));
  add("conservation.complete_three_donor_source_audit_identities",C.donor_sources.length===3&&C.donor_sources.every(x=>pinOK(x.complete_source,x.source)&&pinOK(x.complete_audit,x.audit)));
  for(const [key,t] of Object.entries(C.scalar_and_definition_transformations)){
    let forward=t.old,valid=pinOK(t.old,t.old_pin)&&pinOK(t.new,t.new_pin);
    for(const op of t.operations){valid=valid&&forward.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before&&U.bytes(op.before)===op.before_utf8&&U.bytes(op.after)===op.after_utf8;forward=forward.slice(0,op.offset_utf16)+op.after+forward.slice(op.offset_utf16+op.before.length);}
    let inverse=forward;for(const op of [...t.operations].reverse()){valid=valid&&inverse.slice(op.offset_utf16,op.offset_utf16+op.after.length)===op.after;inverse=inverse.slice(0,op.offset_utf16)+op.before+inverse.slice(op.offset_utf16+op.after.length);}
    add("conservation.full_forward_inverse."+key,valid&&forward===t.new&&inverse===t.old&&s.includes(t.new)&&context[4].complete_text.includes(t.old));
  }
  add("conservation.fresh_module_only_no_old_type_mutation",C.inverse.fresh_module_only&&C.inverse.accepted_source_mutations===0&&C.inverse.existing_public_type_changes===0&&Wc.inverse.fresh_module_only&&Wc.inverse.parent_record_mutations===0&&Wc.inverse.old_source_or_audit_changes===0&&Wc.inverse.remove_final_record_restores_parent_context);
  const head=I.accepted_head_one,old=I.accepted_older_rows,headReceipt=JSON.parse(head.receipt.raw),oldReceipt=JSON.parse(old.complete_acceptance.raw);
  add("custody.accepted_18379_original_receipt_raw",pinOK(head.receipt.raw,head.receipt.pin)&&headReceipt.status==="passed"&&headReceipt.verification_scope==="TARGET_ONLY"&&headReceipt.same_object_preserved&&headReceipt.source.sha256===context[3].pin.sha256&&headReceipt.source.bytes===context[3].pin.bytes&&headReceipt.object.bytes===1440968&&headReceipt.object.sha256==="9e1d1584c1bf9e0382c04a574558c2c1f5780c919d9fbad76efa6a00963f8774");
  add("custody.accepted_4dd_original_receipt_raw",pinOK(old.complete_acceptance.raw,old.complete_acceptance.pin)&&oldReceipt.status==="passed"&&oldReceipt.verification_scope==="TARGET_ONLY"&&oldReceipt.same_object_preserved&&oldReceipt.source.sha256===context[4].pin.sha256&&oldReceipt.source.bytes===context[4].pin.bytes&&oldReceipt.object.bytes===1231576&&oldReceipt.object.sha256==="62f71ef75785aa57414c060b845a5fc0dd1c758178482d068a0f78c781406282");
  add("custody.descriptors_source_object_and_null_canonical_exact",[head,old].every((x,n)=>{const rec=n?oldReceipt:headReceipt,descriptor=n?context[4].original_descriptor:head.descriptor;return descriptor.module===rec.module&&descriptor.source.bytes===rec.source.bytes&&descriptor.source.sha256===rec.source.sha256&&descriptor.object.bytes===rec.object.bytes&&descriptor.object.sha256===rec.object.sha256&&rec.canonical_accepted_module_key===null&&descriptor.registry_admission_claim===false&&descriptor.replay_key===null;}));
  add("custody.accepted_audits_raw_and_endpoint_match",pinOK(head.audit.raw,head.audit.pin)&&pinOK(old.complete_audit.raw,old.complete_audit.pin)&&headReceipt.endpoints.includes("Direct196Nongrowth.ThreeElevenFifteenSixOlderIncoming.one_head_second_le_ten")&&oldReceipt.endpoints.includes("Direct196Nongrowth.TwelveSeventeenOlderRows.physical_twelve_seventeen_older_rows")&&samePin(headReceipt.imported_audit_source,head.audit.pin)&&samePin(oldReceipt.imported_audit_source,old.complete_audit.pin));
  add("custody.root_partial_two_intake_preserves_failed_gate",old.complete_root_intake.status==="TWO_SCOPED_MODULES_ACCEPTED_WHOLE_GATE_FAILED"&&old.complete_root_intake.all_checks_pass&&old.complete_root_intake.check_count===53&&old.complete_root_intake.whole_gate_passed===false&&old.complete_root_intake.accepted.some(x=>x.module===oldReceipt.module&&samePin(x.source,oldReceipt.source)&&samePin(x.acceptance,old.complete_acceptance.pin)&&x.object.sha256===oldReceipt.object.sha256&&x.future_recompile_or_replay===false));
  add("custody.accepted_rebuild_replay_and_current_actions_zero",headReceipt.accepted_dependency_rebuilds===0&&headReceipt.accepted_dependency_replays===0&&oldReceipt.accepted_dependency_rebuilds===0&&oldReceipt.accepted_dependency_replays===0&&Object.values(d.actions).every(x=>x===0)&&Object.values(w.actions).every(x=>x===0));
  add("native.new_sources_not_run_no_performance_or_scope_claim",d.native.status==="NOT_RUN"&&w.native.status==="NOT_RUN"&&d.native.performance==="UNMEASURED"&&w.native.performance==="UNMEASURED"&&d.native.current_native44_scope_change===false&&w.native.current_native44_change===false);
  const prior=JSON.parse(A.priorSupport.raw);
  add("attribution.prior_scalar_support_explicit_separate",prior.author==="/root/verification_route"&&prior.source_construction===false&&prior.whole_source_review===false&&prior.finite_enumeration===false&&prior.native==="NOT_RUN"&&prior.claims.length===2&&d.review_attribution.bounded_scalar_assistance.includes("not credited")&&d.bounded_reuse.separate_optional_scalar_support.includes("no response"));
  add("reproduction.author_checker_helper_result_identities",[[d,d.complete_reproduction],[w,w.complete_reproduction]].every(([x,r])=>pinOK(x.complete_author_checker,x.author_checker)&&pinOK(json(x.author_result),x.author_result_pin)&&pinOK(r.parser_helper.complete_text,r.parser_helper.pin)));
  const authorReproduction=[];
  for(const [label,x] of [["full17",d],["full10",w]]){
    const H=eval(x.complete_reproduction.parser_helper.complete_text);
    const result=eval("("+x.complete_author_checker+")")(U,H,x.author_checker_inputs);
    authorReproduction.push({label,executed:true,total:result.total,passed:result.passed,failed:result.failed,exact_original_result:eq(result,x.author_result),credit:"AUTHOR_REPRODUCTION_ONLY_NOT_INDEPENDENT_CHECK_CREDIT"});
  }
  return{schema:"C251_SIX_EIGHT_JOINT_INDEPENDENT_SOURCE_CHECKS_V1",reviewer:"/root/verification_route",subjects:{full17:A.full17.pin,width10:A.width10.pin},count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,author_reproduction:authorReproduction,parsed_interfaces:[{qualified:ip.qualified_name,header:h,arguments:expected17},{qualified:wp.qualified_name,header:wh,arguments:expected10}],exact_parent_fields:fieldText,scope:{source_modules:2,endpoints:2,explicit_inputs:27,accepted_providers:5,union_nodes:7,union_edges:9},native:"NOT_RUN",compilation_claim:false,accepted_original_replays:0,new_original_acquisitions:0,opaque_reads:0,ref_or_control_changes:0};
}
