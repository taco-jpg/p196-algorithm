function checkGateSourceAPI(input,H,U){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
 function check(label,pass,details){checks.push({label,pass:!!pass,...(details===undefined?{}:{details})});}
 const sources=input.sources,refs=input.references,docs=[...sources,...refs],by=Object.fromEntries(docs.map(x=>[x.module,x]));
 const old=input.old_support,current=by["P196.W20ScalarT240.Terminal22Selected16GateCompatibility"];
 for(const d of [...docs,input.old_support,...input.metadata])check("whole-source-pin:"+d.pin.git_blob,eq(H.pin(d.text),d.pin));
 for(const row of input.source_index.value.sources){
  const d=by[row.module];check("current-index-pin:"+row.module,d.pin.git_blob===row.git_blob&&d.pin.bytes===row.bytes&&d.pin.sha256===row.sha256);
  check("current-import-header:"+row.module,eq([...d.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),row.imports));
  check("current-print-list:"+row.module,eq([...d.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),row.prints));
  check("not-invoked:"+row.module,row.native_status==="NOT_INVOKED");
 }
 const own=input.own_api.value.own;
 for(const a of own){const d=by[a.module],at=d.text.indexOf(a.full),block=U.declBlock(d.text,a.name);
  check("own-complete-source:"+a.qualified_name,at>=0&&a.full.trimEnd()===block.full);
  check("own-type-separator-body:"+a.qualified_name,a.type+a.separator+a.body===a.full);
  check("own-pin:"+a.qualified_name,eq(H.pin(a.full),a.full_pin)&&eq(H.pin(a.type),a.type_pin)&&eq(H.pin(a.body),a.body_pin));
  check("own-interval:"+a.qualified_name,at>=0&&H.utf8(d.text.slice(0,at)).length===a.start_byte&&H.utf8(d.text.slice(0,at+a.full.length)).length===a.end_byte&&eq(a.source,d.pin));
  const expectedNamespace=a.module.endsWith(".Terminal22Selected16InitialGateFiltered")?"W20ScalarT240.Terminal22Selected16InitialGateFiltered":"W20ScalarT240.Terminal22Selected16GateCompatibleRows";
  check("own-shared-namespace:"+a.name,a.qualified_name===expectedNamespace+"."+a.name&&d.text.includes("namespace "+expectedNamespace+"\n"));
 }
 for(const a of input.called){const d=by[a.module],block=U.declBlock(d.text,a.name);
  check("called-whole-declaration:"+a.qualified_name,block.full===a.full&&a.type+a.separator+a.body===a.full);
  check("called-type-body-pins:"+a.qualified_name,eq(H.pin(a.full),a.full_pin)&&eq(H.pin(a.type),a.type_pin)&&eq(H.pin(a.body),a.body_pin));
  check("called-interval:"+a.qualified_name,H.utf8(d.text.slice(0,block.char_start)).length===a.start_byte&&H.utf8(d.text.slice(0,block.char_end)).length===a.end_byte&&eq(a.source,d.pin));
 }
 check("exact-own-count",own.length===21);
 check("exact-print-count",sources.reduce((n,d)=>n+[...d.text.matchAll(/^#print axioms /gm)].length,0)===12);
 check("five-kernel-equalities",(sources.map(d=>d.text).join("\n").match(/decide \+kernel/g)||[]).length===5);
 check("no-admitted-native-proof",sources.every(d=>!/\b(?:sorry|admit|native_decide)\b/.test(d.text)));
 const before="open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership JointChargeSupport",after="open ExceptionalPrefix PrefixWindow45 JointChargeSupport";
 check("whole-header-forward",old.text.replace(before,after)===current.text);
 check("whole-header-inverse",current.text.replace(after,before)===old.text);
 check("exact-21-removed-bytes",old.pin.bytes-current.pin.bytes===21);
 check("author-inverse-whole-texts",input.inverse.value.before.text===old.text&&input.inverse.value.after.text===current.text);
 check("author-inverse-full-pins",eq(input.inverse.value.before.pin,old.pin)&&eq(input.inverse.value.after.pin,current.pin));
 for(const name of ["compatibleTwo","compatibleThird","binary_gate_or","caps_phase22_gate_compatibility"])
  check("repair-preserves-declaration:"+name,U.declBlock(old.text,name).full===U.declBlock(current.text,name).full);
 check("repaired-unused-namespace",!current.text.split("\n").filter(x=>x.startsWith("open ")).some(x=>/\bPrefixTreeMembership\b/.test(x)));
 const oldOwn=input.old_own_api.value.own;
 for(let i=0;i<own.length;i++){const a=own[i],o=oldOwn[i],changed=a.module===current.module;
  check("whole-api-history:"+a.name,a.name===o.name&&a.full===o.full&&a.type===o.type&&a.separator===o.separator&&a.body===o.body&&eq(a.full_pin,o.full_pin)&&eq(a.type_pin,o.type_pin)&&eq(a.body_pin,o.body_pin));
  check("api-offset-delta:"+a.name,changed?(a.start_byte===o.start_byte-21&&a.end_byte===o.end_byte-21&&eq(a.source,current.pin)):eq(a,o));
 }
 const support=U.declBlock(current.text,"caps_phase22_gate_compatibility");
 check("actual-H14-bound-at-n11",support.body.includes("caps_three_column_row_facts width rows hc b hb 22 (by decide) 11 (by omega)")&&support.body.includes("(highCarry (b+22) (rows.getD (b+22) []) 14) f14.inward_le gates.2.1"));
 check("actual-H15-bound-at-n12",support.body.includes("caps_three_column_row_facts width rows hc b hb 22 (by decide) 12 hw15")&&support.body.includes("(highCarry (b+22) (rows.getD (b+22) []) 15) f15.inward_le gates.2.2"));
 check("explicit-width15",support.type.includes("(hw15 : 15≤width)"));
 check("same-phase22-actual-gates",support.body.includes("(caps_packed_future_gates width rows hc b hb hw15 code hcode).1"));
 const bin=U.declBlock(current.text,"binary_gate_or");
 check("binary-exhaustion-premise",bin.type.includes("(hbound : eta≤1)")&&bin.type.includes("(hg : g eta=true)")&&bin.body.includes("eta=0 ∨ eta=1")&&bin.body.includes("rcases hcases with rfl | rfl"));
 check("compatibility-two-exact",norm(U.declBlock(current.text,"compatibleTwo").body)==="gateTwo(code%2)q0||gateTwo(code%2)q1");
 check("compatibility-third-exact",norm(U.declBlock(current.text,"compatibleThird").body)==="gateThree(code%2)q0||gateThree(code%2)q1");
 const rows=by["P196.W20ScalarT240.Terminal22Selected16GateCompatibleRows"];
 check("two-filter-source-exact",norm(U.declBlock(rows.text,"pendingTwoRows").body)==="(members(Terminal22Selected16InitialFresh.pendingTwoTreecode)).filter(compatibleTwocode)");
 check("third-filter-source-exact",norm(U.declBlock(rows.text,"pendingThirdRows").body)==="(members(Terminal22Selected16InitialFresh.pendingThirdTreecode)).filter(compatibleThirdcode)");
 check("two-membership-same-premises",U.declBlock(rows.text,"caps_pending_two_mem").body.includes("List.mem_filter.mpr ⟨hmem,\n    (caps_phase22_gate_compatibility width rows hc b hb hw15 code hcode).1⟩"));
 check("third-membership-same-premises",U.declBlock(rows.text,"caps_pending_third_mem").body.includes("List.mem_filter.mpr ⟨hmem,\n    (caps_phase22_gate_compatibility width rows hc b hb hw15 code hcode).2⟩"));
 const finite=by["P196.W20ScalarT240.Terminal22Selected16GateCompatibleFinite"],single=U.declBlock(finite.text,"caps_pending_third_one_exact");
 check("singleton-uses-original-membership",single.body.includes("caps_pending_third_mem width rows hc b hb hw15")&&single.body.includes("List.mem_singleton.mp hm"));
 check("singleton-uses-same-actual-gate",single.body.includes("gateThree 1\n      ((rows.getD (b+22) []).take 15)\n      (highCarry (b+22) (rows.getD (b+22) []) 15)=true := gates.2.2"));
 check("singleton-actual-bit-bound",single.body.includes("width rows hc b hb 22 (by decide) 12 hw15).inward_le")&&single.body.includes("rw [hrow,hz,third_one_gate_zero] at hg"));
 const parent=by["P196.W20ScalarT240.Terminal22Selected16InitialProviderBranches"],cover=by["P196.W20ScalarT240.Terminal22Selected16InitialGateFiltered"];
 const pn="caps_original_selected16_initial_remaining_provider_cover",cn="caps_original_selected16_initial_gate_filtered_cover";
 const pt=U.declBlock(parent.text,pn),ct=U.declBlock(cover.text,cn);
 check("entire-original-type-preserved",pt.type.replace(pn,cn).replace("RemainingProviderCover rows b code.val","GateFilteredCover rows b code.val")===ct.type);
 check("same-original-case-code-witnesses",ct.body.includes("obtain ⟨i,code,facts,member,code_eq,correlated,providers⟩")&&ct.body.includes("exact ⟨i,code,facts,member,code_eq,correlated,"));
 check("same-original-full-call",ct.body.includes("width rows hc b hb hw12 h20 hA hB hC hD h18 hN h21 h36\n      hw15 hV hK hxy"));
 check("same-actual-code-filter-call",ct.body.includes("caps_remaining_provider_gate_filter width rows hc b hb hw15 code code_eq providers"));
 const cf=U.declBlock(cover.text,"caps_remaining_provider_gate_filter");
 check("fresh-alternative-is-identical",cf.body.includes("rcases hcover with hTwo | hFresh | hThird")&&cf.body.includes("exact Or.inr (Or.inl hFresh)"));
 check("remaining-provider-disjunction-only-filtered",norm(U.declBlock(parent.text,"RemainingProviderCover").body).replace("members(Terminal22Selected16InitialFresh.pendingTwoTreecode)","pendingTwoRowscode").replace("members(Terminal22Selected16InitialFresh.pendingThirdTreecode)","pendingThirdRowscode")===norm(U.declBlock(cover.text,"GateFilteredCover").body));
 const a=input.arithmetic,ad=input.author_data.value;
 check("independent-arithmetic-pass",a.status==="PASS"&&a.checks.every(x=>x.pass));
 check("author-input-identities",ad.pending_source===a.input_pins.pending.git_blob&&ad.gate_definitions_source===a.input_pins.packed.git_blob);
 check("author-counts-exact",eq(ad.two_counts,a.counts.after.two)&&eq(ad.third_counts,a.counts.after.third));
 check("author-total-exact",eq(ad.totals,{before:2722,kept:1944,removed:778}));
 for(const saved of ad.results){
  const rs=a.records.filter(x=>x.kind===saved.kind&&x.code===saved.code),kept=rs.filter(x=>x.retained);
  check("saved-family-counts:"+saved.name,saved.original===rs.length&&saved.kept===kept.length&&saved.removed===rs.length-kept.length);
  check("saved-accepted-family-order:"+saved.name,eq(saved.accepted,kept.map(x=>({q:x.row,eta:x.inlets.filter(e=>e.compatible).map(e=>e.eta)}))));
  for(let i=0;i<kept.length;i++)check("saved-accepted-row-inlets:"+saved.name+"/"+i,eq(saved.accepted[i],{q:kept[i].row,eta:kept[i].inlets.filter(e=>e.compatible).map(e=>e.eta)}));
 }
 const historical=input.parent_api.value.called.find(x=>x.name==="CorrelatedFiveRows"),currentCalled=input.called.find(x=>x.name==="CorrelatedFiveRows");
 check("current-correlated-definition-history",historical.full.trimEnd()===currentCalled.full&&historical.source.git_blob==="41f3292c1af405a73dbae6e797266be972c7d807"&&currentCalled.source.git_blob==="741aaa00953cf3008c1ca3d3f7dc598aecaa471d");
 const edges=[
 ["Terminal22Selected16GateCompatibility","ActualPackedCarryGates"],
 ["Terminal22Selected16GateCompatibleRows","Terminal22Selected16GateCompatibility"],
 ["Terminal22Selected16GateCompatibleRows","Terminal22Selected16InitialFreshTrees"],
 ["Terminal22Selected16GateCompatibleFinite","Terminal22Selected16GateCompatibleRows"],
 ["Terminal22Selected16InitialGateFiltered","Terminal22Selected16GateCompatibleRows"],
 ["Terminal22Selected16InitialGateFiltered","Terminal22Selected16InitialProviderBranches"],
 ["Terminal22Selected16InitialProviderBranches","Terminal22Selected16InitialTwoThird"],
 ["Terminal22Selected16InitialTwoThird","Terminal22Selected16InitialNoResidual"],
 ["ActualPackedCarryGates","PersistentThirdColumnSupport"],
 ["Terminal22Selected220IncomingCover","ThreeColumnFiveRowCarrySupport"],
 ["ThreeColumnFiveRowCarrySupport","ActualPackedCarryGates"],
 ["ThreeColumnFiveRowCarrySupport","ClockZeroFiveRowDeltaCellFinite"]
 ];
 for(const[from,to]of edges)check("exact-current-import:"+from+"->"+to,by["P196.W20ScalarT240."+from].text.split("\n").includes("import P196.W20ScalarT240."+to));
 return{schema:"p196-gate-filter-independent-source-api-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",counts:{checks:checks.length,own:own.length,called:input.called.length,prints:12,whole_current_sources:sources.length,whole_reference_sources:refs.length,accepted_row_inlet_joins:1944},checks,own,called:input.called,source_index:input.source_index.pin,author_own_api:input.own_api.pin,arithmetic:input.arithmetic_pin,author_data:input.author_data.pin,repair_inverse:input.inverse.pin,same_witness:{parent:parent.pin,current:cover.pin,exact_parent_type:pt.type,exact_current_type:ct.type},imports:edges,qualifications:{source_status:"NOT_INVOKED",kernel_decisions_executed:0,temporal_transitions:0,classifiers:0,models:0,original4238_replays:0,actual_cap_existence_claim:false,native33_support:"Parent-reported original process/axiom pass; global custody remains separate and pending."}};
}