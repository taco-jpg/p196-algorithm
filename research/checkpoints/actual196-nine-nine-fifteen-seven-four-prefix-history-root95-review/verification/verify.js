module.exports = function reviewR4(x,H,inverse){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(label,pass)=>checks.push({label,pass:!!pass}),pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const {source,audit,api,closure,reuse,dependencies,finite,reference,suppliers}=x,ep=api.public[0];
 ck("exact source14873 and audit3903",pin(H(source),api.source)&&pin(H(audit),api.audit));
 ck("full169-byte six-caller type",pin(H(ep.type),ep.pin)&&ep.pin.bytes===169&&source.includes("theorem "+ep.name+"\n"+ep.type+" := by")&&audit.includes("example\n"+ep.type+" := by")&&eq(ep.callers,["k","W","d","hW","can","word"]));
 for(const d of api.definitions)ck("definition "+d.name,pin(H(d.body),d.pin)&&source.includes(d.body));
 const hist=api.definitions.find(d=>d.name==="FourPrefixHistory"),body=hist.body.slice(hist.body.indexOf(":=")+2).trim();
 ck("complete2168-byte history in external audit",hist.pin.bytes===2168&&audit.includes("FourPrefixHistory k W d ↔ ("+body+") := Iff.rfl"));
 let entries=0;for(const r of finite.rows){const y=inverse(r.word);entries+=y.preds.length;ck("original4 row "+r.word.join(","),eq(y.ng,r.nongrowing)&&eq(y.g,r.growing)&&eq(y.preds,r.complete));}
 ck("14 distinct rows and28 entries only",finite.rows.length===14&&new Set(finite.rows.map(r=>r.word.join(","))).size===14&&entries===28&&finite.original_nine_entry_evaluations===0&&finite.original_ten_entry_evaluations===0&&finite.full_width_or_orbit_enumerations===0);
 ck("two accepted helper bodies are literal",reuse.relocations.length===2&&reuse.relocations.every(r=>source.includes(r.current_declaration)&&pin(H(r.current_declaration),r.current_pin)&&pin(H(r.original_declaration),r.original_pin)&&r.current_declaration.split(":= by")[1]===r.original_declaration.split(":= by")[1]));
 for(const d of dependencies.interfaces)ck("interface "+d.name,pin(H(d.full_header),d.pin)&&suppliers[d.module].includes(d.full_header));
 const refs=new Map(reference.accepted_providers.map(r=>[r.module,r]));
 for(const r of closure.accepted_providers){const a=refs.get(r.module);ck("accepted provider "+r.module,!!a&&pin(H(suppliers[r.module]),r.source)&&pin(r.source,a.source)&&pin(r.object,a.object)&&eq(r.imports,a.imports));}
 ck("five accepted and zero pending",closure.accepted_provider_count===5&&closure.accepted_providers.length===5&&closure.pending_dependency_count===0&&closure.pending_dependencies.length===0&&closure.raw_object_acquisitions===0&&closure.provider_rebuilds===0&&closure.provider_replays===0);
 const names=new Set(closure.accepted_providers.map(r=>r.module)),edges=closure.accepted_providers.flatMap(r=>r.imports.filter(m=>m.startsWith("P196.")).map(m=>[r.module,m]));
 ck("four-edge closed dependency graph",eq(edges,closure.graph.edges)&&edges.length===4&&edges.every(([a,b])=>names.has(a)&&names.has(b))&&closure.graph.holes.length===0&&closure.graph.cycles.length===0);
 ck("exact direct imports",eq(source.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)),["Lean",...closure.direct_imports]));
 ck("same predecessor map and complete original inverse",source.includes("previous_columns k W d clock can")&&source.includes("exact ⟨e,K,earlier,width,join,room,member⟩"));
 ck("two nongrowing widths remain W",source.includes("have uSame : U=W := by simpa [nextWidth,uzero] using uwidth")&&source.includes("have vSame : V=W := by simpa [nextWidth,vzero] using vwidth"));
 ck("bad1,3,14,5 uses accepted actual outer-one bound",source.includes("actual196_outer_one_tail_constraints k d W can hW head")&&source.includes("have upper : 14≤3+9 := (tail.2.2.2 (by decide)).2"));
 ck("large-head classifier has the correct full namespace",(source.match(/OverflowNormalizationNine\.outer_large_overflow/g)||[]).length===2);
 ck("same four actual clocks and physical carries",["(k-1)","(k-1-1)","(k-1-1-1)","(k-1-1-1-1)"].every(t=>body.includes("orbit 196 "+t))&&body.includes("DecimalDigits.carry (columnSum w J) J=b")&&body.includes("DecimalDigits.carry (columnSum z L) L+b=1"));
 ck("exact common smaller width and correlated branches",body.includes("b<2 ∧ 5≤J ∧ 5≤L ∧ J+b=W ∧ L+1=J+b ∧ L+1=W")&&source.includes("exact low.2.2.1.trans low.2.1")&&source.includes("rw [high.2.2.1]\n      exact high.2.1")&&body.includes("(wordPrefix (columnSum w J) 4,wordPrefix (columnSum z L) 4)∈highFourthPairs"));
 ck("all four actual compatibility relations retained",source.includes("actual_noOverflow (columnSum u W) W 0 4")&&source.includes("actual_noOverflow (columnSum v W) W 0 4")&&source.includes("actual_longCompatible (columnSum w J) J 4")&&source.includes("actual_longCompatible (columnSum z L) L 4"));
 ck("source-only with no proof escapes",api.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_invocations===0&&closure.native_invocations===0&&!/\b(sorry|admit|native_decide|axiom)\b/.test(source+"\n"+audit));
 const failed=checks.filter(c=>!c.pass);
 return{schema:"Root95IndependentGenericR4Review/v1",status:failed.length?"SOURCE_API_REVIEW_FAIL":"SOURCE_API_PASS_NATIVE_PENDING",passed:checks.length-failed.length,failed:failed.length,checks,candidate:{commit:"ebc06755028d2ed96f1c4676aa6b3213f5dd145c",source:api.source,audit:api.audit},new_original4_rows:14,new_original4_entries:28,original9_inverse_calls:0,original10_inverse_calls:0,accepted_supplier_replays:0,raw_object_acquisitions:0,native_invocations:0,qualification:"Independent source/API/finite-data review, not Lean compilation. Reviewer authored the older five-provider projection; no new independence credit for that prior projection."};
};
