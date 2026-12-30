function checkTwoThird(I,H,extract) {
 const checks=[],ck=(name,pass)=>{checks.push({name,pass});if(!pass)throw Error(name);};
 const flat=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=I.source,own=extract(S.text,S.module,S.path,ck),texts=new Map([...I.references,S].map(r=>[r.pin.git_blob,r]));
 for(const r of [...I.references,S])ck("source.pin."+r.module,same(H.pin(r.text),flat(r.pin)));
 for(const r of [...own,...I.called]){
  const s=texts.get(r.source.git_blob),k=r.qualified_name;
  ck(k+".source",!!s);ck(k+".source.pin",same(H.pin(s.text),flat(r.source)));
  ck(k+".reconstruct",r.type+r.separator+r.body===r.full);
  for(const f of ["full","type","body"])ck(k+"."+f+".pin",same(H.pin(r[f]),flat(r[f+"_pin"])));
  const a=H.utf8(s.text).slice(r.start_byte,r.end_byte),b=H.utf8(r.full);
  ck(k+".full.byte.interval",a.length===b.length&&a.every((x,i)=>x===b[i]));
 }
 ck("three.own",own.length===3);
 ck("one.definition",own.filter(r=>r.kind==="def").length===1);
 ck("two.prints",(S.text.match(/^#print axioms /gm)||[]).length===2);
 const final=own.find(r=>r.name==="caps_original_selected16_initial_two_third_cover");
 const prior=I.prior_final_record;
 const oldTail="InitialProviderCover rows b code.val  ",newTail="InitialTwoThirdCover rows b code.val ";
 const expected=prior.type.replace("caps_original_selected16_initial_provider_cover","caps_original_selected16_initial_two_third_cover").replace(oldTail,newTail);
 ck("original.type.exact.delta",final.type===expected);
 ck("original.type.exact.inverse",final.type.replace("caps_original_selected16_initial_two_third_cover","caps_original_selected16_initial_provider_cover").replace(newTail,oldTail)===prior.type);
 ck("original.binders.exact",S.text.includes(I.original_binders));
 ck("same.actual.obtain",S.text.includes("obtain ⟨i,code,facts,member,code_eq,correlated,initial⟩"));
 ck("same.actual.result",S.text.includes("exact ⟨i,code,facts,member,code_eq,correlated,"));
 ck("same.original.call",S.text.includes("width rows hc b hb hw12 h20 hA hB hC hD h18 hN h21 h36\n      hw15 hV hK hxy"));
 ck("phase27.derived",S.text.includes("have h27 := (Terminal20TwelvePhase27Guard.caps_phase20_low_twelve_phase27_prefix\n    width rows hc b hb (by omega) h20 hA hB hC hD h18 hN h21).1"));
 ck("same.actual.code.passed",S.text.includes("caps_initial_two_third_cover width rows hc b hb hw15 h27 h36 code.val initial"));
 ck("same.earlier.actual.call",S.text.includes("Terminal22Selected16EarlierOneExclusion.caps_earlier_one22_excluded\n        width rows hc b hb hw15 h27 h36 hOne"));
 ck("exact.two.branch",S.text.includes("· exact Or.inl hTwo"));
 ck("exact.third.branch",S.text.includes("· exact Or.inr hThree"));
 const def=own.find(r=>r.name==="InitialTwoThirdCover");
 ck("definition.same.two",def.full.includes("(rows.getD (b+22) []).take 14 ∈\n    forestMembers (Terminal22Selected16InitialFresh.initialTwoForest code)"));
 ck("definition.same.third",def.full.includes("(rows.getD (b+22) []).take 15 ∈\n    forestMembers (Terminal22Selected16InitialReduced.three22 code)"));
 ck("definition.no.one",!def.full.includes("oneTree")&&!def.full.includes("residual"));
 const ear=I.called.find(r=>r.name==="caps_earlier_one22_excluded");
 ck("closed.earlier.full.body",ear.full.trimEnd()===I.earlier_author_record.full);
 ck("closed.earlier.type",ear.type.trimEnd()===I.earlier_author_record.type);
 ck("closed.earlier.pin",ear.source.git_blob==="701d602d1d7311baa03a4b91f94c6d64342d1f30");
 ck("no.escape",!/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom |^unsafe /gm.test(S.text));
 ck("no.new.finite.evaluation",!S.text.includes("decide +kernel")&&!S.text.includes("Fin.cases"));
 const imports=[...S.text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 ck("exact.imports",same(imports,["P196.W20ScalarT240.Terminal22Selected16InitialNoResidual","P196.W20ScalarT240.Terminal22Selected16EarlierOneExclusion","P196.W20ScalarT240.Terminal20TwelvePhase27Guard"]));
 const bindings=imports.map(m=>{const r=I.references.find(r=>r.module===m);ck("direct.import.pin."+m,!!r);return{module:m,pin:r.pin};});
 return{
 api:{schema:"p196-selected16-initial-two-third-complete-api-v1",status:"AUTHOR_SOURCE_API_COMPLETE_NATIVE_PENDING",own,called:I.called,source_map:[S,...I.references].map(r=>({module:r.module,path:r.path,pin:r.pin})),counts:{own:3,called:15,full_sources:I.references.length+1},standard_library:["False.elim","Or.inl","Or.inr","Nat inequalities via omega"],qualification:"Exact declaration texts and byte intervals; no native elaboration claim."},
 comparison:{schema:"p196-selected16-initial-two-third-static-comparison-v1",status:"ALL_STATIC_CHECKS_PASS",checks,counts:{checks:checks.length,passed:checks.length,own:3,called:15,full_sources:I.references.length+1},finite_evaluation:false,native_invocation:false},
 statement_delta:{schema:"p196-selected16-initial-two-third-statement-inverse-v1",before:prior.type,after:final.type,operations:[{before:"caps_original_selected16_initial_provider_cover",after:"caps_original_selected16_initial_two_third_cover"},{before:oldTail,after:newTail}],qualification:"Exact original hypotheses and every pre-cover conclusion retained; only theorem name, final cover and recorded trailing boundary whitespace change."},
 source_index:{schema:"p196-selected16-initial-two-third-source-index-v1",status:"SOURCE_ONLY_NOT_INVOKED",records:[{module:S.module,path:S.path,pin:S.pin,imports,bindings,printed_declarations:own.filter(r=>r.kind==="theorem").map(r=>r.qualified_name)}],counts:{sources:1,declarations:3,prints:2},earlier_peer:I.earlier_peer,prior_packet:I.prior_packet}
 };
}
