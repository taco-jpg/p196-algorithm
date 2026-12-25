function verifyActual196ThirtyFour(I,U,gitBlob){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 const pin=s=>{const b=U.utf8encode(s);return {bytes:b.length,sha256:U.sha256(b),git_blob:gitBlob(b)}};
 const np=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob??x.git_blob_sha1});
 const s=I.records["sources/OuterElevenNineActual196FifthTuple34.lean.txt"].content;
 const a=I.records["sources/ImportedAudit.lean.txt"].content, api=I.api;
 const ep="actual196_nine_step_surviving_fifth_tuple_cover34",fq=api.module+"."+ep;
 const rawType=(body,name)=>{const mark="theorem "+name,p=body.indexOf(mark)+mark.length;return body.slice(p,body.indexOf(":=",p));};
 const tRaw=rawType(s,ep),t=tRaw.replace(/ $/,""),auditStart=a.indexOf("\nexample")+8,aRaw=a.slice(auditStart,a.indexOf(":=",auditStart));
 const old=I.providers.actual111_source.content,oldEp="actual196_nine_step_surviving_fifth_tuple_cover";
 const oldRaw=rawType(old,oldEp),argumentEnd=t.indexOf(" :\n    5 ≤ W 0"),args=t.slice(0,argumentEnd);
 const oldArgs=oldRaw.slice(0,oldRaw.indexOf(" :\n    5 ≤ W 0"));
 const body=s.slice(s.indexOf(" := by",s.indexOf("theorem "+ep))+6,s.indexOf("\n#print axioms",s.indexOf("theorem "+ep)));
 const imports=x=>[...x.matchAll(/^import ([^\r\n]+)$/gm)].map(m=>m[1]);
 const options=x=>[...x.matchAll(/^set_option ([^\r\n]+)$/gm)].map(m=>m[1]);
 const clean=x=>x.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\r\n]*/g,"");
 const listBlocks=x=>[...x.matchAll(/\(\[\s*(?:\(\d+, \d+, \d+, \d+\),?\s*)+\] : List \(Nat × Nat × Nat × Nat\)\)/g)].map(m=>m[0]);
 const header=(x,n)=>("theorem "+n+rawType(x,n)).trimEnd();
 for(const [name,r] of Object.entries(I.records))ck("exact-input:"+name,eq(pin(r.content),np(r.pin)),np(r.pin));
 for(const [name,r] of Object.entries(I.providers))ck("exact-provider:"+name,eq(pin(r.content),np(r.pin)),np(r.pin));
 ck("paired-source-origin",api.source.commit===I.sourceOrigin&&eq(pin(s),np(api.source)),api.source);
 ck("paired-audit-origin",api.audit.commit===I.sourceOrigin&&eq(pin(a),np(api.audit)),api.audit);
 ck("single-public-endpoint",eq([...s.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[ep])&&eq(api.endpoints,[fq]),fq);
 const helpers=["canonical_iter_agreement","iter_width_five","six_clock_prefix","canonical_initial_third_nine","three_before_window","actual196_head749_filter"];
 ck("exact-six-private-helpers",eq([...s.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]),helpers),helpers);
 ck("full-source-audit-type-byte-equality",tRaw===aRaw,{raw_bytes:pin(tRaw).bytes});
 ck("full-public-type1505",t===api.full_public_type&&eq(pin(t),np(api.full_public_type_pin))&&pin(t).bytes===1505,pin(t));
 ck("original622-byte-eight-argument-contract",args===oldArgs&&args===api.original_public_arguments&&pin(args).bytes===622&&eq(pin(args),np(api.original_public_arguments_pin)),pin(args));
 ck("public-argument-order",eq([...args.matchAll(/^\s*\((\w+) :/gm)].map(m=>m[1]),["T","hT","hcanonical","hclock","hheads","hterminal"])&&args.startsWith("\n    (T : Nat) (D : Nat → Nat → Nat) (W : Nat → Nat)"),api.audit_arguments);
 ck("exact-full-imported-application",a.includes("exact "+fq+"\n    T D W hT hcanonical hclock hheads hterminal"),api.audit_arguments);
 ck("exact-four-direct-imports",eq(imports(s),api.direct_imports),imports(s));
 ck("audit-import-exact",eq(imports(a),[api.module]),imports(a));
 ck("source-namespace",s.includes("namespace "+api.module+"\n")&&s.endsWith("end "+api.module+"\n"),api.module);
 ck("source-audit-options",eq(options(s),["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])&&eq(options(a),options(s)),options(s));
 ck("one-qualified-axiom-query-per-file",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[fq])&&eq([...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[fq]),fq);
 ck("no-proof-holes-new-axioms-or-unsafe-evaluation",!/\b(?:sorry|admit|unsafe|native_decide|run_tac)\b|^\s*axiom\b|^#eval\b/m.test(clean(s)+"\n"+clean(a)),true);
 ck("no-local-proof-option-suppression",!/(?:linter|warningAsError|set_option\s+\S+\s+false)/.test(options(s).filter(x=>!["autoImplicit false","Elab.async false"].includes(x)).join("\n")),true);
 ck("public-proof-no-omega",!/\bomega\b/.test(body),0);
 const p=I.providers,r=I.provider_reviews;
 for(const [name,review,source]of[
  ["actual111",r.actual111,p.actual111_source],
  ["finite34",r.finite34,p.finite34_source],
  ["physical",r.physical,p.physical_source]
 ]){
  ck("genuine-review-source-binding:"+name,eq(np(review.source),pin(source.content))&&review.checks_failed===0&&(review.blockers||[]).length===0,{reviewed_commit:review.reviewed_commit,status:review.status,source:review.source});
 }
 const oldFq="P196.Actual196NongrowthAdjacency.OuterElevenNineActual196FifthTuple."+oldEp;
 ck("actual111-reviewed-full-type",r.actual111.full_public_types[oldFq]===oldRaw.trim(),pin(oldRaw.trim()));
 const fEp="candidate111_filter34",fFq="P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSurvivor34."+fEp,ft=rawType(p.finite34_source.content,fEp);
 ck("finite34-reviewed-full-type",r.finite34.full_public_types[fFq]===ft.trim(),pin(ft.trim()));
 ck("actual111-imports-head74",imports(old).includes("P196.Actual196NongrowthAdjacency.OuterSevenFourThirdSupport"),imports(old));
 ck("alignment-source-exact-accepted-pin",eq(pin(p.alignment_source.content),np(api.providers.third_alignment.source)),api.providers.third_alignment);
 ck("alignment-seven-argument-type",rawType(p.alignment_source.content,"six_step_third_alignment").trim()===api.providers.third_alignment.full_type,api.providers.third_alignment.endpoint);
 ck("head74-provider-pin",eq(pin(p.head74_source.content),np(api.providers.head74.source_pin)),api.providers.head74.source_commit);
 ck("head74-output-width-and-third-support",header(p.head74_source.content,"actual196_head74_third_support").endsWith("5 ≤ W ∧ (columnSum q W 2 = 9 ∨\n      columnSum q W 2 = 17 ∨ columnSum q W 2 = 18)"),true);
 ck("prefix-provider-pin",eq(pin(p.prefix_source.content),np(api.providers.prefix_api.source)),api.providers.prefix_api.source.commit);
 ck("foundation-provider-pin",eq(pin(p.foundation.content),np(api.providers.foundation)),api.providers.foundation.commit);
 ck("finite-agreement-orientation",s.includes("exact (hrep i hi').symm.trans (hcols i hi')"),"physical = folded f = supplied folded e");
 ck("canonical-representation-actual-input",s.includes("iterPairs_representation n d (columnSum d L) L k hd (fun _ _ => rfl)"),true);
 ck("canonical-column-uniqueness-same-orbit",s.includes("canonical_columns_agree (orbit n k)\n    f e (iterPairs (columnSum d L) L k).1 W hf he"),true);
 ck("finite-domain-transport-uses-width-equality",s.includes("have hi' : i < (iterPairs (columnSum d L) L k).1 := by\n      rw [hw]\n      exact hi"),true);
 ck("whole-carry-transport-no-infinite-tail-equality",s.includes("congrArg (carry (iterPairs (columnSum d L) L k).2) hw")&&s.includes("carry_congr_upto _ _ W hagree W (Nat.le_refl W)"),true);
 ck("derived-forward-width-from-accepted-potential",s.includes("DecimalWidthGrowth.width_lower_potential q L k ha\n  rw [h0] at hp\n  change k + 4 * L ≤ 4 * (iterPairs q L k).1 + 1 at hp"),true);
 ck("lowerPotential-seven-definition",p.foundation.content.includes("| 6 | 7 | 8 | 9 | 10 => 1"),true);
 ck("six-clock-literal-preserved",s.includes("private theorem six_clock_prefix (k : Fin 6)")&&s.includes("([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0 =\n      ([0, 1, 0, 1, 0, 0] : List Nat).getD k.val 0"),true);
 ck("finite-index-clock-transport",s.includes("let j : Fin 10 := ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩\n    let l : Fin 9 := ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩\n    exact ((hagree j).2.2.trans (hclock l)).trans (six_clock_prefix k)"),true);
 ck("heads-agreement-restricted-to-derived-width",s.includes("(hcols 0 (Nat.lt_of_lt_of_le (by decide : 0 < 5) hwk)).trans\n        (hheads k).1")&&s.includes("(hcols 1 (Nat.lt_of_lt_of_le (by decide : 1 < 5) hwk)).trans\n        (hheads k).2"),true);
 ck("alignment-actual-seven-argument-call",s.includes("six_step_third_alignment\n      q (W 0) ha hL hclock6 hheads' hthird).1"),true);
 ck("original111-eight-argument-call",s.includes(oldEp+"\n      T D W hT hcanonical hclock hheads hterminal"),true);
 ck("width-is-derived-not-caller-premise",body.includes("have hwidth : 5 ≤ W 0 := hcover.1")&&!args.includes("5 ≤ W 0"),true);
 ck("time-guard-three-before-window",s.includes("private theorem three_before_window (T : Nat) (hT : 12 ≤ T) :\n    3 ≤ T - 9 := by\n  omega")&&body.includes("have ht : 3 ≤ T - 9 := three_before_window T hT"),true);
 ck("head74-call-on-original-row-zero",body.includes("actual196_head74_third_support\n      (T - 9) (D 0) (W 0) ht hc0 h0 h1).2"),true);
 ck("forward-orbit-time-transport",body.includes("rw [← LychrelCertificates.orbit_add 196 (T - 9) k.val]\n    exact hcanonical k"),true);
 ck("initial-third-derived-on-same-supplied-rows",body.includes("canonical_initial_third_nine (orbit 196 (T - 9))\n      D W hcanonical' hwidth hclock hheads hsupport"),true);
 ck("actual-canonical-ancestor-existence",s.includes("canonical_exists (orbit 196 (t - 3))\n    (orbit_positive 196 (by decide) (t - 3))"),true);
 ck("ancestor-time-addition-exact",s.includes("rw [← LychrelCertificates.orbit_add 196 (t - 3) 3,\n      Nat.sub_add_cancel ht]\n    exact hq"),true);
 ck("same-ancestor-canonical-agreement",s.includes("canonical_iter_agreement (orbit 196 (t - 3))\n    d q L W 3 hd hq'"),true);
 ck("ancestor-admissibility-from-actual-canonical",s.includes("NormalizationBridge.canonical_admissible (orbit 196 (t - 3)) d L hd"),true);
 ck("physical-filter-six-actual-arguments",s.includes("three_step_head749_fourth_fifth_filter\n      (columnSum d L) L ha hp0 hp1 hp2"),true);
 ck("physical-heads-three-same-row-transports",[0,1,2].every(i=>s.includes("(hagree.2.1 "+i+" (Nat.lt_of_lt_of_le (by decide : "+i+" < 5) hW)).trans h"+i)),true);
 ck("physical-fourth-fifth-same-supplied-row",s.includes("rw [hagree.2.1 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hW),\n    hagree.2.1 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hW)] at hf"),true);
 ck("public-physical-filter-call-keeps-D0-W0",body.includes("actual196_head749_filter (T - 9) (D 0) (W 0)\n    ht hc0 hwidth h0 h1 hthird"),true);
 ck("finite-filter-exact-coordinate-and-proof-order",body.includes("candidate111_filter34\n      (columnSum (D 0) (W 0) 3) (columnSum (D 0) (W 0) 4)\n      (columnSum (D 6) (W 6) 3) (columnSum (D 6) (W 6) 4)\n      hcover.2 hf"),true);
 const newLists=listBlocks(t),oldLists=listBlocks(oldRaw),finiteLists=listBlocks(ft);
 ck("literal-list-counts",newLists.length===1&&oldLists.length===1&&finiteLists.length===2,{new:newLists.length,original:oldLists.length,finite:finiteLists.length});
 ck("original111-list-equal-finite-input",oldLists[0]===finiteLists[0],pin(oldLists[0]));
 ck("new34-list-equal-finite-conclusion",newLists[0]===finiteLists[1],pin(newLists[0]));
 ck("exact34-literals-without-filter-rerun",[...newLists[0].matchAll(/\(\d+, \d+, \d+, \d+\)/g)].length===34,34);
 ck("no-caller-membership-filter-or-third-premise",!/[∈]|hthird|hfilter|hwidth|hancestor/.test(args),true);
 ck("three-and-six-times-kept-separate",body.includes("(D 6) (W 6) 3")&&s.includes("d q L W 3 hd hq'")&&!body.includes("D (6 - 3)"),true);
 ck("primary-orbit-add-signature",I.excerpts.orbit_add.declaration==="theorem orbit_add (n a b : Nat) :\n    orbit n (a + b) = orbit (orbit n a) b",I.excerpts.orbit_add);
 ck("primary-Nat-sub-add-cancel",p.official_nat.content.includes("theorem sub_add_cancel {n m : Nat} (h : m ≤ n) : n - m + m = n"),p.official_nat.origin);
 return {schema:"p196-actual19634-static-binding-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,
  type_framing:{raw_declared_bytes:pin(tRaw).bytes,public_type_bytes:pin(t).bytes,argument_bytes:pin(args).bytes,audit_file_bytes:pin(a).bytes},
  full_public_type:t,public_arguments:args,
  no_Lean_execution:true,no_provider_proof_repetition:true,no_state_enumeration:true};
}