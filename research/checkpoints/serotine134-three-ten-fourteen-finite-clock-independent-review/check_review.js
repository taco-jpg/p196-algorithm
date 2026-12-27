function reviewFiniteClock(I,H){
 const checks=[],ck=(name,ok,detail)=>checks.push({name,passed:!!ok,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const s=I.source.body,a=I.audit.body,b=I.baseline.body,f=I.foundation.body;
 function typ(text,name,kind="theorem"){const token=kind+" "+name,p=text.indexOf(token);if(p<0)throw Error(token);const start=p+token.length,end=text.indexOf(":= by",start);if(end<0)throw Error("type "+name);return text.slice(start,end);}
 const finiteName="actual196_outer_six_impossible_at_five_six_seven",completeName="actual196_three_ten_fourteen_clock_complete_continuations",baseName="actual196_three_ten_fourteen_accepted_continuations";
 const tf=typ(s,finiteName),tc=typ(s,completeName),tb=typ(b,baseName);
 ck("current source whole identity",eq(H(s),I.source.pin)&&I.source.pin.git_blob==="69cfd6698fc9c5a830784de5ef4c91a2d1c5c4fe");
 ck("current audit whole identity",eq(H(a),I.audit.pin)&&I.audit.pin.git_blob==="bbaa743cadc44af6fd9105163cc912e74623f255");
 ck("complete Foundation identity",eq(H(f),I.foundation.pin)&&I.foundation.pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ck("complete baseline identity",eq(H(b),I.baseline.pin)&&I.baseline.pin.git_blob==="3e2baeee97271636a2d49c4d9e16692abf5d5f45");
 ck("corrected pair sole initial parent",I.current_pair.parents.length===1&&I.current_pair.parents[0].sha===I.initial_pair.sha);
 ck("initial pair sole conditional final",I.initial_pair.parents.length===1&&I.initial_pair.parents[0].sha==="424ab9da02e4f46a571eb45978bc35a4b7bbf118");
 for(const key of ["source","audit"]){const frame=I.types.frames[key],old=I["initial_"+key].body,now=I[key].body;ck(key+" exact separator forward and inverse",old.split(frame.before).length===2&&now.split(frame.after).length===2&&old.replace(frame.before,frame.after)===now&&now.replace(frame.after,frame.before)===old);}
 ck("source proof tokens unchanged by separator",I.initial_source.body.replace(/\s+/g," ")===s.replace(/\s+/g," "));
 ck("two exact direct imports",eq(s.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums","import P196.Actual196NongrowthAdjacency.ThreeTenFourteenAcceptedContinuations"]));
 ck("strict source options",["set_option autoImplicit false","set_option Elab.async false","set_option linter.unusedVariables true"].every(x=>s.includes(x)));
 const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/^#print axioms.*$/gm,"");
 ck("no admitted or native proof",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(code)&&!/#eval|set_option linter\.unusedVariables false/.test(code));
 ck("exact two public endpoints",eq([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[finiteName,completeName]));
 ck("source axiom commands exact",eq(s.split("\n").filter(x=>x.startsWith("#print axioms ")),["#print axioms "+finiteName,"#print axioms "+completeName]));
 const ns="P196.Actual196NongrowthAdjacency.ThreeTenFourteenClockCompleteContinuations";
 ck("audit axiom commands exact",eq(a.split("\n").filter(x=>x.startsWith("#print axioms ")),["#print axioms "+ns+"."+finiteName,"#print axioms "+ns+"."+completeName]));
 const examples=[...a.matchAll(/^example\b/gm)].map(x=>{const start=x.index+7;return a.slice(start,a.indexOf(":= by",start));});
 ck("two entire literal audit types",examples.length===2&&examples[0]===tf&&examples[1]===tc);
 ck("full raw lengths154 and8443",H(tf).bytes===154&&H(tc).bytes===8443);
 ck("trim lengths148 and8437",H(tf.trim()).bytes===148&&H(tc.trim()).bytes===8437);
 ck("exact finite caller six",a.includes("."+finiteName+"\n    K W d hK hcanon h0"));
 ck("exact continuation caller nine",a.includes("."+completeName+"\n    k W a d ha hcanon h0 h1 h2"));
 ck("finite premise only three clocks",tf.includes("(hK : K = 5 ∨ K = 6 ∨ K = 7)")&&tf.includes("(hcanon : Canonical (orbit 196 K) d W)")&&tf.includes("(h0 : columnSum d W 0 = 6) : False"));
 const upper="v = u ∧ 7 ≤ W ∧ 7 ≤ k ∧",oldGuard="(u = 1 → 10 ≤ k →";
 ck("two contract frames each unique",tb.split(upper).length===2&&tb.split(oldGuard).length===2);
 ck("entire baseline type preserved through exactly two changes",tb.replace(upper,upper+" 10 ≤ k ∧").replace(oldGuard,"(u = 1 →")===tc);
 ck("full original caller premise unchanged",tb.slice(0,tb.indexOf(" :\n")+3)===tc.slice(0,tc.indexOf(" :\n")+3));
 ck("accepted first_steps exact API present",f.includes("theorem first_steps :\n    orbit 196 1 = 887 ∧ orbit 196 2 = 1675 ∧ orbit 196 3 = 7436 := by"));
 ck("accepted width API exact",f.includes("(hc : Canonical n d L) : decimalLength n = L := by"));
 ck("accepted value injectivity exact",f.includes("(heq : value a L = value b L) : ∀ i, i < L → a i = b i := by"));
 ck("canonical definition matches four constructor fields",f.includes("0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n"));
 ck("digit bound is uniform modulo10",s.includes("(n / 10^i) % 10 < 10 := Nat.mod_lt _ (by decide)")&&s.includes("intro i _hi"));
 ck("accepted clock3 reused once",s.split("Lychrel196.first_steps.2.2").length===2);
 for(const row of I.closed_arithmetic.successors){const prior=row.clock-1;ck("closed arithmetic successor "+row.clock,Number(String(row.from).split("").reverse().join(""))===row.reverse&&row.from+row.reverse===row.to);ck("closed Lean step target "+row.clock,s.includes("change step (orbit 196 "+prior+") = "+row.to)&&s.includes("rw [h"+prior+"]\n    decide"));}
 for(const row of I.closed_arithmetic.canonical_rows){const ds=row.digits_low_to_high;ck("explicit canonical numeral "+row.clock,ds.length===row.width&&ds.every(x=>Number.isInteger(x)&&x>=0&&x<=9)&&ds.at(-1)>0&&ds.reduce((n,x,i)=>n+x*10**i,0)===row.value&&ds[0]+ds.at(-1)===row.outer&&row.outer!==6);ck("closed canonical and outer targets "+row.clock,s.includes("Canonical "+row.value+" (decimal_digit "+row.value+") "+row.width)&&s.includes("columnSum (decimal_digit "+row.value+") "+row.width+" 0 = "+row.outer+" := by decide"));}
 ck("canonical widths identified before digits",s.includes("(DecimalQuantitativeMass.decimalLength_of_canonical n d W hd).symm.trans\n      (DecimalQuantitativeMass.decimalLength_of_canonical n e L he)\n  subst W"));
 ck("canonical exact value equality orientation",s.includes("hd.2.2.2.trans he.2.2.2.symm")&&s.includes("DecimalDigits.value_injective d e L hd.2.1 he.2.1 hvalue"));
 ck("both outer index bounds",s.includes("have hL : 0 < L := hd.1")&&s.includes("hdigits 0 hL")&&s.includes("hdigits (L-1) (by omega)"));
 ck("same outer transported using definitions",s.includes("simp only [columnSum, reflected, Nat.sub_zero, hfirst, hlast]"));
 ck("finite case split exact three",s.includes("rcases hK with rfl | rfl | rfl")&&s.includes("obtain ⟨h5,h6,h7⟩ := orbit_five_six_seven"));
 ck("baseline supplier used directly once",s.split("ThreeTenFourteenAcceptedContinuations."+baseName).length===2&&s.includes("k W a d ha hcanon h0 h1 h2"));
 ck("SAME selected witness obtained",s.includes("hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,h9,h14,h8⟩ := hselected ha1"));
 ck("outer6 extracted from SAME prefix",s.includes("have hs0 : columnSum s M 0 = 6")&&s.includes("have hp := hprefixS\n    simp only [List.cons.injEq, and_true] at hp\n    exact hp.1"));
 ck("early clocks only under original k below10",s.includes("have hk10 : 10 ≤ k := by\n    apply Decidable.byContradiction\n    intro hnot\n    have hK : k-2 = 5 ∨ k-2 = 6 ∨ k-2 = 7 := by omega"));
 ck("finite exclusion applied to same actual second row",s.includes("exact "+finiteName+" (k-2) M s hK hcanS hs0"));
 ck("old continuation fields reused verbatim",s.includes("hngS,hML,he,hue,hprefixS,hlowS,hhighS,hcases,h9,h14,fun hu1 => h8 hu1 hk10⟩"));
 ck("fresh bound belongs inside a1 only",tc.includes("(a = 1 →\n        v = u ∧ 7 ≤ W ∧ 7 ≤ k ∧ 10 ≤ k ∧"));

 const paths=[I.prefix+"/sources/ImportedAudit.lean.txt",I.prefix+"/sources/ThreeTenFourteenClockCompleteContinuations.lean.txt"].sort();
 ck("initial pair exact two source additions",I.initial_delta.length===2&&I.initial_delta.every(d=>d.status==="added")&&eq(I.initial_delta.map(d=>d.path).sort(),paths));
 ck("correction exact two source modifications",I.correction_delta.length===2&&I.correction_delta.every(d=>d.status==="modified"&&d.before.size-d.after.size===1)&&eq(I.correction_delta.map(d=>d.path).sort(),paths));
 ck("current source actual tree leaf",I.correction_delta.some(d=>d.path.endsWith("/ThreeTenFourteenClockCompleteContinuations.lean.txt")&&d.after.mode==="100644"&&d.after.type==="blob"&&d.after.sha===I.source.pin.git_blob&&d.after.size===I.source.pin.bytes));
 ck("current audit actual tree leaf",I.correction_delta.some(d=>d.path.endsWith("/ImportedAudit.lean.txt")&&d.after.mode==="100644"&&d.after.type==="blob"&&d.after.sha===I.audit.pin.git_blob&&d.after.size===I.audit.pin.bytes));

 const A=I.author_documents,api=A.api;
 ck("author docs sole corrected source parent",A.docs_metadata.parents.length===1&&A.docs_metadata.parents[0].sha===I.current_pair.sha);
 ck("author final sole docs parent",A.final_metadata.parents.length===1&&A.final_metadata.parents[0].sha===A.docs_metadata.sha);
 ck("exact35 author additions",A.docs_delta.length===35&&A.docs_delta.every(d=>d.status==="added"&&d.path.startsWith(I.prefix+"/")));
 ck("author receipt-only final",A.final_delta.length===1&&A.final_delta[0].status==="added"&&A.final_delta[0].path===I.prefix+"/PUBLICATION_READBACK.json"&&A.final_delta[0].after.sha===A.receipt_pin.git_blob&&A.final_delta[0].after.size===A.receipt_pin.bytes);
 ck("current author API origins",api.source_origin_commit===I.current_pair.sha&&api.audit_origin_commit===I.current_pair.sha&&eq(api.source_pin,I.source.pin)&&eq(api.audit_pin,I.audit.pin));
 ck("current author two literal endpoint types",api.endpoints.length===2&&api.endpoints[0].raw_public_type===tf&&api.endpoints[1].raw_public_type===tc&&api.endpoints[0].callers.length===6&&api.endpoints[1].callers.length===9);
 ck("author exact full-type forward inverse",A.type_extension.baseline_raw===tb&&A.type_extension.current_raw===tc&&A.type_extension.forward_equals_current===true&&A.type_extension.inverse_equals_baseline===true);
 ck("author95 reproduction separate",A.reproduction.result.checks_passed===95&&A.reproduction.result.checks_failed===0&&eq(A.reproduction.result.source_pin,I.source.pin)&&eq(A.reproduction.result.audit_pin,I.audit.pin));
 ck("saved full provider union matches existing authority",eq(H(I.foundation_provider_union.body),I.foundation_provider_union.pin)&&eq(I.foundation_provider_union.pin,A.foundation.provider_union_origin.complete_body_pin));
 const fp=JSON.parse(I.foundation_provider_union.body).providers.find(x=>x.module==="P196.Foundations.LychrelDigitSums");
 ck("exact accepted Foundation row",eq(fp,A.foundation.existing_saved_provider_row)&&fp.source.bytes===I.foundation.pin.bytes&&fp.source.sha256===I.foundation.pin.sha256&&fp.source.git_blob===I.foundation.pin.git_blob&&fp.accepted_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7");
 const BR=I.baseline_review,br=JSON.parse(BR.body);
 ck("complementary genuine report whole identity",eq(H(BR.body),BR.pin)&&BR.metadata.sha===BR.origin.commit);
 ck("complementary report current source and full type",br.status==="SOURCE_API_PASS_NATIVE_PENDING"&&br.source.git_blob===I.baseline.pin.git_blob&&br.source.sha256===I.baseline.pin.sha256&&br.raw_public_types[br.endpoints[0]]===tb&&br.checks_passed===265&&br.checks_failed===0&&br.blockers.length===0);
 ck("complementary reviewer distinct",br.reviewer==="/root/incoming_repair_gate"&&br.reviewer!=="/root/verification_access");
 let rr=BR.metadata.tree.sha;let ok=true;for(const p of BR.actual_path_chain){ok=ok&&p.parent_tree===rr;rr=p.entry.sha;}
 ck("complementary report actual path leaf",ok&&rr===BR.pin.git_blob&&BR.actual_path_chain.at(-1).entry.size===BR.pin.bytes);
 const failed=checks.filter(x=>!x.passed);return{schema:"p196-finite-clock-independent-checks-v1",status:failed.length?"FAIL":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,qualification:"Source/API/math review checks, with only four new closed arithmetic successor identities. Accepted proofs 和 baseline conditional review are not rerun; native acceptance remains pending."};
}
