function compact(s){return s.replace(/\s/g,"");}
function declaration(s,mark){let p=s.indexOf(mark);if(p<0)throw Error("missing "+mark);p+=mark.length;const groups=[];while(true){while(/\s/.test(s[p]||""))p++;if(s[p]!=="(")break;const a=p;let d=0;do{if(s[p]==="(")d++;if(s[p]===")")d--;p++;}while(d>0);groups.push(s.slice(a,p));}while(/\s/.test(s[p]||""))p++;if(s[p]!==":")throw Error("colon");const end=s.indexOf(":=",p);return{groups,args:groups.flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/)),result:s.slice(p+1,end).trim()};}
function firstConj(s){s=s.trim();if(s[0]!=="(")throw Error("outer");let d=0,p=0;do{if(s[p]==="(")d++;if(s[p]===")")d--;p++;}while(d>0);return{first:s.slice(1,p-1).trim(),tail:s.slice(p).trim()};}
function privatePart(s,name){const a=s.indexOf("private theorem "+name);if(a<0)throw Error(name);let end=s.length;for(const key of["\nprivate theorem ","\ntheorem "]){const p=s.indexOf(key,a+1);if(p>=0)end=Math.min(end,p);}return s.slice(a,end).trim();}
function between(s,a,b){const x=s.indexOf(a);if(x<0)throw Error(a);const y=s.indexOf(b,x+a.length);if(y<0)throw Error(b);return s.slice(x,y).trim();}
function argumentsOf(s){const xs=[];let d=0,word="";for(const c of s.trim()){if(/\s/.test(c)&&d===0){if(word){xs.push(word);word="";}continue;}word+=c;if(c==="(")d++;if(c===")")d--;}if(word)xs.push(word);return xs;}

const old=declaration(input.zero_source,"theorem residual_third_zero_nine_frontier");
const oldAudit=declaration(input.zero_audit,"example");
const extras=[
"(k j c b f a e : Nat → Nat)",
"(hm : Admissible Q m)",
"(hk : Admissible (Q+1) k)",
"(hj : Admissible (Q+1) j)",
"(hc : Admissible (Q+1) c)",
"(hb : Admissible (Q+1) b)",
"(hf : Admissible (Q+1) f)",
"(ha : Admissible (Q+2) a)",
"(he : Admissible (Q+3) e)",
"(hMGrow : carry m Q=1)",
"(hKZero : carry k (Q+1)=0)",
"(hJZero : carry j (Q+1)=0)",
"(hCZero : carry c (Q+1)=0)",
"(hBZero : carry b (Q+1)=0)",
"(hFGrow : carry f (Q+1)=1)",
"(hAGrow : carry a (Q+2)=1)",
"(hMK : ∀ i, i < Q+1 → nextColumns m Q i=k i)",
"(hKJ : ∀ i, i < Q+1 → nextColumns k (Q+1) i=j i)",
"(hJC : ∀ i, i < Q+1 → nextColumns j (Q+1) i=c i)",
"(hCB : ∀ i, i < Q+1 → nextColumns c (Q+1) i=b i)",
"(hBF : ∀ i, i < Q+1 → nextColumns b (Q+1) i=f i)",
"(hFA : ∀ i, i < Q+2 → nextColumns f (Q+1) i=a i)",
"(hAE : ∀ i, i < Q+3 → nextColumns a (Q+2) i=e i)",
"(hKLow6 : carry k 6=1)",
"(hJLow6 : carry j 6=0)",
"(hCLow6 : carry c 6=1)",
"(hBLow6 : carry b 6=0)",
"(hKBack6 : backCarry k (Q+1) 6=0)",
"(hJBack6 : backCarry j (Q+1) 6=1)",
"(hCBack6 : backCarry c (Q+1) 6=0)",
"(hBBack6 : backCarry b (Q+1) 6=1)",
"(hF5 : f 5=6)",
"(hA5 : a 5=14)",
"(hEBack6 : backCarry e (Q+3) 6=1)"
];
const groups=[...old.groups,...extras],args=groups.flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/));
const result="("+old.result+") ∧\n    (m 6 = 3 ∨ m 6 = 12)";
const auditResult="("+oldAudit.result+") ∧\n    (m 6 = 3 ∨ m 6 = 12)";
const ns="P196.Direct196Nongrowth.ResidualThirdForwardZeroExclusion";
const name="residual_third_f6_three_twelve";
const setup="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory DecimalZeroGap\nopen P196.Direct196Nongrowth\nopen P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier\n";
const proof="  have hOld := ResidualThirdZeroNineFrontier.residual_third_zero_nine_frontier\n    __OLD_ARGS__\n  have hForwardRoom : 8 < Q := by omega\n  have hM5Form : m 5 = 6+9*1 := by omega\n  have hMLow6 : carry m 6 = 1 := by\n    have heq := column_equation m 5\n    have hout := output_bounded m 5\n    have hbit := carry_bounded m Q hm.2.2.1 5 (by omega)\n    simp only [Nat.reduceAdd] at heq\n    rw [hm5] at heq\n    omega\n  have hNoZero : m 6 ≠ 0 := by\n    intro hZero\n    have hZeroColumns := hOld.1.2.2.2.1 hZero\n    have hM7 : m 7 = 0 := hZeroColumns.2.2.2.2.2.2.2.1\n    have hUpper : m 8 ≤ 4 := (hOld.2 hZero).1\n    have hForward := OlderThirdZeroDepartureNineBlock.physical_zero_zero_nine_block\n      m k j c b f a e Q 1 hm hk hj hc hb hf ha he hForwardRoom\n      hMGrow hKZero hJZero hCZero hBZero hFGrow hAGrow\n      hMK hKJ hJC hCB hBF hFA hAE\n      hM5Form hMLow6 hKLow6 hJLow6 hCLow6 hBLow6\n      hKBack6 hJBack6 hCBack6 hBBack6 hF5 hA5 hEBack6 hZero hM7\n    have hLower : 9 ≤ m 8 := hForward.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1\n    omega\n  have hCases := OlderThirdZeroDepartureNineBlock.physical_zero_one_zero_one_forward_cases\n    m k j c b Q 1 hm hk hj hc hb (by omega)\n    hMGrow hKZero hJZero hCZero\n    (hMK 6 (by omega)) (hKJ 6 (by omega))\n    (hJC 6 (by omega)) (hCB 6 (by omega))\n    hM5Form hMLow6 hKLow6 hJLow6 hCLow6\n    hKBack6 hJBack6 hCBack6 hBBack6\n  refine ⟨hOld, ?_⟩\n  rcases hCases with hZero | hThree | hNine | hTwelve\n  · exact False.elim (hNoZero hZero.1)\n  · exact Or.inl hThree.1\n  · exact False.elim (hOld.1.2.2.1 hNine.1)\n  · exact Or.inr hTwelve.1\n".replace("__OLD_ARGS__",old.args.join(" "));

const source="import P196.Direct196Nongrowth.ResidualThirdZeroNineFrontier\nimport P196.Direct196Nongrowth.OlderThirdZeroDepartureNineBlock\n\n/-!\nSOURCE_ONLY_UNCOMPILED.\nThe entire original zero-frontier full26 result is retained.\nThe F5=6 forward carry frame excludes M6=0 by M8<=4 and9<=M8.\nThe remaining full30 cases reduce to M6=3 or12.\nNo fixed width or M6=0 caller hypothesis is added.\n-/\n"+setup+"\nnamespace "+ns+"\n\ntheorem "+name+"\n    "+groups.join("\n    ")+" :\n    "+result+" := by\n"+proof+"\n#print axioms "+name+"\nend "+ns+"\n";
const audit="import "+ns+"\n\n"+setup+"\n#check @"+ns+"."+name+"\n#print "+ns+"."+name+"\n#print axioms "+ns+"."+name+"\n\nexample\n    "+groups.join("\n    ")+" :\n    "+auditResult+" := by\n  exact "+ns+"."+name+"\n    "+args.join(" ")+"\n";
const metadata={schema:"p196-group3-F6-zero-exclusion-full-endpoint-v1",module:ns,endpoint:ns+"."+name,full:1,arguments:args.length,argument_names:args,old26_domain:old.groups,additional_groups:extras,whole_parent_result_retained:true,audit_literal_old_result_expanded:true,status:"SOURCE_ONLY_UNCOMPILED",source_pins:input.pins,conclusion:"Same group3 upstream rows and F5=6 forward frame force M6=3 or12. M6=0 contradicts M8<=4 and9<=M8; M6=9 is excluded by the unchanged old26 result.",no_fixed_width:true,no_new_M6_zero_hypothesis:true,no_global_P196_exclusion:true,native:0};
return {source,audit,metadata};
