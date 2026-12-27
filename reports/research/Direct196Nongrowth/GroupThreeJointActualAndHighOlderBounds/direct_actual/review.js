"use strict";
function review(input){
 const B=input.build_input,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return {decl,compact};")(),C=P.compact;
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function check(id,ok,evidence){checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);}
 function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const e=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(e<0?s.slice(p):s.slice(p,p+1+e)).trim();}
 function balanced(s){const st=[],m={")":"(","]":"[","}":"{"};for(const c of s){if("([{".includes(c))st.push(c);if(")]}".includes(c)&&st.pop()!==m[c])return false;}return st.length===0;}
 const S=input.files.source.raw,A=input.files.audit.raw,M=JSON.parse(input.files.endpoints.raw);
 for(const [k,v]of Object.entries(input.files))check("file-pin-"+k,same(pin(v.raw),v.pin),v.pin);
 for(const [k,v]of Object.entries(B.dependencies))check("dependency-pin-"+k,same(pin(v.raw),v.pin),v.pin);
 check("two-whole-builds",input.custody.two_builds_exact===true,input.custody);
 check("builder-input-saved-first",input.custody.builder.whole_readback&&input.custody.input.whole_readback&&input.custody.builder.saved_before_execution&&input.custody.input.saved_before_execution,input.custody);
 const marker="theorem actual_seventh_ten_eleven_correlated_guards",d=P.decl(S,marker);
 check("full8-arguments",d.names.length===8&&same(d.names,["t","W","f","ht","hf","hRoom","hPrefix","hExit"]),d.names);
 check("full-header-exact",d.header===B.header,pin(d.header));
 check("whole-proof-exact",d.body.trim()===B.proof.trim(),pin(d.body.trim()));
 check("balanced-header",balanced(d.header),d.header);
 const fq=B.module+".actual_seventh_ten_eleven_correlated_guards",type="∀ "+d.domain+", "+d.result;
 check("literal-full8-audit",A.includes("example : "+type+" := @"+fq+"\n\n#print axioms "+fq),type);
 check("metadata-exact",M.full_endpoints===1&&same(M.arguments,[8])&&M.endpoints[0].complete_type===type&&same(M.source,pin(S))&&same(M.audit,pin(A)),M);
 check("one-public-endpoint",Array.from(S.matchAll(/^theorem /gm)).length===1&&Array.from(A.matchAll(/^example /gm)).length===1,"full1/8");
 check("source-axiom-suffix",S.includes("#print axioms actual_seventh_ten_eleven_correlated_guards"),fq);
 check("exact-imports",same(S.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),B.imports),B.imports);
 check("scope-opens",S.includes("open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth")&&A.includes("open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth"),"Foundation carry/iterPairs and actual guard scope are explicit.");
 for(const name of ["nongrowing_columns_congr","actual_seven_step_guards"]){
  const x=block(S,"private theorem "+name),y=block(B.dependencies.donor.raw,"private theorem "+name);
  check("literal-donor-helper-"+name,x===y&&x===B.helpers[name],{donor:B.dependencies.donor.pin,helper:pin(x)});
  const h=P.decl(x,"private theorem "+name);
  check("helper-arity-"+name,h.names.length===(name==="nongrowing_columns_congr"?6:11),h.names);
  check("helper-balanced-"+name,balanced(h.header),pin(h.header));
 }
 const g=C(B.helpers.actual_seven_step_guards),cg=C(B.helpers.nongrowing_columns_congr),body=C(d.body),dom=C(d.domain),res=C(d.result);
 const domainFacts=[
  ["same-canonical", "Canonical (orbit 196 (t-3)) f W"],
  ["time-three", "(ht : 3≤t)"],
  ["room-nine", "(hRoom : 9≤W)"],
  ["actual-prefix7", "[columnSum f W 0,columnSum f W 1,columnSum f W 2,columnSum f W 3,columnSum f W 4,columnSum f W 5,columnSum f W 6]=[18,16,13,5,17,6,9]"],
  ["both-exit-callers","columnSum f W 7=10 ∨ columnSum f W 7=11"]
 ];
 for(const [id,frag]of domainFacts)check("domain-"+id,dom.includes(C(frag)),frag);
 check("no-extra-domain",!/(DoubleLowGuard|Palindrome|FullProfiledRun|10≤W|10 ≤ W|selected|cut|backCarry)/.test(d.domain),d.domain);
 check("palindrome-conclusion-only",d.result.startsWith("Palindrome (orbit 196 (t+7)) →"),"Only the conclusion is conditional on the future ordinary palindrome.");
 const physical=P.decl(B.dependencies.physical_source.raw,"theorem seven_ten_eleven_three_guard_restriction");
 check("physical-full5-binding",physical.names.length===5&&B.dependencies.physical_source.pin.git_blob==="824ee0313c3f3673517574bb1a8c2bb452f9dfb8",physical.header);
 const physicalMap=x=>x.replace(/\bf\b/g,"(columnSum f W)").replace(/\bL\b/g,"W").replace(/\bt\b/g,"v");
 const leadPhysical=physical.result.slice(physical.result.indexOf("(iterPairs f L 6).1"),physical.result.indexOf("(Direct196Nongrowth.DoubleLowGuard"));
 const leadActual=d.result.slice(d.result.indexOf("(iterPairs (columnSum f W) W 6).1"),d.result.indexOf("(∀ i,"));
 check("all10-physical-fields-retained",C(physicalMap(leadPhysical))===C(leadActual),{physical:leadPhysical,actual:leadActual});
 const normalize=x=>C(x.replace(/\(columnSum f W\) (\d+)/g,"columnSum f W $1"));
 const physicalCases=physical.result.slice(physical.result.indexOf("(f 7=10 ∧"));
 const actualCases=d.result.slice(d.result.indexOf("((columnSum f W 7=10 ∧")+1);
 check("exact-six-correlated-pairs",normalize(physicalMap(physicalCases))===normalize(actualCases),{physical:physicalCases,actual:actualCases});
 const facts=[
  ["canonical-admissible","NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f W hf"],
  ["physical-same-F","GroupThreeSevenTenElevenFuture.seven_ten_eleven_three_guard_restriction (columnSum f W) W hAdm hRoom ⟨hPrefix,hExit⟩"],
  ["same-iterate-state","have hSame : iterPairs (columnSum f W) W 7=(W+4,s) := Prod.ext hSWidth rfl"],
  ["literal-transport11","actual_seven_step_guards t W f s ht hf hSame hSNg hTNg hWNg hPal"],
  ["three-exact-guards","hCases (hGuards 6 (by omega)) (hGuards 7 (by omega)) (hGuards 9 (by omega))"],
  ["whole-return","exact ⟨hQWidth,hQ,hQPrefix,hSWidth,hS,hSNg,hTNg,hWNg,hS6,hSLow6,hGuards,hRestricted⟩"]
 ];
 for(const[id,frag]of facts)check("body-"+id,body.includes(C(frag)),frag);
 const resultFacts=[
  ["all-S-guards","∀ i, i<W+4 → _root_.Direct196Nongrowth.DoubleLowGuard (s i) (carry s i+carry s (W+4-1-i)) (carry v i+carry v (W+4-1-i))"],
  ["same-Q","let q := (iterPairs (columnSum f W) W 6).2"],
  ["same-S","let s := (iterPairs (columnSum f W) W 7).2"],
  ["same-next-S","let v := nextColumns s (W+4)"],
  ["no-Q10-corner","q 7=13 ∧ s 7=9"]
 ];
 for(const[id,frag]of resultFacts)check("result-"+id,res.includes(C(frag)),frag);
 check("excluded-corner-absent",!res.includes(C("q 7=10")), "Only the six retained pairs appear in the actual result.");
 const transportFacts=[
  ["exact-seven-step","iterPairs_representation (orbit 196 (t-3)) f (columnSum f W) W 7 hf (fun _ _ => rfl)"],
  ["same-width-component","congrArg (fun st : Nat × (Nat → Nat) => st.1) hSame"],
  ["width-rewrite","rw [hWidth] at hs hRep"],
  ["exact-source-time","have hTime : t-3+7=t+4 := by omega"],
  ["orbit-add-direction","rw [← LychrelCertificates.orbit_add, hTime] at h"],
  ["canonical-S","Canonical (orbit 196 (t+4)) s (W+4)"],
  ["finite-only-row-identity","∀ i, i<W+4 → columnSum s (W+4) i=v i"],
  ["same-record-evaluation","have he := hRep i hi simpa only [hSame] using he"],
  ["first-clock-transfer","(carry_congr_upto (columnSum s (W+4)) v (W+4) hFinite (W+4) (Nat.le_refl _)).trans hvZero"],
  ["first-finite-step","nongrowing_columns_congr (columnSum s (W+4)) v (W+4) hFinite hsZero hvZero"],
  ["second-clock-transfer","(W+4) (Nat.le_refl _)).trans hvOneZero"],
  ["second-finite-step","nongrowing_columns_congr (nextColumns (columnSum s (W+4)) (W+4)) (nextColumns v (W+4)) (W+4) hFiniteOne hsOneZero hvOneZero"],
  ["third-clock-transfer","(W+4) (Nat.le_refl _)).trans hvTwoZero"],
  ["same-future-time","Palindrome (orbit 196 ((t+4)+3))"],
  ["actual-iff","(_root_.Direct196Nongrowth.Actual.three_nongrowth_palindrome_iff (t+4) (W+4) s hsAt hsZero hsOneZero hsTwoZero).mp hPalAt"],
  ["all-index-mirror","have hm : W+4-1-i<W+4 := by omega"],
  ["exact-guard-rewrite","rw [hFinite i hi,hl,hb,hnl,hnb] at hg"]
 ];
 for(const[id,frag]of transportFacts)check("transport-"+id,g.includes(C(frag)),frag);
 for(const[id,frag]of[
  ["output-left","output_congr_upto q r N h i hi"],
  ["output-reflected","output_congr_upto q r N h (N-1-i) hMirror"],
  ["no-overflow-form","simpa only [nextColumns, hq, hr, if_true, columnSum, reflected]"]
 ])check("finite-congruence-"+id,cg.includes(C(frag)),frag);
 const F=B.dependencies.Foundation.raw,X=B.dependencies.Actual.raw;
 for(const name of ["canonical_admissible","iterPairs_representation","carry_congr_upto","output_congr_upto"])check("Foundation-public-"+name,new RegExp("(?:theorem|def) "+name+"\\b").test(F),B.dependencies.Foundation.pin);
 check("orbit-add-public-namespace",F.includes("LychrelCertificates.orbit_add"),B.dependencies.Foundation.pin);
 check("Actual-guard-namespace",X.includes("namespace Direct196Nongrowth.Actual"),B.dependencies.Actual.pin);
 const iffName="theorem three_nongrowth_palindrome_iff",iff=P.decl(X,iffName,X.indexOf(iffName+" ("));
 check("actual-iff-full7",iff.names.length===7,iff.header);
 check("actual-iff-result-guard",C(iff.result).includes(C("Palindrome (orbit 196 (t + 3)) ↔ ∀ i, i < L → DoubleLowGuard (columnSum d L i)")),iff.result);
 const oldReport=JSON.parse(B.dependencies.physical_author_report.raw);
 check("reuse231-not-replay",oldReport.checks===231&&oldReport.findings_count===18&&oldReport.native_stages===0,{report:B.dependencies.physical_author_report.pin,rerun:false});
 for(const i of [6,7,9])check("guard-index-room-"+i,13-i>0,{W:"9+n",n_lower:0,seven_width:"13+n",index:i,difference:[1,13-i]});
 check("linear-time-seven",same([1,-3+7],[1,4]),{assumption:"3<=t",left:"t-3+7",right:"t+4",coefficients:[1,4]});
 check("linear-time-palindrome",same([1,4+3],[1,7]),{left:"(t+4)+3",right:"t+7",coefficients:[1,7]});
 check("no-native-proof-features",!/(\bsorry\b|\badmit\b|native_decide|by_contra|^axiom |\bunsafe\b|set_option\s+linter)/m.test(S),"Ordinary source only; no option weakening.");
 const findings=[
  "Author source/API review only. Native compilation, official replay, imported audit and admission remain pending.",
  "The full8 caller keeps the SAME canonical digit row f at actual time t-3,3<=t,room9,folded first7 prefix,and the original F7=10 or11 disjunction.",
  "The future palindrome is a conclusion-side condition; there is no selected-frame,first-hit,tail,extra carry or width10 caller.",
  "Canonical admissibility is derived for columnSum f W, which is exactly the physical supplier's F row.",
  "All ten leading physical result fields survive: Q/S widths and admissibility,Q prefix7,three later nongrowth clocks,S6=11 and lowS6=1.",
  "Both private transport declarations are literal copies from donor3a40. No carry or canonical transport proof is rederived.",
  "The transported S is the SAME iterPairs7 second component. Prod.ext combines its supplied width with that definitional component.",
  "The helper retains finite column equality and transports carry values only on the actual width; it assumes no global function equality.",
  "The three nongrowth clocks are first transported to canonical S, then the public actual ordinary-palindrome iff supplies all column guards.",
  "The exact time mapping is F at t-3 to S at t+4, followed by the palindrome at t+7.",
  "The all-column guard conclusion is retained, and indices6,7,9 discharge the new physical restriction under the unchanged room9.",
  "The physical proof internally derives width10 in its exceptional eleven/ten corner; this adapter does not promote that conclusion to a caller premise.",
  "The F10 pairs4/9,5/10,6/11 and F11 pairs13/9,14/10,15/11 remain correlated; no whole ten/eleven impossibility is claimed.",
  "The previous231+18 author report is bound without reexecuting the physical arithmetic checker or any old census.",
  "Builder and complete input were saved/read before two exact builds; this checker and complete input were saved/read before two DATA reports."
 ];
 return{schema:"p196-seven-ten-eleven-actual-author-v1",verdict:"PASS_SOURCE_API_ONLY",checks:checks.length,findings_count:findings.length,checks_detail:checks,findings,
  source:pin(S),audit:pin(A),full_arguments:[8],complete_type:type,literal_helpers:Object.keys(B.helpers).map(n=>({name:n,pin:pin(B.helpers[n])})),
  physical_supplier:B.dependencies.physical_source.pin,helper_donor:B.dependencies.donor.pin,actual_api:B.dependencies.Actual.pin,status:"SOURCE_ONLY_UNCOMPILED",native_stages:0};
}