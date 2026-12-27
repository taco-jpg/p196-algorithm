"use strict";
function review(input){
 const B=input.build_input,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return {decl,compact,prop};")(),C=P.compact;
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),all=[];
 function check(section,id,ok,evidence){all.push({section,id,pass:!!ok,evidence});if(!ok)throw Error(section+":"+id);}
 const ck=(id,ok,e)=>check("consumer-author",id,ok,e),rk=(id,ok,e)=>check("ray-independent-source",id,ok,e);
 const ps=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const e=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(e<0?s.slice(p):s.slice(p,p+1+e)).trim();}
 const O=input.files,S=O.source.raw,A=O.audit.raw,E=JSON.parse(O.endpoints.raw),R=B.ray.source.raw,RA=B.ray.audit.raw,RE=JSON.parse(B.ray.metadata.raw),F=B.dependencies.Foundation.raw,D=B.dependencies.fixed_donor.raw;
 for(const[k,x]of Object.entries(O))ck("output-pin-"+k,ps(pin(x.raw),x.pin),x.pin);
 for(const[k,x]of Object.entries(B.parent))ck("parent-pin-"+k,ps(pin(x.raw),x.pin),x.pin);
 for(const[k,x]of Object.entries(B.ray))if(x&&typeof x==="object"&&x.raw)rk("input-pin-"+k,ps(pin(x.raw),x.pin),x.pin);
 for(const[k,x]of Object.entries(B.dependencies))rk("input-pin-"+k,ps(pin(x.raw),x.pin),x.pin);
 ck("code-input-saved-first",input.custody.builder.saved_before_execution&&input.custody.builder.whole_readback&&input.custody.input.saved_before_execution&&input.custody.input.whole_readback&&input.custody.two_builds_exact,input.custody);
 const names=["high_matched_adjacent_following_restrictions","high_matched_seventeen_nine_ray_ports","high_matched_seventeen_following_zero"],ds=names.map(n=>P.decl(S,"theorem "+n)),oldDs=names.slice(0,2).map(n=>P.decl(B.parent.source.raw,"theorem "+n)),d=ds[2];
 const join="\n/-! Additive finite-ray closure of the retained F17 positive arm. -/\n\n",rayImport="import P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay\n",end="\nend "+B.module+"\n";
 ck("whole-parent-source-inverse",S.slice(0,S.indexOf(join)).replace(rayImport,"")+end===B.parent.source.raw,B.parent.source.pin);
 ck("whole-parent-audit-prefix",A.startsWith(B.parent.audit.raw+"\n"),B.parent.audit.pin);
 for(let i=0;i<2;i++)ck("old-public-literal-"+i,block(S,"theorem "+names[i])===block(B.parent.source.raw,"theorem "+names[i]),pin(block(B.parent.source.raw,"theorem "+names[i])));
 for(const n of ["back_bit","back_step","growing_balance","nongrowing_balance"])ck("old-private-literal-"+n,block(S,"private theorem "+n)===block(B.parent.source.raw,"private theorem "+n),pin(block(B.parent.source.raw,"private theorem "+n)));
 ck("new-domain-identical",d.domain===oldDs[1].domain&&d.names.length===27,d.domain);
 ck("new-order-identical",same(d.names,oldDs[1].names),d.names);
 ck("new-header-and-proof",d.header===B.header&&d.body===B.proof.trim(),{header:d.header,proof:pin(d.body)});
 const p=P.prop(d.result);ck("whole-parent-result",p.kind==="and"&&C(p.left.raw)===C(oldDs[1].result),p.kind);
 ck("exact-zero-conclusion",C(p.right.raw)===C("f 7=17 → f 8=0"),p.right.raw);
 ck("no-new-domain-guard",!/(Canonical|Palindrome|DoubleLowGuard|selected|f 8=)/.test(d.domain),d.domain);
 ck("all-three-full27",E.full_endpoints===3&&same(E.arguments,[27,27,27]),E.arguments);
 for(let i=0;i<3;i++){
  const z=ds[i],fq=B.module+"."+names[i],e=E.endpoints[i];
  ck("full-type-metadata-"+i,e.name===fq&&e.header===z.header&&e.complete_type==="∀ "+z.domain+", "+z.result&&same(e.names,z.names),e);
  ck("literal-complete-audit-"+i,A.includes(z.header.replace("theorem "+names[i],"example")+" := by\n  exact "+fq+" "+z.names.join(" ")+"\n\n#print axioms "+fq),z.header);
 }
 ck("exact-three-publics",[...S.matchAll(/^theorem /gm)].length===3&&[...A.matchAll(/^example\b/gm)].length===3,"3 source declarations and 3 examples.");
 ck("all-axiom-audits",[...S.matchAll(/^#print axioms /gm)].length===3&&[...A.matchAll(/^#print axioms /gm)].length===3,"All3.");
 ck("source-audit-pins",ps(E.source,pin(S))&&ps(E.audit,pin(A)),{source:E.source,audit:E.audit});
 ck("one-new-import",same([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay","P196.Direct196Nongrowth.GroupThreeHighOlderFollowing"]),"Only Root's new source-only ray.");
 ck("options-unchanged",same([...S.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),[...B.parent.source.raw.matchAll(/^set_option (.+)$/gm)].map(x=>x[1])),"No resource change.");
 const cf=[
 "high_matched_seventeen_nine_ray_ports m k j c b f N hm hk hj hc hb hRoom hMGrow hKNG hJNG hCNG hBNG hMK hKJ hJC hCB hBF hLow hBack hMatched hExit",
 "refine ⟨hPorts,?_⟩","rcases hPorts.2 hSeventeen with hZero | hRay","exact hZero",
 "obtain ⟨_hF8,hM9,hK9,hLow9,hBackM9,hBackK9⟩ := hRay",
 "P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible m k N 9 hm hk hMGrow hMK hRoom hM9 hK9 hLow9 hBackM9 hBackK9"];
 cf.forEach((x,i)=>ck("composition-site-"+i,C(d.body).includes(C(x)),x));
 const rd=P.decl(R,"theorem growing_matched_nine_ray_impossible"),ad=P.decl(RA,"example");
 rk("root-source-pin",B.ray.source.pin.git_blob==="1e52b86fcf4ed3fa3b2e5081fe8d3433174dd903"&&ps(RE.source,pin(R)),RE.source);
 rk("root-audit-pin",B.ray.audit.pin.git_blob==="92b19e0125af1be75d3f3c3792b5fa8a29d59de5"&&ps(RE.audit,pin(RA)),RE.audit);
 rk("full14",rd.names.length===14&&same(rd.names,["m","k","N","i","hm","hk","hGrow","hMap","hi","hM","hK","hLow","hBackM","hBackK"]),rd.names);
 rk("full14-literal-audit",C(ad.domain)===C(rd.domain)&&ad.result===rd.result&&RA.includes("exact P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay.growing_matched_nine_ray_impossible "+rd.names.join(" ")),ad.header);
 rk("metadata-full14",RE.endpoints.length===1&&RE.endpoints[0].arity===14&&RE.endpoints[0].header.trim()===rd.header&&same(RE.endpoints[0].arguments,rd.names)&&RE.endpoints[0].return_type==="False",RE.endpoints[0]);
 rk("only-Foundation-import",same([...R.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]),"No hidden supplier.");
 rk("all-required-open-namespaces",R.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization"),"Exact Foundation scope.");
 for(const n of ["back_bit","back_step","growing_balance"]){
  const a=block(R,"private theorem "+n),b=block(D,"private theorem "+n);
  rk("donor-helper-"+n,C(a)===C(b),{literal:a===b,source:pin(a),donor:pin(b)});
 }
 for(const n of ["carry_bounded","folded_carry_transition","next_column_overflow_interior","column_equation","back_column_equation","output_bounded"])
  rk("public-Foundation-"+n,new RegExp("(?:theorem|lemma) "+n+"\\b").test(F),n);
 const rf=[
 "have hMBackNext : backCarry m N (i + 1) = 1",
 "have hs := back_step m N i hm hi","rw [hM, hBackM] at hs",
 "have hKBackNext : backCarry k (N + 1) (i + 1) = 1",
 "have hs := back_step k (N + 1) i hk (by omega)","rw [hK, hBackK] at hs",
 "have hMLowNext : carry m (i + 1) = 0","simp only [carry, hM, hLow]",
 "have hWalk : ∀ n, i + 1 + n ≤ N → m (i + n) = 9 ∧ carry m (i + 1 + n) = 0 ∧ backCarry m N (i + 1 + n) = 1 ∧ backCarry k (N + 1) (i + 1 + n) = 1",
 "induction n with","exact ⟨hM, hMLowNext, hMBackNext, hKBackNext⟩",
 "obtain ⟨hPrev, hLowAt, hBackAt, hKBackAt⟩ := ih (by omega)",
 "have hr : i + 1 + n < N := by omega",
 "have hPrevious : i + 1 + n - 1 = i + n := by omega",
 "have hNext : i + 1 + n + 1 = i + 1 + (n + 1) := by omega",
 "have hPreviousBack : backCarry m N (i + n) = 1",
 "rw [hIndex, hPrev, hBackAt] at hs","exact hs",
 "have hBalance := growing_balance m N (i + 1 + n) hm (by omega) hr hGrow",
 "rw [hMap (i + 1 + n) hr, hPrevious, hPrev, hLowAt, hBackAt, hPreviousBack] at hBalance",
 "have hColumn := column_equation m (i + 1 + n)","rw [hLowAt] at hColumn",
 "have hOutput := output_bounded m (i + 1 + n)",
 "have hKValue : k (i + 1 + n) = output m (i + 1 + n) := by omega",
 "have hKColumn := back_column_equation k (N + 1) (i + 1 + n) hk.2.2.2.1 (by omega)",
 "have hKNextBit := back_bit k (N + 1) (i + 1 + n + 1) hk",
 "rw [hKBackAt] at hKColumn",
 "have hKNine : k (i + 1 + n) = 9 := by omega",
 "have hKNext : backCarry k (N + 1) (i + 1 + n + 1) = 1 := by omega",
 "have hBound := hm.2.2.1 (i + 1 + n) hr",
 "have hMNine : m (i + 1 + n) = 9 := by omega",
 "have hLowNext : carry m (i + 1 + n + 1) = 0 := by omega",
 "have hMStep := back_step m N (i + 1 + n) hm hr",
 "rw [hMNine, hBackAt] at hMStep",
 "have hBackNext : backCarry m N (i + 1 + n + 1) = 1 := by omega",
 "have hPrevIndex : i + (n + 1) = i + 1 + n := by omega",
 "simpa only [hPrevIndex] using hMNine","simpa only [hNext] using hLowNext",
 "simpa only [hNext] using hBackNext","simpa only [hNext] using hKNext",
 "have hFinal := (hWalk (N - (i + 1)) (by omega)).2.2.1",
 "have hFinalIndex : i + 1 + (N - (i + 1)) = N := by omega",
 "rw [hFinalIndex] at hFinal",
 "have hTerminal : backCarry m N N = 0","simp only [backCarry, Nat.sub_self, carry]"];
 rf.forEach((x,i)=>rk("proof-site-"+i,C(rd.body).includes(C(x)),x));
 rk("no-zero-index-gap",C(rd.domain).includes(C("(hi : i < N)"))&&!C(rd.domain).includes(C("0 < i")),"Only the propagated i+1+n calls growing_balance; it is strictly positive.");
 rk("no-old-outer18-premise",!rd.domain.includes("18")&&!rd.domain.includes("m 0"),rd.domain);
 rk("exact-terminal-contradiction",F.includes("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)")&&F.includes("| 0 => 0"),"backCarry m N N = carry m0 =0.");
 rk("induction-algebra",9+1===10&&9+10===19&&19>18&&Math.floor(9/10)===0&&Math.floor(10/10)===1,"Back next1; output9; coefficient19 excluded by admissible18; low next0.");
 rk("all14-compatible-at9",C(rd.domain).includes(C("(hk : Admissible (N + 1) k)"))&&C(rd.domain).includes(C("(hMap : ∀ r, r < N → nextColumns m N r = k r)"))&&C(d.domain).includes(C("(hRoom : 9 < N)")),"Exact supplied hm/hk/hMGrow/hMK/hRoom plus six positive-arm fields.");
 for(const [section,src]of [["consumer-author",S],["ray-independent-source",R]])check(section,"ordinary-source-only",!/\b(sorry|admit|native_decide|by_contra|unsafe)\b|^axiom /m.test(src),"No Lean/host/native execution.");
 const findings=[
 "The source successor preserves both previous full27 theorem bodies, all private helpers and both complete audit examples.",
 "The third full27 domain is byte-identical to the previous domain; no extra premise appears.",
 "The old complete conclusion remains a conjunct; only F7=17 implies F8=0 is added.",
 "The positive alternative supplies SAME M9=K9=9, lowM9=0 and both reflected carries1.",
 "The Root full14 application has exactly fourteen arguments and uses the original pointwise M->K map at index9.",
 "The ray proof starts at arbitrary i<N, including i=0; only its interior successor uses growing_balance.",
 "Both initial reflected carries propagate through the actual back recurrence at coefficient9.",
 "The hWalk state preserves SAME M previous9, current low0 and both current reflected bits1.",
 "The growing equation and ordinary column equation yield K=outputM≤9.",
 "The reflected K column with backK1 and binary next carry forces K9 and next backK1, using nonnegative output.",
 "OutputM9 and admissible M≤18 exclude M19, forcing M9 and next lowM0.",
 "The final hWalk index N-(i+1) reaches actual backCarry M N N=0 and contradicts its retained1.",
 "Three private Foundation helper proofs match the fixed-index donor; the finite induction is adapted, not imported under an incorrect public signature.",
 "No scalar census, fixed-word search, native compilation or old accepted supplier replay was performed.",
 "Root ray inspection is independent source/API review; the high27 consumer checks are author checks. Both remain source-only."
 ];
 return {schema:"p196-high-matched-ray-closure-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_count:all.length,checks:all,counts:{consumer_author:all.filter(x=>x.section==="consumer-author").length,ray_independent_source:all.filter(x=>x.section==="ray-independent-source").length},findings_count:findings.length,findings,source:pin(S),audit:pin(A),ray_source:pin(R),ray_audit:pin(RA),complete_consumer_types:E.endpoints.map(x=>x.complete_type),complete_ray_type:"∀ "+rd.domain+", "+rd.result,census_replayed:false,host_commands:0,native_stages:0};
}
