function inspectEightFifteen(I,U,H){
 const C=[];const ck=(name,pass,detail)=>C.push({name,pass:!!pass,...(detail?{detail}: {})});
 const S=I.sources,P=I.suppliers;function count(h){let n=0,i=0;while(i<h.length){if(h[i]!=="("){i++;continue;}let d=1,j=i+1;for(;j<h.length&&d;j++){if(h[j]==="(")d++;if(h[j]===")")d--;}const b=h.slice(i+1,j-1),k=U.firstAt(b,":");n+=b.slice(0,k).trim().split(/\s+/).length;i=j;}return n;}
 function expand(t){for(const[n,d]of Object.entries(I.definitions))t=t.replace(new RegExp("\\b"+n+"\\b","g"),"(fun "+d.binders+" =>\n"+d.body+")");return t;}
 ck("all fifteen source/provider identities",Object.entries({...S,...P}).every(([k,v])=>{const a=H.identity(v),b=I.bindings[k];return a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;}));
 const sa=U.examples(S.scalarAudit),pa=U.examples(S.physicalAudit),aa=U.examples(S.actualAudit);
 ck("seven complete audit examples",sa.length===2&&pa.length===4&&aa.length===1);
 for(const[i,n]of I.modules[0].endpoints.entries()){
   const d=U.decl(S.scalar,n);
   ck("full scalar type "+n,U.norm(d.type)===U.norm(sa[i].type)&&count(d.header)===I.modules[0].input_counts[i]);
 }
 for(const[i,n]of I.modules[1].endpoints.entries()){
   const d=U.decl(S.physical,n);
   ck("full named physical type "+n,U.norm(d.type)===U.norm(pa[i].type)&&count(d.header)===I.modules[1].input_counts[i]);
   ck("entire expanded physical type "+n,U.norm(expand(d.type))===U.norm(pa[i+2].type));
 }
 const n=I.modules[2].endpoints[0],d=U.decl(S.actual,n),old=U.decl(P.parent,"actual196000_terminal100_ten_eight_six_seven_excluded"),oldAudit=U.examples(P.parentAudit)[0];
 ck("original23 header retained exactly",d.header===old.header&&count(d.header)===23&&U.norm(aa[0].header)===U.norm(d.header));
 ck("literal entire original source parent",U.strip(U.proj(d.result,[1]))===U.strip(old.result),{characters:U.strip(old.result).length});
 ck("literal entire original expanded parent",U.strip(U.proj(aa[0].result,[1]))===U.strip(oldAudit.result),{characters:U.strip(oldAudit.result).length});
 ck("exact added exclusion and four-value set",U.norm(U.proj(d.result,[2]))===U.norm(I.intended_extra)&&U.norm(U.proj(aa[0].result,[2]))===U.norm(I.intended_extra));
 ck("all five public endpoint rosters",I.modules.every((m,i)=>JSON.stringify([...S[["scalar","physical","actual"][i]].matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]))===JSON.stringify(m.endpoints)));
 ck("all public axiom prints in source/full audit",I.modules.every((m,i)=>m.endpoints.every(n=>S[["scalar","physical","actual"][i]].includes("#print axioms "+n)&&S[["scalarAudit","physicalAudit","actualAudit"][i]].includes("#print axioms "+m.module+"."+n))));
 ck("existing small-input classification reused",S.scalar.includes("have hOld := two_reverse_one_small_input u v r x y")&&!S.scalar.includes("theorem two_reverse_one_small_input"));
 ck("new eleven edge isolated before existing classification",S.scalar.includes("have hU10 := two_reverse_one_eleven_upper")&&S.scalar.includes("have hVSmall : v = 2 + x := by omega"));
 ck("old ancestor case helper imported through exact private name",S.physical.includes("Lean.mkPrivateNameCore\n    "+String.fromCharCode(96)+"P196.Direct196Nongrowth.Earlier000TenEightSixSevenPhysical\n    "+String.fromCharCode(96)+"P196.Direct196Nongrowth.Earlier000TenEightSixSevenPhysical.ten_ancestor_seven_base")&&!S.physical.includes("theorem ten_ancestor_seven_base"));
 ck("existing private helper complete API preserved",U.norm(U.decl(P.parentPhysical,"ten_ancestor_seven_base").type)===U.norm("(a q s x y z p : Nat) (h : TenElevenAncestorCases a q s x y z p) (ha : a = 10) : q = 7 + 9 * p"));
 ck("whole history and ancestor retained in new upper endpoint",U.decl(S.physical,I.modules[1].endpoints[0]).result.startsWith("(AncestorHistory s q u J K L ∧ TenElevenAncestorFifth s q u J K) ∧"));
 ck("existing positive A7/B1 inverse used exactly",S.physical.includes("growing_source_balance\n      7 1 (carry q 5) (q 5) (carry q (K - 5)) (carry q (K - 6))")&&S.physical.includes("(Nat.lt_succ_of_le (hq.2.2.1 5 h5K))"));
 ck("all binary inverse casts explicit",S.physical.includes("(Nat.lt_succ_of_le hBitLow)")&&S.physical.includes("(Nat.lt_succ_of_le hBitBack5)")&&S.physical.includes("(Nat.lt_succ_of_le hBitBack6)"));
 ck("same inner reverse5/6 variables retained",S.physical.includes("q 5 = 1 + 9 * carry q (K - 5)")&&S.physical.includes("carry q 6 = carry q (K - 5)")&&S.physical.includes("hReverseBalance5 : SevenColumn.carry (q 5) (carry q (K - 6))"));
 ck("original A1 bound reused for U6",S.physical.includes("growing_output_bounds\n      1 (carry q (K - 5)) (u 6) (q 6) (carry q (K - 6))")&&S.physical.includes("hPreviousCarry6 hOutput6"));
 ck("same Q maps used at active5/6",S.physical.includes("hQU 5 h5L")&&S.physical.includes("hQU 6 h6L")&&S.physical.includes("have h6K : 6 < K"));
 ck("original G5=15 produces actual reverse6 triple",S.physical.includes("zero_one_one_fifteen_ports (u 5) (v 5) (r 5)")&&S.physical.includes("⟨hU5, hV5, _hR5, hUB6, hVB6, hRB6⟩ := hPorts"));
 ck("next ordinary ports from U5=8/V5=18",S.physical.includes("have hUL6 : carry u 6 = 0")&&S.physical.includes("have hVL6 : carry v 6 = 1"));
 ck("same column6 inward7 contradiction",S.physical.includes("three_reverse_one_small_input_impossible (u 6) (v 6) (r 6)")&&S.physical.includes("(carry r (L - 7)) hUpper")&&S.physical.includes("hA6 hB6 hC6 hAB6 hBC6"));
 ck("typed flat aliases precede admissibility",S.physical.includes("have hVFlat : carry v L = 0 := hcV")&&S.physical.includes("[nextWidth, hVFlat, if_true] using admissible_next v L hv"));
 ck("one retained actual ancestor tuple",S.actual.includes("⟨a, K, e, J, _ancestorB, _H, hSame, hGrow⟩ := hStrong.2")&&S.actual.includes("_hWholeB, _hTail⟩ := hSame.1.1"));
 ck("actual bound uses original9/10 widths",S.actual.includes("7 ≤ 9) hWidths.2.2.1")&&S.actual.includes("7 ≤ 10) hWidths.2.2.2"));
 ck("original whole G map used once at5",S.actual.includes("hPrevious.1.1.1.2.1 5 h5W")&&S.actual.includes("if_true] <;> rfl")&&S.actual.includes("hMapG5.trans h15"));
 ck("actual prior cuts reused without reproof",S.actual.includes("have hOldCuts := hOld.2 hG10 hG8")&&S.actual.includes("hCases hOldCuts.1 hOldCuts.2 hNot15"));
 ck("original seven-case same terminal coordinates retained",S.actual.includes("(rawE 5) (rawB 5) (columnSum d Z 5)")&&S.actual.includes("hProfiles.2.2.2"));
 ck("no new actual D5/D6 premise",!d.header.includes("hD5")&&!d.header.includes("hD6")&&d.header.includes("hpal : Palindrome (orbit 196 (T + 1))"));
 ck("full audit namespace scope",S.physicalAudit.includes("open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization")&&S.actualAudit.includes("open P196.Direct196Nongrowth.Earlier000Terminal100TenEightFifteenExcluded"));
 ck("no proof holes, axioms or native shortcuts",Object.values(S).every(s=>!/(^|\s)(sorry|admit|axiom|native_decide|by_contra)(\s|$)/m.test(s)));
 ck("same fixed heartbeat setting",["scalar","physical","actual"].every(k=>S[k].includes("set_option maxHeartbeats 400000")));
 return {schema:"p196-g8-fifteen-author-first-v1",checks:C,passed:C.filter(x=>x.pass).length,total:C.length,status:C.every(x=>x.pass)?"PASS_SOURCE_BINDINGS":"FAILED_SOURCE_BINDINGS",native:0,parser:0,enumeration:0};
}
