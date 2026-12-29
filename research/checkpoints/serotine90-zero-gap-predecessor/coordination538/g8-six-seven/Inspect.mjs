function inspect(I,H){
 const checks=[];const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const norm=s=>s.replace(/\s+/g," ").trim();
 function header(s,n){const a=s.indexOf("theorem "+n+"\n"),b=s.indexOf(" := by",a);if(a<0||b<a)throw Error(n);return s.slice(a+("theorem "+n).length,b);}
 function examples(s){const out=[];for(const m of s.matchAll(/(?:^|\n)example\n/g)){const a=m.index+(s[m.index]==="\n"?1:0)+7,b=s.indexOf(" := by",a);if(b<a)throw Error("example");out.push(s.slice(a,b));}return out;}
 function split(t){let p=0;for(let i=0;i<t.length;i++){if(t[i]==="("||t[i]==="{")p++;else if(t[i]===")"||t[i]==="}")p--;else if(t[i]===":"&&!p)return{binders:t.slice(0,i+1),result:t.slice(i+1)};}throw Error("type");}
 function count(t){const b=split(t).binders;let p=0,start=0,n=0;for(let i=0;i<b.length;i++){if(b[i]==="("){if(!p)start=i+1;p++;}else if(b[i]===")"){p--;if(!p)n+=b.slice(start,i).split(":")[0].trim().split(/\s+/).length;}}return n;}
 function body(s,n){const a=s.indexOf("def "+n+" "),b=s.indexOf(":=\n",a);if(a<0||b<a)throw Error(n);const rest=s.slice(b+3),end=/\n\n(?:def |private theorem |theorem |\/--|\/-!|#print|end )/.exec(rest);if(!end)throw Error(n+" end");return rest.slice(0,end.index).trim();}
 const S=I.sources,P=I.suppliers;
 for(const[k,s]of Object.entries({...S,...P})){const id=H.identity(s),b=I.bindings[k];check("complete identity:"+k,id.computed_git_blob===b.computed_git_blob&&id.bytes===b.bytes&&id.sha256===b.sha256);}
 const scalar=I.modules[0],physical=I.modules[1],actual=I.modules[2],sa=examples(S.scalarAudit),pa=examples(S.physicalAudit),aa=examples(S.actualAudit);
 check("full endpoint/example inventory",scalar.endpoints.length===3&&physical.endpoints.length===3&&actual.endpoints.length===1&&sa.length===3&&pa.length===6&&aa.length===1);
 scalar.endpoints.forEach((n,i)=>check("full scalar type:"+n,count(header(S.scalar,n))===scalar.input_counts[i]&&norm(header(S.scalar,n))===norm(sa[i])));
 physical.endpoints.forEach((n,i)=>check("full physical type:"+n,count(header(S.physical,n))===physical.input_counts[i]&&norm(header(S.physical,n))===norm(pa[i])));
 const defs={
  AncestorHistory:{binders:"(s q u : Nat → Nat) (J K L : Nat)",body:body(P.history,"AncestorHistory")},
  OneSixFourContract:{binders:"(q : Nat → Nat) (K : Nat)",body:body(P.history,"OneSixFourContract")},
  TenFourteenNineContract:{binders:"(s : Nat → Nat) (J : Nat)",body:body(P.history,"TenFourteenNineContract")},
  TenElevenAncestorFifth:{binders:"(s q u : Nat → Nat) (J K : Nat)",body:body(P.ancestor,"TenElevenAncestorFifth")},
  TenElevenAncestorCases:{binders:"(a q s x y z low : Nat)",body:body(P.ancestor,"TenElevenAncestorCases")},
  TenEightUpstream:{binders:"(u : Nat → Nat) (L : Nat)",body:body(P.upstream,"TenEightUpstream")},
  TenElevenFifthResult:{binders:"(u : Nat → Nat) (L g3 g4 : Nat)",body:body(P.ranges,"TenElevenFifthResult")},
  TenEightTerminalResult:{binders:"(g : Nat → Nat) (N : Nat)",body:body(P.terminal,"TenEightTerminalResult")},
  TenEightTerminalSeed:{binders:"(g : Nat → Nat) (N : Nat)",body:body(P.terminal,"TenEightTerminalSeed")},
  TenEightSixthCases:{binders:"(g e b d a t x y : Nat)",body:body(P.terminal,"TenEightSixthCases")},
  TenOrdinaryFourth:{binders:"(g : Nat → Nat) (N : Nat)",body:body(P.ordinary,"TenOrdinaryFourth")},
  TwoFlatReverseOneLowCases:{binders:"(e b d x y : Nat)",body:body(P.twoFlat,"TwoFlatReverseOneLowCases")}
 };
 function expand(t){for(const[n,d]of Object.entries(defs))t=t.replace(new RegExp("\\b"+n+"\\b","g"),"(fun "+d.binders+" =>\n"+d.body+")");return t;}
 physical.endpoints.forEach((n,i)=>check("entire expanded physical type:"+n,norm(expand(header(S.physical,n)))===norm(pa[i+3])));
 const old=split(header(P.parent,"actual196000_terminal100_ten_eight_profiles")),oldAudit=split(examples(P.parentAudit)[0]),next=split(header(S.actual,actual.endpoints[0])),nextAudit=split(aa[0]);
 const sourceEnvelope="\n    (\n"+old.result.replace(/^\n/,"")+"\n    ) ∧\n",auditEnvelope="\n    (\n"+oldAudit.result.replace(/^\n/,"")+"\n    ) ∧\n";
 check("exact original23 header",count(header(S.actual,actual.endpoints[0]))===23&&old.binders===next.binders&&oldAudit.binders===nextAudit.binders&&norm(next.binders)===norm(nextAudit.binders));
 check("literal whole source parent",next.result.startsWith(sourceEnvelope));
 check("literal whole expanded parent",nextAudit.result.startsWith(auditEnvelope));
 check("exact added conclusion in source/full audit",norm(next.result.slice(sourceEnvelope.length))===norm(nextAudit.result.slice(auditEnvelope.length)));
 check("only the two existing G8 sixth arms removed",norm(next.result.slice(sourceEnvelope.length))===norm("(columnSum g W 3 = 10 → columnSum g W 4 = 8 → columnSum g W 5 ≠ 6 ∧ columnSum g W 5 ≠ 7)"));
 check("one SAME selected ancestor tuple",S.actual.includes("⟨a, K, e, J, _ancestorB, _H, hSame, hGrow⟩ := hStrong.2")&&S.actual.includes("_hWholeB, _hTail⟩ := hSame.1.1")&&S.actual.includes("hSelected.2.1"));
 check("actual widths derive from existing9/10 bounds",S.actual.includes("7 ≤ 9) hWidths.2.2.1")&&S.actual.includes("7 ≤ 10) hWidths.2.2.2")&&S.actual.includes("hPrevious.1.1.1.1"));
 check("same original column5/6 full map",S.actual.includes("hPrevious.1.1.1.2.1 5 h5W")&&S.actual.includes("hPrevious.1.1.1.2.1 6 h6W")&&S.actual.includes("if_true] <;> rfl"));
 check("physical upper retains whole contracts",header(S.physical,physical.endpoints[0]).includes("(AncestorHistory s q u J K L ∧ TenElevenAncestorFifth s q u J K) ∧"));
 check("collapse retains all three whole contracts",header(S.physical,physical.endpoints[1]).includes("AncestorHistory s q u J K L ∧\n    TenElevenAncestorFifth s q u J K ∧\n    TenEightUpstream u L ∧"));
 check("new same-base zero-difference scalar used directly",S.physical.includes("have hDelayBound := seven_same_base_delay_le_one")&&S.physical.includes("ten_ancestor_seven_base (u 4) (q 4) (s 4)")&&!S.physical.includes("growing_source_balance"));
 check("all reverse6/7 ports remain actual carries",S.physical.includes("carry q (K - 6)")&&S.physical.includes("carry u (L - 7)")&&S.physical.includes("carry v (L - 7)")&&S.physical.includes("carry r (L - 7)")&&S.physical.includes("carry e ((N + 1) - 7)"));
 check("complete six/seven scalar used at original index5",S.physical.includes("zero_one_one_six_seven_ports (u 5) (v 5) (r 5)")&&S.physical.includes("hA5 hB5 hC5 hAB5 hBC5 hCG5 hGCase"));
 check("next collapse uses original index6",S.physical.includes("two_reverse_one_small_input (u 6) (v 6) (r 6)")&&S.physical.includes("hA6 hB6 hAB6 hBC6"));
 check("terminal contradiction uses original G6/E6",S.physical.includes("have hE6 : e 6 = g 6 + 6")&&S.physical.includes("have hEB6 : carry e ((N + 1) - 6) = 1")&&S.physical.includes("Nat.noConfusion (hReverse.trans hEQuot)"));
 check("no new D6-low hypothesis",!next.binders.includes("hD6")&&!next.binders.includes("hD5")&&next.binders.includes("hpal : Palindrome (orbit 196 (T + 1))"));
 check("parent terminal result reused, not recomputed",S.actual.includes("hTerminalResult : TenEightTerminalResult (columnSum g W) W := hProfiles.2.1")&&!S.actual.includes("physical_ten_eight_terminal_sixth"));
 check("all public proof endpoints requested",I.modules.every((m,i)=>{const src=[S.scalar,S.physical,S.actual][i],audit=[S.scalarAudit,S.physicalAudit,S.actualAudit][i];return m.endpoints.every(n=>src.includes("#print axioms "+n)&&audit.includes("#print axioms "+m.module+"."+n));}));
 check("complete audit namespaces",S.physicalAudit.includes("open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization")&&S.physicalAudit.includes("open P196.Direct196Nongrowth.TerminalTwoFlatReverseOneLow")&&S.actualAudit.includes("open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge"));
 check("no unproved declarations or unsafe shortcuts",Object.values(S).every(s=>!/(^|\s)(sorry|admit|axiom|native_decide|by_contra)(\s|$)/m.test(s)));
 return{status:checks.every(c=>c.pass)?"PASS_AUTHOR_SOURCE_API_ONLY":"FAILED_OBSERVATION_PRESERVED",checks,counts:{passed:checks.filter(c=>c.pass).length,total:checks.length,endpoints:7,full_examples:10},retained:{source:old.result.trim().length,expanded:oldAudit.result.trim().length},full_headers:{scalar:scalar.endpoints.map(n=>header(S.scalar,n)),physical:physical.endpoints.map(n=>header(S.physical,n)),actual:header(S.actual,actual.endpoints[0])},verification:{native:0,parser:0,official_replay:0,full_audit_execution:0,enumeration:0}};
}
