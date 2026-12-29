function inspect(I,H) {
  const checks=[]; const check=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const norm=s=>s.replace(/\s+/g," ").trim();
  function header(src,name){const st=src.indexOf("theorem "+name+"\n");const en=src.indexOf(" := by",st);if(st<0||en<st)throw Error(name);return src.slice(st+("theorem "+name).length,en);}
  function exs(src){const out=[];const re=/(?:^|\n)example\n/g;let m;while((m=re.exec(src))){const st=m.index+(src[m.index]==="\n"?1:0)+7;const en=src.indexOf(" := by",st);if(en<0)throw Error("example body");out.push(src.slice(st,en));}return out;}
  function split(t){let p=0;for(let k=0;k<t.length;k++){if(t[k]==="("||t[k]==="{")p++;else if(t[k]===")"||t[k]==="}")p--;else if(t[k]===":"&&p===0)return {binders:t.slice(0,k+1),result:t.slice(k+1)};}throw Error("type separator");}
  function count(t){t=split(t).binders;let n=0,p=0,st=-1;for(let k=0;k<t.length;k++){if(t[k]==="("){if(p===0)st=k;p++;}else if(t[k]===")"){p--;if(p===0){const q=t.slice(st+1,k).split(":")[0].trim();n+=q.split(/\s+/).length;}}}return n;}
  function body(src,name){const st=src.indexOf("def "+name+" ");if(st<0)throw Error(name);const eq=src.indexOf(":=\n",st);const rest=src.slice(eq+3);const m=/\n\n(?:def |private theorem |theorem |\/--)/.exec(rest);if(!m)throw Error(name+" boundary");return rest.slice(0,m.index).trim();}
  const S=I.sources,P=I.suppliers;
  for(const[k,b]of Object.entries({...S,...P})){const q=H.identity(b),r=I.bindings[k];check("identity:"+k,q.computed_git_blob===r.computed_git_blob&&q.bytes===r.bytes&&q.sha256===r.sha256);}
  const rn=I.selected_modules[0].endpoints,tn=I.selected_modules[1].endpoints,an=I.selected_modules[2].endpoints[0];
  const ra=exs(S.rawAudit),ta=exs(S.terminalAudit),aa=exs(S.actualAudit);
  check("full endpoint/example inventory",rn.length===4&&tn.length===4&&ra.length===6&&ta.length===7&&aa.length===1);
  rn.forEach((n,j)=>check("raw full input"+I.selected_modules[0].input_counts[j]+":"+n,count(header(S.raw,n))===I.selected_modules[0].input_counts[j]&&norm(header(S.raw,n))===norm(ra[j])));
  tn.forEach((n,j)=>check("terminal full input"+I.selected_modules[1].input_counts[j]+":"+n,count(header(S.terminal,n))===I.selected_modules[1].input_counts[j]&&norm(header(S.terminal,n))===norm(ta[j])));
  const fifth=body(P.ranges,"TenElevenFifthResult");
  const base="((fun (u : Nat → Nat) (L g3 g4 : Nat) =>\n"+fifth+") u L 10 8)";
  const up=body(S.raw,"TenEightUpstream");
  const eu="((fun (u : Nat → Nat) (L : Nat) =>\n"+up.replaceAll("TenElevenFifthResult u L 10 8",base)+") u L)";
  rn.slice(2).forEach((n,j)=>check("raw fully expanded type:"+n,norm(header(S.raw,n).replaceAll("TenElevenFifthResult u L 10 8",base).replaceAll("TenEightUpstream u L",eu))===norm(ra[j+4])));
  const defs={
    TenEightTerminalResult:{binders:"(g : Nat → Nat) (N : Nat)",body:body(S.terminal,"TenEightTerminalResult")},
    TenEightTerminalSeed:{binders:"(g : Nat → Nat) (N : Nat)",body:body(S.terminal,"TenEightTerminalSeed")},
    TenEightSixthCases:{binders:"(g e b d a t x y : Nat)",body:body(S.terminal,"TenEightSixthCases")},
    TenOrdinaryFourth:{binders:"(g : Nat → Nat) (N : Nat)",body:body(P.ordinary,"TenOrdinaryFourth")},
    TwoFlatReverseOneLowCases:{binders:"(e b d x y : Nat)",body:body(P.twoFlat,"TwoFlatReverseOneLowCases")}
  };
  function expand(t,D=defs){for(const[n,d]of Object.entries(D))t=t.replace(new RegExp("\\b"+n+"\\b","g"),"(fun "+d.binders+" =>\n"+d.body+")");return t;}
  tn.slice(1).forEach((n,j)=>check("terminal complete expanded type:"+n,norm(expand(header(S.terminal,n)))===norm(ta[j+4])));
  const oldName="actual196000_terminal100_ten_bad_fifth_excluded";
  const ph=split(header(P.parent,oldName)),pa=split(exs(P.parentAudit)[0]),ch=split(header(S.actual,an)),ca=split(aa[0]);
  check("actual original23 complete binders",count(header(S.actual,an))===23&&norm(ch.binders)===norm(ph.binders)&&norm(ca.binders)===norm(pa.binders)&&norm(ch.binders)===norm(ca.binders));
  const parentEnvelope="    (\n"+ph.result.replace(/^\n/,"")+"\n    ) ∧\n";
  check("literal entire original source parent",ch.result.startsWith("\n"+parentEnvelope));
  const parentAuditEnvelope="    (\n"+pa.result.replace(/^\n/,"")+"\n    ) ∧\n";
  check("literal entire original expanded audit parent",ca.result.startsWith("\n"+parentAuditEnvelope));
  const childAddition=ch.result.slice(("\n"+parentEnvelope).length);
  const allDefs={TenEightUpstream:{binders:"(u : Nat → Nat) (L : Nat)",body:up},TenElevenFifthResult:{binders:"(u : Nat → Nat) (L g3 g4 : Nat)",body:fifth},...defs};
  check("entire actual expanded addition",norm(ca.result)===norm("\n"+parentAuditEnvelope+expand(childAddition,allDefs)));
  check("actual no new low hypothesis",!ch.binders.includes("hD4")&&!ch.binders.includes("hD5")&&ch.binders.includes("hpal : Palindrome (orbit 196 (T + 1))"));
  check("one SAME selected witness and original range",S.actual.includes("⟨_a, _K, _e, _J, _ancestorB, _H, hSame, hGrow⟩ := hStrong.2")&&S.actual.includes("hSelected := hSame.2 hCase")&&S.actual.includes("using hSelected.1"));
  check("original complete map projections",S.actual.includes("hPrevious.1.1.1.2.1 5 h5W")&&S.actual.includes("hPrevious.2.1.2.2.1 4 h4Z")&&S.actual.includes("hPrevious.2.1.2.2.1 5 h5Z"));
  check("original widths and low source",S.actual.includes("hWidths.2.2.2")&&S.actual.includes("hPrevious.1.1.1.1")&&S.actual.includes("hPrevious.2.1.2.1")&&S.actual.includes("hBase.2.2.2.1")&&S.actual.includes("exact hAllLow 4 h4Z")&&S.actual.includes("exact hAllLow 5 h5Z"));
  check("G5 cap is derived upstream",S.actual.includes("physical_ten_eight_sixth_upper u L hu hL6 hcU0 hcV0 hcR0 hP")&&S.actual.includes("have hRaw : nextColumns r L 5 ≤ 15 := hUp.2"));
  check("reuse generic physical classifier",S.terminal.includes("physical_two_flat_reverse_one_low e (N + 1) 5 he h5E hEFlat hBFlat")&&S.terminal.includes("hELow5 hBLow5 hEBack5 hBBack5 hD5"));
  check("seed whole prior ordinary contract retained",defs.TenEightTerminalSeed.body.includes("TenOrdinaryFourth g N ∧")&&S.terminal.includes("physical_ten_ordinary_fourth g N hg"));
  check("both complete physical contracts retained",defs.TenEightTerminalResult.body.startsWith("let e :=")&&defs.TenEightTerminalResult.body.includes("TenEightTerminalSeed g N ∧")&&up.includes("TenElevenFifthResult u L 10 8 ∧"));
  check("actual inner carries and neutral branch preserved",defs.TenEightSixthCases.body.includes("g = 9 ∧ a = 0 ∧ t = 0")&&defs.TenEightTerminalResult.body.includes("carry g (N - 6)")&&defs.TenEightTerminalResult.body.includes("carry e ((N + 1) - 6)")&&defs.TenEightTerminalResult.body.includes("carry b ((N + 1) - 6)"));
  check("full seven exact output branches",Array.from(defs.TenEightSixthCases.body.matchAll(/g = (\d+)/g),m=>Number(m[1])).join(",")==="1,6,7,8,9,10,15");
  check("same original D transport",S.actual.includes("hResult.1.2.2.2.1")&&S.actual.includes("hResult.2.2.2.2.2")&&S.actual.includes("simpa only [hMapD5] using hRawCases"));
  check("all expected axiom requests",rn.every(n=>S.raw.includes("#print axioms "+n)&&S.rawAudit.includes("#print axioms "+n))&&tn.every(n=>S.terminal.includes("#print axioms "+n)&&S.terminalAudit.includes("#print axioms "+n))&&S.actual.includes("#print axioms "+an)&&S.actualAudit.includes("."+an));
  check("no unproved declarations or unsafe tactics",Object.values(S).every(b=>!/(^|\s)(sorry|admit|axiom|native_decide|by_contra)(\s|$)/m.test(b)));
  check("all audit namespaces explicit",[S.rawAudit,S.terminalAudit,S.actualAudit].every(b=>b.includes("open DecimalDigits FoldedDecimal NormalizationBridge")||b.includes("open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge")));
  return {status:checks.every(c=>c.pass)?"PASS_SOURCE_TEXT_ONLY":"CHECK_FAILURE_PRESERVED",checks,counts:{passed:checks.filter(c=>c.pass).length,total:checks.length,endpoints:9,examples:14},complete_headers:{raw:rn.map(n=>header(S.raw,n)),terminal:tn.map(n=>header(S.terminal,n)),actual:header(S.actual,an)},retained_lengths:{source_parent:ph.result.trim().length,expanded_parent:pa.result.trim().length},verification:{lean_parser:0,native_compile:0,official_replay:0,full_audit_execution:0,finite_enumeration:0}};
}
