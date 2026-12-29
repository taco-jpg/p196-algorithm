function inspect(input) {
  const b=input.bodies;
  const parts=function parts(body,needle){const st=body.indexOf(needle);if(st<0)throw Error("missing "+needle);let i=st+needle.length,depth=0,colon=-1;for(;i<body.length;i++){const c=body[i];if(c==="("||c==="["||c==="{")depth++;else if(c===")"||c==="]"||c==="}")depth--;else if(c===":"&&depth===0){colon=i;break;}}if(colon<0)throw Error("colon");const end=body.indexOf(" := by",colon);if(end<0)throw Error("proof");return{header:body.slice(st+needle.length,colon),result:body.slice(colon+1,end),statement:body.slice(st+needle.length,end)};};
  const unparen=function unparen(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;};
  const split=function split(s){s=unparen(s);let d=0;for(let i=0;i<s.length;i++){if(s[i]==="("||s[i]==="["||s[i]==="{")d++;else if(s[i]===")"||s[i]==="]"||s[i]==="}")d--;if(d===0&&s[i]==="∧")return[unparen(s.slice(0,i)),unparen(s.slice(i+1))];}throw Error("no outer and "+s.slice(0,90));};
  const norm=s=>s.replace(/\s+/g," ").trim();
  function binders(h) {
    const out=[]; let start=-1,d=0;
    for(let i=0;i<h.length;i++){
      if("([{".includes(h[i])){if(d===0)start=i;d++;}
      else if(")]}".includes(h[i])){d--;if(d===0&&start>=0){const x=h.slice(start+1,i);out.push(...x.slice(0,x.indexOf(":")).trim().split(/\s+/));start=-1;}}
    }
    return out;
  }
  const checks=[];
  const check=(name,ok,evidence)=>checks.push({name,pass:!!ok,evidence});
  const rnames=["ten_bad_fourth_values","physical_ten_ordinary_fourth","physical_ten_bad_fifth_restrictions"];
  const counts=[8,8,10];
  const examples=[...b.rawAudit.matchAll(/^example\b/gm)].map(m=>parts(b.rawAudit.slice(m.index),"example"));
  const dp=b.raw.slice(b.raw.indexOf("def TenOrdinaryFourth"),b.raw.indexOf("\nprivate theorem ten_bad_core"));
  const definition=dp.slice(dp.indexOf(":=")+2).trim();
  check("raw complete example count",examples.length===3,examples.length);
  for(let i=0;i<rnames.length;i++){
    const s=parts(b.raw,"theorem "+rnames[i]),a=examples[i];
    check(rnames[i]+" full binders",binders(s.header).length===counts[i],binders(s.header));
    check(rnames[i]+" complete audit header",s.header===a.header,counts[i]);
    const expected=s.result.replaceAll("TenOrdinaryFourth g N","("+definition+")");
    check(rnames[i]+" complete expanded result",norm(expected)===norm(a.result),expected.trim().length);
  }
  const p=parts(b.parent,"theorem actual196000_terminal100_ten_three_excluded");
  const s=parts(b.actual,"theorem actual196000_terminal100_ten_bad_fifth_excluded");
  const pa=parts(b.parentAudit,"example"),a=parts(b.actualAudit,"example");
  check("actual exact original23 header",s.header===p.header&&binders(s.header).length===23,binders(s.header));
  check("actual complete audit header",a.header===pa.header&&norm(a.header)===norm(s.header),binders(a.header).length);
  const sr=split(s.result),ar=split(a.result);
  check("entire named parent retained",sr[0]===unparen(p.result),unparen(p.result).length);
  check("entire expanded parent retained",ar[0]===unparen(pa.result),unparen(pa.result).length);
  const ad=definition.replaceAll("g N","(columnSum g W) W").replaceAll("N + 1","W + 1").replaceAll("carry g","carry (columnSum g W)").replaceAll("(N - 3)","(W - 3)");
  check("complete new actual result expanded",norm(sr[1].replace("TenOrdinaryFourth (columnSum g W) W","("+ad+")"))===norm(ar[1]),ar[1]);
  check("four exact conditional exclusions",[2,7,11,16].every(n=>sr[1].includes("columnSum g W 4 ≠ "+n))&&sr[1].includes("columnSum g W 3 = 10 →"),sr[1]);
  check("no new actual D4 premise",!s.header.includes("hD4")&&s.header===p.header,"Original hD2/hD3/hpal remain unchanged.");
  let base=p.result;for(let i=0;i<4;i++)base=split(base)[0];
  const tail=split(base)[1],terminal=split(tail)[0];
  let lowTail=tail;for(let i=0;i<3;i++)lowTail=split(lowTail)[1];
  check("same parent projection",terminal.startsWith("PriorFourthContract T L W Z p g d")&&b.actual.includes("have hBase := hOld.1.1.1.1"),terminal);
  check("derived actual D4 projection",split(lowTail)[0]==="columnSum d Z 4 ≤ 9"&&b.actual.includes("hBase.2.2.2.2.1"),split(lowTail)[0]);
  check("same canonical width and whole terminal map",b.actual.includes("have hWL : W = L := hPrevious.1.1.1.1")&&b.actual.includes("exact hPrevious.1.2.1")&&b.actual.includes("hPrevious.2.1.2.2.1 4 h4Z")&&b.actual.includes("change (iterPairs rawG W 3).2 4 = columnSum d Z 4 at hm"),"Original W=L,5≤L,Z=W+1 and iterPairs3 used.");
  check("original mode flags",b.actual.includes("actual196_later_nongrowth_flags T W g hT3 hg hcG hlater")&&b.actual.includes("hFlags.1")&&b.actual.includes("hFlags.2.1"),"No added mode premise.");
  check("public actual proof uses new raw endpoint once",(b.actual.match(/exact physical_ten_bad_fifth_restrictions/g)||[]).length===1,"No parent result weakened.");
  check("existing generic bad-value API reused",b.raw.includes("have hDHigh := two_flat_bad_values")&&!b.raw.includes("theorem two_flat_bad_values"),parts(b.badValues,"theorem two_flat_bad_values").statement);
  check("ordinary fourth result has all five SAME clauses",definition.includes("carry g 4 = 1 ∧ carry g (N - 3) = 1")&&definition.includes("e 3 = carry g 3 ∧ carry e 4 = 0 ∧ carry b 4 = 0"),definition);
  check("reverse and delay positions",b.raw.includes("folded_delay_update g N 2 h2N")&&b.raw.includes("carry g (N - 4) = (g 4 + carry g (N - 5)) / 10")&&b.raw.includes("carry e (N - 3) = (e 4 + carry e (N - 4)) / 10")&&b.raw.includes("carry b (N - 3) = (b 4 + carry b (N - 4)) / 10"),"N/N+1/N+1 exact directions.");
  check("complete endpoint audit axiom requests",rnames.every(n=>b.rawAudit.includes("#print axioms P196.Direct196Nongrowth.TerminalTenBadFifth."+n))&&b.actualAudit.includes("#print axioms P196.Direct196Nongrowth.Earlier000Terminal100TenBadFifthExcluded.actual196000_terminal100_ten_bad_fifth_excluded"),"3 raw + 1 actual.");
  check("no admissions or executable shortcuts",["raw","actual","rawAudit","actualAudit"].every(k=>!/(^|\s)(sorry|admit|axiom|unsafe|native_decide)(\s|$)/m.test(b[k])),"Source text scan; not native acceptance.");
  check("raw and actual direct imports fixed",b.raw.startsWith("import P196.Direct196Nongrowth.TerminalElevenNineThirdScalar\n")&&b.actual.startsWith("import P196.Direct196Nongrowth.Earlier000Terminal100TenThreeExcluded\nimport P196.Direct196Nongrowth.TerminalTenBadFifth\n"),"Existing scalar provider; whole parent and new raw only.");
  return {schema:"p196.g10-bad-fourth.author-first.v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,failed:checks.filter(x=>!x.pass),native_calls:0,lean_parser_calls:0,arithmetic_enumerations:0,author_status:"SOURCE_ONLY_UNCOMPILED"};
}
