function inspectG1(I,P,selected,U,Hash){
 const checks=[];function ck(name,pass,details){checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});}
 function count(h){let n=0,i=0;while(i<h.length){if(h[i]!=="("){i++;continue;}let d=1,j=i+1;for(;j<h.length&&d;j++){if(h[j]==="(")d++;if(h[j]===")")d--;}const b=h.slice(i+1,j-1),c=U.firstAt(b,":");n+=b.slice(0,c).trim().split(/\s+/).length;i=j;}return n;}
 const norm=U.norm,strip=U.strip;
 I.sources.forEach((m,i)=>{
   ck("exact independently fetched source "+i,m.body===selected[i].source&&Hash.identity(m.body).computed_git_blob===P.modules[i].source.git_blob);
   ck("exact independently fetched audit "+i,m.audit===selected[i].audit&&Hash.identity(m.audit).computed_git_blob===P.modules[i].audit.git_blob);
   ck("exact public endpoint and axiom rosters "+i,
     JSON.stringify([...m.body.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]))===JSON.stringify(P.modules[i].endpoints)&&
     P.modules[i].endpoints.every(n=>m.body.includes("#print axioms "+n)&&m.audit.includes("#print axioms "+m.module+"."+n)));
 });
 const raw=I.sources[0],rawAudit=U.examples(raw.audit);
 ck("two complete raw examples",rawAudit.length===2);
 P.modules[0].endpoints.forEach((n,i)=>{
   const d=U.decl(raw.body,n);
   ck("full raw type "+n,norm(d.type)===norm(rawAudit[i].type)&&count(d.header)===P.modules[0].arities[i]);
 });
 for(const [i,key]of [[1,"original21"],[2,"original23"]]){
   const m=I.sources[i],p=I.parents[key],n=P.modules[i].endpoints[0];
   const d=U.decl(m.body,n),old=U.decl(p.source,p.name),a=U.examples(m.audit),pa=U.examples(p.audit);
   ck("complete single imported audit "+key,a.length===1&&pa.length===1);
   ck("unchanged full public input header "+key,d.header===old.header&&count(d.header)===P.modules[i].arities[0]&&norm(a[0].header)===norm(d.header));
   ck("literal complete source parent "+key,strip(U.proj(d.result,[1]))===strip(old.result),{characters:strip(old.result).length});
   ck("literal complete expanded audit parent "+key,strip(U.proj(a[0].result,[1]))===strip(pa[0].result),{characters:strip(pa[0].result).length});
   ck("exact entire added conclusion "+key,norm(U.proj(d.result,[2]))===norm(U.proj(a[0].result,[2]))&&norm(U.proj(d.result,[2]))===norm(i===1?I.extra21:I.extra23));
   ck("exact retained parent source and audit identities "+key,Hash.identity(p.source).computed_git_blob===p.source_pin&&Hash.identity(p.audit).computed_git_blob===p.audit_pin);
 }
 ck("three existing scalar API bodies authenticated",I.accepted_suppliers.every(p=>Hash.identity(p.source).computed_git_blob===p.pin));
 ck("physical range body authenticated",Hash.identity(I.parents.physical_range.source).computed_git_blob===I.parents.physical_range.source_pin);
 ck("supporting named contract bodies authenticated",I.supporting_definitions.every(p=>Hash.identity(p.source).computed_git_blob===p.pin));
 const p21=U.decl(I.parents.original21.source,I.parents.original21.name),w=U.witness(U.proj(p21.result,[2]));
 ck("exact seven-left terminal contract projection",norm(U.proj(p21.result,[1,1,1,1,1,1,1]))==="TerminalFourthNineContract T L W Z p g d");
 ck("one original six-witness tuple",norm(w.binders)==="∃ a K e J b H"&&I.sources[1].body.includes("⟨a, K, e, J, _b, _H, hSame, hOne⟩ := hOld.2")&&I.sources[1].body.includes(":= hSame.1.1.1"));
 ck("actual branch preserves same zero Q ports",I.sources[1].body.includes("hQB5Typed : carry q (K - 5) = 0 := hQB5")&&I.sources[1].body.includes("hQL6Typed : carry q 6 = 0 := hQL6")&&I.sources[1].body.includes("hOne hG10 hGOne"));
 ck("actual active widths derived from existing bounds",I.sources[1].body.includes("7 ≤ 9) hRefined.2.1.2.2.1")&&I.sources[1].body.includes("10 ≤ L := hRefined.2.1.2.2.2")&&I.sources[1].body.includes("hPrevious.1.1.1.1"));
 ck("original whole G map used at index5",I.sources[1].body.includes("hPrevious.1.1.1.2.1 5 h5W")&&I.sources[1].body.includes("(iterPairs u L 3).2 5 = columnSum g W 5 at h")&&I.sources[1].body.includes("[iterPairs, nextWidth, hcU0, hcV0, hcR0, if_true]"));
 ck("ordinary sixth ports from original range",I.sources[1].body.includes("using hUDiv")&&I.sources[1].body.includes("using hVDiv")&&I.sources[1].body.includes("physical_ten_one_sixth_range u L hu hL6 hcU0 hcV0 hcR0 hP"));
 ck("Q output bound keeps actual reverse6 and delay6",raw.body.includes("growing_output_bounds A 0 (u 6) (q 6) (carry q (K - 6))")&&raw.body.includes("folded_delay_update q K 5 h5K")&&raw.body.includes("folded_emission_overflow q K 6 h6K hGrow"));
 ck("two reverse-one obstruction reuses existing endpoint",raw.body.includes("have hLower := reverse_one_fifth_lower")&&raw.body.includes("hA hB hAB")&&raw.body.includes("exact incompatible_bounds (u 6) hUpper hLower"));
 ck("three reverse-zero obstruction reuses existing endpoint",raw.body.includes("exact zero_reverse_triple_impossible")&&raw.body.includes("hLower hA hB hC hAB hBC"));
 ck("all new sixth backward ports use inward index7",raw.body.includes("carry u (L - 7)")&&raw.body.includes("carry v (L - 7)")&&raw.body.includes("carry r (L - 7)")&&raw.body.includes("have h6L : 6 < L"));
 ck("typed V mode precedes R admissibility",raw.body.includes("[nextWidth, hcVNamed, if_true] using admissible_next v L hv")&&I.sources[1].body.includes("[nextWidth, hcVNamed, if_true] using admissible_next v L hv"));
 ck("new original21 public proof adds no D3 or palindrome premise",!U.decl(I.sources[1].body,P.modules[1].endpoints[0]).header.includes("hD3")&&!U.decl(I.sources[1].body,P.modules[1].endpoints[0]).header.includes("hpal"));
 ck("global23 reuses original21 on same supplied parameters",I.sources[2].body.includes("have hCut := actual196000_terminal100_ten_one_three_four\n    T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2")&&!I.sources[2].body.includes("obtain ⟨"));
 ck("global23 exact seven-case projection",I.sources[2].body.includes("(hOld.2 hG10 hGOne).2.2")&&norm(U.proj(U.proj(U.decl(I.parents.original23.source,I.parents.original23.name).result,[2]).split("→").slice(2).join("→"),[2,2])).includes("columnSum g W 5 = 10"));
 ck("no new proof holes axioms or native shortcuts",I.sources.every(m=>[m.body,m.audit].every(s=>!/(^|\s)(sorry|admit|axiom|native_decide|by_contra)(\s|$)/m.test(s))));
 ck("no new native execution or limit increase in sources",I.sources.every(m=>m.body.includes("set_option maxHeartbeats 400000")&&!m.body.includes("set_option maxHeartbeats 0")));
 return {schema:"incoming-independent-g1-three-four-comparison-v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,status:checks.every(x=>x.pass)?"PASS_SOURCE_BINDINGS":"FAILED_SOURCE_BINDINGS",native:0,Lean_parser:0,accepted_provider_replay:0};
}
