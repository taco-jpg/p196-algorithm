function inspectG8Eight(I,U,H){
 const C=[],S=I.sources,P=I.suppliers;
 const ck=(name,pass,detail)=>C.push({name,pass:!!pass,...(detail?{detail}:{})});
 function count(h){let n=0,i=0;while(i<h.length){if(h[i]!=="("){i++;continue;}let d=1,j=i+1;for(;j<h.length&&d;j++){if(h[j]==="(")d++;if(h[j]===")")d--;}let b=h.slice(i+1,j-1);n+=b.slice(0,U.firstAt(b,":")).trim().split(/\s+/).length;i=j;}return n;}
 function expand(t){for(const[n,d]of Object.entries(I.definitions))t=t.replace(new RegExp("\\b"+n+"\\b","g"),"(fun "+d.binders+" =>\n"+d.body+")");return t;}
 ck("all exact selected identities",Object.entries({...S,...P}).every(([k,v])=>JSON.stringify(H.identity(v))===JSON.stringify(I.bindings[k])));
 const sa=U.examples(S.scalarAudit),pa=U.examples(S.physicalAudit),aa=U.examples(S.actualAudit);
 ck("eight complete imported examples",sa.length===3&&pa.length===4&&aa.length===1);
 for(const[i,n]of I.modules[0].endpoints.entries()){const d=U.decl(S.scalar,n);ck("full scalar "+n,U.norm(d.type)===U.norm(sa[i].type)&&count(d.header)===I.modules[0].input_counts[i]);}
 for(const[i,n]of I.modules[1].endpoints.entries()){const d=U.decl(S.physical,n);ck("full physical named "+n,U.norm(d.type)===U.norm(pa[i].type)&&count(d.header)===I.modules[1].input_counts[i]);ck("full physical expanded "+n,U.norm(expand(d.type))===U.norm(pa[i+2].type));}
 const d=U.decl(S.actual,I.modules[2].endpoints[0]),old=U.decl(P.parent,"actual196000_terminal100_ten_eight_fifteen_excluded"),oldAudit=U.examples(P.parentAudit)[0];
 ck("original23 whole public header literal",d.header===old.header&&count(d.header)===23&&U.norm(aa[0].header)===U.norm(d.header));
 ck("whole named parent literal",U.strip(U.proj(d.result,[1]))===U.strip(old.result),{characters:U.strip(old.result).length});
 ck("whole expanded parent literal",U.strip(U.proj(aa[0].result,[1]))===U.strip(oldAudit.result),{characters:U.strip(oldAudit.result).length});
 ck("exact new actual consequence",U.norm(U.proj(d.result,[2]))===U.norm(I.intended_extra));
 ck("full expanded new consequence",U.norm(U.proj(aa[0].result,[2]))===U.norm(expand(I.intended_extra)));
 ck("six exact public endpoint rosters",I.modules.every((m,i)=>JSON.stringify([...S[["scalar","physical","actual"][i]].matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]))===JSON.stringify(m.endpoints)));
 ck("all complete axiom commands",I.modules.every((m,i)=>m.endpoints.every(n=>S[["scalar","physical","actual"][i]].includes("#print axioms "+n)&&S[["scalarAudit","physicalAudit","actualAudit"][i]].includes("#print axioms "+m.module+"."+n))));
 let applied=I.selection.old_source;for(const e of I.selection.edits)applied=applied.replace(e.old,e.new);
 let inverse=S.scalar;for(const e of [...I.selection.edits].reverse())if(e.new)inverse=inverse.replace(e.new,e.old);else{const after=I.selection.old_source.slice(I.selection.old_source.indexOf(e.old)+e.old.length);inverse=inverse.replace(after.slice(0,after.indexOf("\n")),e.old+after.slice(0,after.indexOf("\n")));}
 ck("selected reuse forward patch exact",applied===S.scalar);
 ck("all scalar public contracts unchanged by reuse",I.modules[0].endpoints.every(n=>U.decl(S.scalar,n).type===U.decl(I.selection.old_source,n).type));
 ck("lower-two provider directly reused",S.scalar.includes("have hOld := zero_reverse_lower_two u v r x y z hx hy hz")&&!S.scalar.includes("theorem zero_reverse_lower_two")&&!S.scalar.includes("zero_reverse_input_two"));
 ck("both lower-two arms retained in actual projection",S.scalar.includes("rcases hOld with hTwo | hFour")&&S.scalar.includes("hTwo.2.2.1, hTwo.2.2.2.2.2")&&S.scalar.includes("hFour.2.2.1, hFour.2.2.2.2.2"));
 ck("full lower-two provider first15 inputs",count(U.decl(P.lowerTwo,"zero_reverse_lower_two").header)===15&&U.decl(P.lowerTwo,"zero_reverse_lower_two").result.includes("a = 2 ∧ b = 4 ∧ c = 9")&&U.decl(P.lowerTwo,"zero_reverse_lower_two").result.includes("a = 4 ∧ b = 9 ∧ c = 9"));
 ck("exact fifth eight scalar ports",U.norm(U.decl(S.scalar,"zero_one_one_eight_ports").result)==="u = 8 ∧ v = 17 ∧ r = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0");
 ck("terminal shifted ordinary11 equations",U.decl(S.scalar,"two_flat_one_high_values").header.includes("(e + 1) % 10")&&U.decl(S.scalar,"two_flat_one_high_values").header.includes("(b + 1) % 10")&&U.decl(S.scalar,"two_flat_one_high_values").result==="11 ≤ d");
 ck("whole old upper profile retained",I.definitions.TenEightEightUpstream.body.startsWith("let v := nextColumns u L\n  let r := nextColumns v L\n  TenEightUpstream u L ∧"));
 ck("exact same upper reverse000 ordinary011",I.definitions.TenEightEightUpstream.body.includes("carry u (L - 6) = 0 ∧ carry v (L - 6) = 0 ∧ carry r (L - 6) = 0")&&I.definitions.TenEightEightUpstream.body.includes("carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1"));
 ck("full terminal result retained",U.norm(U.decl(S.physical,"physical_ten_eight_eight_not_nine").result)==="TenEightTerminalResult g N ∧ g 6 ≠ 9");
 ck("all active sixth-index guards",S.physical.includes("have h6L : 6 < L")&&S.physical.includes("have h6N : 6 < N")&&S.physical.includes("have h6E : 6 < N + 1"));
 ck("upper flat and terminal growing-flat modes explicit",S.physical.includes("have hVFlat : carry v L = 0 := hcV")&&S.physical.includes("have hRFlat : carry r L = 0 := hcR")&&S.physical.includes("folded_emission_overflow g N 6 h6N hcG")&&S.physical.includes("folded_emission_no_overflow b (N + 1) 6 h6E"));
 ck("terminal actual inward7 carry widths",S.physical.includes("(carry e ((N + 1) - 7)) (carry b ((N + 1) - 7))")&&S.physical.includes("have hE6 : e 6 = 17 + carry g (N - 6)"));
 ck("same original G whole-map at5 and6",S.actual.includes("hPrevious.1.1.1.2.1 5 h5W")&&S.actual.includes("hPrevious.1.1.1.2.1 6 h6W")&&S.actual.includes("hMapG6.symm.trans (hNine hTwo)"));
 ck("same original D6 whole-map and existing all-low bound",S.actual.includes("hPrevious.2.1.2.2.1 6 h6Z")&&S.actual.includes("exact hAllLow 6 h6Z")&&!d.header.includes("hD6"));
 ck("original actual widths derived",S.actual.includes("W = L := hPrevious.1.1.1.1")&&S.actual.includes("Z = W + 1 := hPrevious.2.1.2.1")&&S.actual.includes("7 ≤ 10"));
 ck("exact ten-projection and guarded iteration",U.norm(U.proj(I.definitions.TenEightEightUpstream.body,Array(10).fill(2)))===U.norm("(2 ≤ u 6 → nextColumns r L 6 = 9)")&&S.actual.includes("hUp.2.2.2.2.2.2.2.2.2.2")&&S.actual.split("<;> rfl").length-1===2);
 ck("no public physical or actual omega",!S.physical.slice(S.physical.indexOf("theorem physical_ten_eight_eight_upstream"),S.physical.indexOf("private theorem eight_terminal_values")).includes("omega")&&!S.physical.slice(S.physical.indexOf("theorem physical_ten_eight_eight_not_nine")).includes("omega")&&!S.actual.includes("omega"));
 ck("no admissions evaluators or new axioms",Object.values(S).every(s=>!/(^|\s)(sorry|admit|axiom|native_decide|unsafe|implemented_by)(\s|$)/m.test(s)));
 ck("native parser enumeration and ref counters zero",Object.values(I.verification).every(x=>x===0));
 return {schema:"p196-g8-fifth-eight-author-first-v1",checks:C,passed:C.filter(x=>x.pass).length,total:C.length,status:C.every(x=>x.pass)?"PASS_SOURCE_TEXT_ONLY":"AUTHOR_COMPARISON_FAILED",native:0,parser:0,enumeration:0};
}
