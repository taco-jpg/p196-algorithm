function oneFiveTwelveNineFourthEvidence(){
 const rows=[],failures=[];
 for(let x=0;x<=18;x++)for(const b of[0,1])for(const c of[0,1])for(const t of[0,1]){
  if(c===Math.floor((x+t)/10)&&9===(x+b)%10+(8+9*b+c)%10){
   rows.push({x,b,c,t});
   if(x!==1+9*c||Math.floor((x+b)/10)!==c)failures.push({x,b,c,t});
  }
 }
 return{scope:"Only the new fourth-cell quotient/emission implication and its low carry; not a predecessor graph or an orbit-occurrence computation.",rows,failures,both_carry_choices:rows.some(r=>r.c===0)&&rows.some(r=>r.c===1),native_acceptance:false};
}

function checkOneFiveTwelveNine(I,H){
 const C=[],add=(name,pass)=>C.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),P=JSON.parse(I.api_file),S=I.source,A=I.audit;
 const parse=s=>{const m=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)/gm)];return m.map((v,i)=>{const end=i+1<m.length?m[i+1].index:s.indexOf("\nend ",v.index);const full=s.slice(v.index,end<0?s.length:end).replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd()+"\n";return{name:v[3],private:!!v[1],full};});};
 const ds=parse(S),ud=parse(I.utility_source),sd=parse(I.scalar_source),pub=ds.filter(d=>!d.private),fq=I.module+"."+I.name;
 const raw=pub[0].full.slice(("theorem "+I.name).length,pub[0].full.indexOf(":=")),ar=A.slice(A.indexOf("example")+7,A.indexOf(":= by"));
 add("one actual public endpoint",pub.length===1&&pub[0].name===I.name);
 add("source complete Git/SHA/bytes",same(H(S),{bytes:I.source_pin.bytes,sha256:I.source_pin.sha256,git_blob:I.source_pin.git_blob}));
 add("audit complete Git/SHA/bytes",same(H(A),{bytes:I.audit_pin.bytes,sha256:I.audit_pin.sha256,git_blob:I.audit_pin.git_blob}));
 add("source and audit exact full raw type",raw===ar&&raw===I.raw_type);
 for(const key of["raw_public_types","raw_expanded_types"])add(key+" complete",same(P[key],{[fq]:raw}));
 for(const key of["full_public_types","full_expanded_types"])add(key+" complete",same(P[key],{[fq]:raw.trim()}));
 add("exact full inventories",P.full_type_count===1&&P.full_endpoint_count===1&&P.explicit_imported_types===1);
 const call=A.match(/\n  exact ([^\n]+)/)[1].trim().split(/\s+/);
 add("all nine audit arguments literal",call[0]===fq&&same(call.slice(1),I.callers)&&I.callers.length===9);
 add("API full caller maps",P.explicit_argument_counts[fq]===9&&same(P.argument_order[fq],I.callers));
 const head=raw.slice(0,raw.indexOf("\n    8 ≤ W")),args=[...head.matchAll(/\(([A-Za-z][A-Za-z0-9_ ]*) :/g)].flatMap(m=>m[1].trim().split(/\s+/));
 add("source caller declaration order",same(args,I.callers));
 add("Foundation and Prefix direct imports only",same([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),I.dependencies.direct_imports.map(x=>x.module)));
 add("strict autoImplicit false",S.includes("set_option autoImplicit false"));
 add("no forbidden proof bypass",!/\b(?:sorry|admit|axiom|native_decide|run_tac|unsafe|norm_num)\b/.test(S.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms .+$/gm,"")));
 add("both full public axiom requests",S.includes("#print axioms "+fq)&&A.includes("#print axioms "+fq));
 for(const n of I.dependencies.literal_utility_donor.names)add("literal utility "+n,ds.find(d=>d.name===n)?.full===ud.find(d=>d.name===n)?.full);
 for(const n of I.dependencies.literal_scalar_donor.names)add("literal scalar "+n,ds.find(d=>d.name===n)?.full===sd.find(d=>d.name===n)?.full);
 add("only eleven utility/scalar donors reused",I.dependencies.literal_utility_donor.count===9&&I.dependencies.literal_scalar_donor.count===2);
 const t=ds.find(d=>d.name==="one_five_twelve_nine_fourth_scalar").full,w=ds.find(d=>d.name==="one_five_twelve_nine_width_eight").full;
 add("new fourth scalar retains exact high quotient",t.includes("(_hback : c = (x+t)/10)"));
 add("new fourth scalar retains exact paired emission",t.includes("(_hemit : 9 = (x+b)%10+(8+9*b+c)%10)"));
 add("new fourth scalar concludes both choices",t.includes("x = 1+9*c"));
 add("proof splits the two existing bits",t.includes("b = 0 ∨ b = 1")&&t.includes("c = 0 ∨ c = 1"));
 add("all width-five/six/seven boundaries present",w.includes("W = 5 ∨ W = 6 ∨ W = 7")&&w.includes("ha.2.2.2.1 1")&&w.includes("ha.2.2.2.1 2")&&w.includes("ha.2.2.2.2 3"));
 add("center contradiction uses Std omega",w.includes("rw [h3] at hcentral\n    omega"));
 add("width boundary proved on SAME current canonical row",S.includes("one_five_twelve_nine_width_eight (columnSum d W) W haD hW h1 h2 h3"));
 add("actual predecessor at exact earlier clock",raw.includes("Canonical (orbit 196 (k-1)) p (W-1)"));
 add("all four bit bounds retained",raw.includes("a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1"));
 add("admissibility and growing width retained",raw.includes("Admissible (W-1) (columnSum p (W-1))")&&raw.includes("carry (columnSum p (W-1)) (W-1) = 1")&&raw.includes("nextWidth (columnSum p (W-1)) (W-1) = W"));
 add("complete actual join retained",raw.includes("∀ i : Nat, i < W →\n          nextColumns (columnSum p (W-1)) (W-1) i = columnSum d W i"));
 add("all four exterior formulas retained",raw.includes("[10,4+9*a,8+9*b,1+9*c]"));
 add("low carry vector retained",raw.includes("= [0,1,a,b,c]"));
 add("high carry vector retained",raw.includes("= [1,a,b,c,t]"));
 add("positive and strict actual clocks retained",raw.includes("0 < k ∧ (k-1) < k"));
 add("head-one excludes nongrowing predecessor",S.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two")&&S.includes("have hg : carry (columnSum p L) L = 1"));
 add("growing width derived from exact next-width equation",S.includes("simpa only [nextWidth,if_neg hng] using hnext")&&S.includes("have hLW : L = W-1 := by omega"));
 add("full same predecessor fields returned",S.includes("hcanP,ha,hg,hnext,hjoin,?_,?_,?_"));
 add("new low fourth carry derived from exact third",S.includes("have hl4 : carry q 4 = c")&&S.includes("rw [hp3,hl3]"));
 const E=oneFiveTwelveNineFourthEvidence();
 add("bounded new fourth-cell evidence reproduced",same(E,I.scalar_evidence));
 add("no new fourth scalar counterexample",E.failures.length===0);
 add("both fourth carry choices survive the scalar assumptions",E.both_carry_choices&&E.rows.filter(r=>r.c===0).length===4&&E.rows.filter(r=>r.c===1).length===4);
 const physical={[I.dependencies.direct_imports[0].module]:I.foundation_source,[I.dependencies.direct_imports[1].module]:I.prefix_source,utility_source:I.utility_source,scalar_source:I.scalar_source};
 add("four complete ordinary dependency leaf bindings",I.dependency_bindings.length===4&&I.dependency_bindings.every(d=>H(physical[d.key]).git_blob===d.entry.sha));
 const ug=JSON.parse(I.utility_genuine),sg=typeof I.scalar_genuine==="string"?JSON.parse(I.scalar_genuine):I.scalar_genuine;
 add("separate donor genuine reports retained",ug.schema==="p196-independent-source-api-review-v1"&&sg.schema==="p196-independent-source-api-review-v1");
 add("no claim of native or independent review",I.native_acceptance===false&&I.lean_execution===false&&I.independent_review===false&&P.native_acceptance===false);
 add("no uniform exclusion or orbit-occurrence claim",I.uniform_exclusion===false&&I.orbit_occurrence_claim===false&&I.new_graph_census===false);
 return{schema:"p196-author-source-checks-v1",checks_passed:C.filter(x=>x.pass).length,checks_failed:C.filter(x=>!x.pass).length,checks:C,native_acceptance:false,lean_execution:false,independent_review:false,new_graph_census:false};
}
