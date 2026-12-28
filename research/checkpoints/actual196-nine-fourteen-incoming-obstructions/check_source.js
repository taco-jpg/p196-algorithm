function nineFourteenEvidence(reusedRows) {
 const impossible=[],eighteen=[],second=[],reflected=[],failures=[];
 const ng=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 for(let x=0;x<=18;x++)for(const a of[0,1])for(const b of[0,1]){
  if(ng(x,1,0,0,a,b))impossible.push([x,a,b]);
  if(ng(x,1,0,18,a,b)){eighteen.push([x,a,b]);if(x!==8||a!==0||b!==1)failures.push({kind:"ng18",x,a,b});}
  if(a===Math.floor((x+b)/10)&&14===(x+1)%10+(18+a)%10){second.push([x,a,b]);if(x!==5+9*a)failures.push({kind:"gsecond",x,a,b});}
 }
 for(const a of[0,1])for(const b of[0,1]){
  const r=(5+9*a+b)%10;reflected.push([a,b,r]);if(r<4||r>6)failures.push({kind:"reflected",a,b,r});
 }
 for(const[x,y,a,b]of reusedRows)if(!(x<=18&&a<=1&&b<=1&&ng(x,0,1,y,a,b)&&y<=17))failures.push({kind:"reused_ng_bound",x,y,a,b});
 if(impossible.length)failures.push({kind:"claimed_impossibility"});
 return {scope:"Only the three new isolated scalar claims and the four reflected-bit values; earlier nineteen fourth-cell rows reused without new enumeration. No profile graph or actual-orbit census.",ng_one_zero_zero:impossible,ng_one_zero_eighteen:eighteen,growing_second_rows:second,reflected_values:reflected,growing_third_interval:[Math.min(...reflected.map(r=>r[2])),9+Math.max(...reflected.map(r=>r[2]))],ng_fourth_rows_reused:reusedRows,ng_fourth_max:Math.max(...reusedRows.map(r=>r[1])),failures,native_acceptance:false,new_graph_census:false,new_ng_fourth_enumeration:false};
}

function checkNineFourteen(I,H){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=I.source,A=I.audit,P=JSON.parse(I.api_file);
 const decls=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);return{name:m[3],private:!!m[1],start:m.index,full:s.slice(m.index,end).trimEnd()+"\n"};});};
 const ds=decls(S),ps=ds.filter(d=>!d.private),raw=ps.map(d=>d.full.slice(("theorem "+d.name).length,d.full.indexOf(":=")));
 const ar=[...A.matchAll(/^example\b/gm)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index)));
 add("whole source pinned",same(H(S),I.source_pin)&&same(P.source,I.source_pin));
 add("whole expanded audit pinned",same(H(A),I.audit_pin)&&same(P.audit,I.audit_pin));
 add("exact four public declarations",same(ps.map(d=>d.name),I.names)&&ps.length===4);
 add("complete raw types in source input and audit",same(raw,I.raw_types)&&same(raw,ar));
 add("four endpoint count maps",P.full_type_count===4&&P.full_endpoint_count===4&&P.explicit_imported_types===4);
 I.names.forEach((n,i)=>{
  const fq=I.module+"."+n;
  add("complete four API maps "+n,P.raw_public_types[fq]===raw[i]&&P.raw_expanded_types[fq]===ar[i]&&P.full_public_types[fq]===raw[i].trim()&&P.full_expanded_types[fq]===ar[i].trim());
  add("full imported caller "+n,A.includes("example"+raw[i]+":= by\n  exact "+fq+" "+I.callers[i].join(" ")+"\n"));
  add("caller count and order "+n,P.explicit_argument_counts[fq]===I.callers[i].length&&same(P.argument_order[fq],I.callers[i]));
  add("source and audit axiom commands "+n,S.includes("#print axioms "+fq)&&A.includes("#print axioms "+fq));
 });
 add("no unproved placeholders or added axioms",!/^\s*(axiom|constant)\b/m.test(S)&&! /\b(sorry|admit|native_decide|implemented_by|unsafe|norm_num)\b/.test(S));
 add("only accepted Foundation and Prefix imports",same([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),I.dependencies.direct_imports.map(d=>d.module)));
 add("native status remains false",P.native_acceptance===false&&I.native_acceptance===false&&I.lean_execution===false&&P.source_status==="SOURCE_ONLY_UNCOMPILED");
 add("no full-B or occurrence claim",I.full_B_exclusion===false&&I.orbit_occurrence_claim===false);
 const donors=[{source:I.helper_source,names:I.literal_helper_names},{source:I.root_chain_source,names:["ng_zero_one_fourteen"]},{source:I.bound_source,names:["ng_zero_one_output_le_seventeen"]}];
 donors.forEach((d,j)=>{
  add("whole literal donor pin "+j,same(H(d.source),I.dependencies.literal_donors[j].hash));
  const dd=decls(d.source);
  for(const name of d.names){const a=ds.find(x=>x.name===name),b=dd.find(x=>x.name===name);add("literal donor body "+name,!!a&&!!b&&a.full.trimEnd()===b.full.trimEnd());}
 });
 add("Foundation input pin",same(H(I.foundation_source),I.dependencies.direct_imports[0].hash));
 add("Prefix input pin",same(H(I.prefix_source),I.dependencies.direct_imports[1].hash));
 add("NgCell complete bounded quotient and emission contract",S.includes("a = (x + lo) / 10")&&S.includes("hi = (x + b) / 10")&&S.includes("y + 10 * (a + hi) = 2 * x + lo + b"));
 const b=n=>ds.find(d=>d.name===n)?.full||"";
 add("both physical cuts retain both widths",I.names.slice(0,2).every(n=>b(n).includes("by_cases hng : carry p L = 0")&&b(n).includes("growing_nine_fourteen_third_bounds")));
 add("both physical widths at least four",raw.slice(0,2).every(r=>r.includes("(_hL : 4 ≤ L)")));
 add("actual cuts retain supplied Canonical width at least five",raw.slice(2).every(r=>r.includes("Canonical (orbit 196 k) d W")&&r.includes("(hW : 5 ≤ W)")));
 add("same actual predecessor with positive clock",I.names.slice(2).every(n=>b(n).includes("actual_predecessor")&&b(n).includes("actual_positive_clock k W d hcanon hW")));
 add("actual head second third transported through complete join",I.names.slice(2).every(n=>[0,1,2].every(i=>b(n).includes("((hjoin "+i+" (by omega)).trans h"+i+")"))));
 add("bound transported at same fourth coordinate",b(I.names[3]).includes("rw [hjoin 3 (by omega)] at hbound"));
 add("growing prefix yields explicit third lower and upper bounds",b("growing_nine_fourteen_third_bounds").includes("4 ≤ nextColumns p L 2 ∧ nextColumns p L 2 ≤ 15")&&b("growing_nine_fourteen_third_bounds").includes("let a := carry p (L-1)")&&b("growing_nine_fourteen_third_bounds").includes("let b := carry p (L-2)"));
 add("nongrowing eighteen carries explicitly normalized",b("ng_one_zero_eighteen").includes("simpa only [hx,Nat.reduceAdd,Nat.reduceDiv] using hl"));
 add("nongrowing fourth bound uses retained real carry cell",b(I.names[1]).includes("ng_cell p L 3 0 1 (nextColumns p L 3)"));
 const old=JSON.parse(I.reused_ng_evidence_file).cases[1].all_fourth_cells,ev=nineFourteenEvidence(old);
 add("complete reproducible scalar evidence",same(ev,I.scalar_evidence)&&ev.failures.length===0);
 add("zero target cell has no scalar solution",ev.ng_one_zero_zero.length===0);
 add("eighteen target cell is exact",same(ev.ng_one_zero_eighteen,[[8,0,1]]));
 add("four growing second rows retained",same(ev.growing_second_rows,[[5,0,0],[5,0,1],[14,1,0],[14,1,1]]));
 add("growing third interval excludes zero and eighteen",same(ev.growing_third_interval,[4,15]));
 add("all nineteen prior fourth cells and x9 wrap retained",old.length===19&&old.some(r=>r[0]===9)&&ev.ng_fourth_max===17&&ev.new_ng_fourth_enumeration===false);
 const G=JSON.parse(I.current_prior_genuine.full_text);
 add("prior genuine full report pin",same(H(I.current_prior_genuine.full_text),I.current_prior_genuine.hash));
 add("prior source/API review qualified separately",G.native_acceptance===false&&G.checks_passed===59&&G.checks_failed===0&&G.reviewed_commit==="b3f7c9b29c0f04d683b59acfe8c355dd54cecb56");
 return {schema:"p196-author-source-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_acceptance:false,lean_execution:false,independent_review:false,new_graph_census_executions:0,new_ng_fourth_enumerations:0};
}
