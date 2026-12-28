function highThirdSelectionEvidence(){
 const bits=[0,1],capBad=[],maximal=[],positive=[],oneBranch=[],boundary=[],failures=[];
 for(let residue=0;residue<10;residue++)for(const a of bits)for(const b of bits){
  const y=residue+(4+9*a+b)%10;if(y>14)capBad.push([residue,a,b,y]);
 }
 for(let x=0;x<=18;x++)for(const a of bits)for(const b of bits)for(const c of bits)
  if(b===Math.floor((x+c)/10)&&14===(x+a)%10+(4+9*a+b)%10){
   maximal.push([x,a,b,c]);if(a!==0||b!==1||x!==9||c!==1)failures.push({case:"maximal",x,a,b,c});
  }
 for(const s of bits)for(let x=0;x<=18;x++)for(const a of bits)for(const b of bits)
  if((s!==1||x<=9)&&a===Math.floor((x+s)/10)&&1===Math.floor((x+b)/10)){
   const U=2*x+s+b-10*(a+1);if(U<0)continue;
   if(s===1)oneBranch.push([s,x,a,b,U]);
   if(U>0){positive.push([s,x,a,b,U]);if(s!==0)failures.push({case:"positive",s,x,a,b,U});}
  }
 for(const u of bits)for(let x=0;x<=18;x++)for(const a of bits)for(const b of bits)
  if(a===Math.floor(x/10)&&1===Math.floor((x+b)/10)&&1+7*u+10*(a+1)===2*x+b){
   boundary.push([u,x,a,b]);if(x!==10+4*u||a!==1||b!==1-u)failures.push({case:"boundary",u,x,a,b});
  }
 return {scope:"Displayed scalar lemmas only; the universal cap is checked for every possible residue. No graph or orbit census.",cap_bad:capBad,maximal_third:maximal,positive_rows:positive,retained_zero_fourth_s1:oneBranch,one_or_eight_rows:boundary,failures,no_graph_census:true,native_acceptance:false};
}
function checkOneFiveSelection(I,H){
 const C=[],add=(name,pass)=>C.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),S=I.source,A=I.audit,API=JSON.parse(I.api_file);
 const decls=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);return{name:m[3],private:!!m[1],start:m.index,full:s.slice(m.index,end).trimEnd()+"\n"};});};
 const ds=decls(S),ps=ds.filter(d=>!d.private),raw=ps.map(d=>d.full.slice(("theorem "+d.name).length,d.full.indexOf(":="))),expanded=[...A.matchAll(/^example\b/gm)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index)));
 add("whole source pin",same(H(S),I.source_pin)&&H(S).bytes===13889);
 add("whole audit pin",same(H(A),I.audit_pin)&&H(A).bytes===3552);
 add("four complete public endpoints",same(ps.map(d=>d.name),I.names)&&ps.length===4);
 add("four complete source/audit types",same(raw,I.raw_types)&&same(raw,expanded)&&same(raw.map(r=>H(r).bytes),[227,239,1135,1115]));
 for(let i=0;i<4;i++){
  const head=raw[i].slice(0,raw[i].indexOf(" :\n")),args=[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
  add("complete ordered imported caller "+i,same(args,I.callers[i])&&A.includes("exact "+I.module+"."+I.names[i]+" "+args.join(" ")));
 }
 for(const k of["raw_public_types","raw_expanded_types"])add(k,same(Object.values(API[k]),raw));
 for(const k of["full_public_types","full_expanded_types"])add(k,same(Object.values(API[k]),raw.map(r=>r.trim())));
 add("API argument counts",same(Object.values(API.explicit_argument_counts),[6,7,9,11]));
 add("exact direct imports",same(S.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","import P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions"]));
 add("no proof holes or unchecked mechanisms",![S,A].some(s=>/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|run_tac)\b/.test(s)));
 const copy=(n,donor)=>{const d=ds.find(x=>x.name===n),o=decls(donor).find(x=>x.name===n);return d&&o&&donor.slice(o.start,o.start+d.full.length)===d.full;};
 for(const n of I.dependencies.literal_private_helpers.names)add("literal utility "+n,copy(n,I.helper_source));
 add("literal one-five second scalar",copy("one_five_second_scalar",I.scalar_source));
 add("complete helper donor",same(H(I.helper_source),I.dependencies.literal_private_helpers.hash));
 add("complete scalar donor",same(H(I.scalar_source),I.dependencies.literal_second_scalar.hash));
 add("complete accepted Foundation",same(H(I.foundation_source),I.dependencies.direct_imports[0].hash));
 add("complete accepted PrefixObstruction",same(H(I.prefix_source),I.dependencies.direct_imports[1].hash));
 const P=JSON.parse(I.parent_api),pd=decls(I.parent_source).find(d=>d.name==="actual196_two_eleven_nine_incoming"),pr=pd.full.slice(("theorem "+pd.name).length,pd.full.indexOf(":="));
 add("complete Task19 source/audit pins",same(H(I.parent_source),I.dependencies.direct_imports[2].source)&&same(H(I.parent_audit),I.dependencies.direct_imports[2].audit));
 add("entire consumed parent type",Object.values(P.raw_public_types)[4]===pr&&same(H(pr),I.dependencies.direct_imports[2].raw_type)&&I.parent_audit.includes(pr));
 add("physical bound uses head1 obstruction",ps[0].full.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two"));
 add("unbounded residue cap uses mod_lt",S.includes("have _hmod : (x+a)%10 < 10 := Nat.mod_lt _ (by decide)"));
 add("maximal third preserves same ports",ps[0].full.includes("one_five_third_maximal (p 2) a b c hx2 hab hbb hcb hback2 hemax")&&ps[0].full.includes("[hp2,hl3,hc1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]"));
 add("actual bound same canonical predecessor",ps[1].full.includes("actual_predecessor k W d hk hcanon hW")&&ps[1].full.includes("hjoin2.trans hthird"));
 add("positive consumer obtains complete Task19 tuple",ps[2].full.includes("⟨hW6,hk,hstrict,p,s,x,a,b,hcanP,haP,hngP,hnextP,hjoinP,")&&ps[2].full.includes("hs,hx,hab,hbb,hpreP,hlowP,hhighP,haq,hbq,he⟩"));
 add("cap is invoked on the SAME actual p",ps[2].full.includes("actual196_one_five_high_third_bounds (k-1) W p hcanP hW hp0 hp1"));
 add("s1 case retained until its actual cap",ps[2].full.includes("have hcap : s = 1 → x ≤ 9")&&ps[2].full.includes("have hp2max : columnSum p W 2 = 14"));
 add("strictly positive fourth is explicit",raw[2].includes("(hpositive : 0 < columnSum d W 3)")&&ps[2].full.includes("haq hbq he hpositive"));
 add("positive same width clock and full join",raw[2].includes("Canonical (orbit 196 (k-1)) p W")&&raw[2].includes("nextWidth (columnSum p W) W = W")&&raw[2].includes("∀ i : Nat, i < W →")&&raw[2].includes("(k-1) < k"));
 add("positive all paired carries and equations",raw[2].includes("[0,0,0,0,a]")&&raw[2].includes("[0,0,1,1,b]")&&raw[2].includes("a = x/10 ∧ 1 = (x+b)/10")&&raw[2].includes("columnSum d W 3+10*(a+1) = 2*x+b"));
 add("both one/eight cases explicitly parameterized",raw[3].includes("(hu : u ≤ 1)")&&raw[3].includes("columnSum d W 3 = 1+7*u"));
 add("correlated source10/14 and reflected1/0",raw[3].includes("[1,5,9,10+4*u]")&&raw[3].includes("[0,0,0,0,1]")&&raw[3].includes("[0,0,1,1,1-u]"));
 add("boundary full actual join preserved",raw[3].includes("Canonical (orbit 196 (k-1)) p W")&&raw[3].includes("∀ i : Nat, i < W →")&&raw[3].includes("nextWidth (columnSum p W) W = W"));
 add("boundary complete fourth equations",raw[3].includes("1 = (10+4*u)/10 ∧ 1 = (10+4*u+(1-u))/10")&&raw[3].includes("columnSum d W 3+20 = 2*(10+4*u)+(1-u)"));
 const E=highThirdSelectionEvidence();
 add("whole scalar evidence",same(E,I.scalar_evidence)&&E.failures.length===0);
 add("universal third cap on all residues",E.cap_bad.length===0);
 add("third14 extremal configuration exact",same(E.maximal_third,[[9,0,1,1]]));
 add("zero-fourth s1 is retained",same(E.retained_zero_fourth_s1,[[1,9,1,1,0]]));
 add("positive selector all18 possibilities",E.positive_rows.length===18&&E.positive_rows.every(r=>r[0]===0));
 add("both correlated target boundaries",same(E.one_or_eight_rows,[[0,10,1,1],[1,14,1,0]]));
 add("exact pre-reset source restored",I.recovery.exact_unpublished_hash_restored===true&&same(I.recovery.recorded_source_hash,H(S)));
 add("native pending and no graph census",I.native_acceptance===false&&API.native_acceptance===false&&E.no_graph_census===true);
 return {schema:"p196-author-source-checks-v1",checks_passed:C.filter(c=>c.pass).length,checks_failed:C.filter(c=>!c.pass).length,checks:C,native_acceptance:false,lean_execution:false,new_graph_census_executions:0};
}
