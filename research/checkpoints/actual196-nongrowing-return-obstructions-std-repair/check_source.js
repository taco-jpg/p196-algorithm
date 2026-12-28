function boundedReturnEvidence() {
 const bits=[0,1], second=[], third=[], ngPair=[], growingHeads=[], growingSecond=[], ngThird=[];
 const lowerRemainders=[], fourthCells=[], failures=[];
 const ng=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 for(let x=0;x<=18;x++)for(const a of bits)for(const b of bits){
  if(a===Math.floor((x+b)/10)&&5===(x+1)%10+(10+a)%10){
   second.push([x,a,b]);if(x!==4+9*a)failures.push({case:"one_five_second",x,a,b});
  }
  if(ng(x,0,1,18,a,b))ngPair.push([x,a,b]);
  if(11+10*a===x+1&&1===Math.floor((x+b)/10))growingHeads.push([x,a,b]);
  if(a===Math.floor((x+b)/10)&&11===(x+1)%10+(11+a)%10){
   growingSecond.push([x,a,b]);if(x!==18||a!==1)failures.push({case:"two_eleven_growing_second",x,a,b});
  }
  if(ng(x,0,1,9,a,b)){
   ngThird.push([x,a,b]);if(x!==9+5*a||b!==1)failures.push({case:"two_eleven_nine_third",x,a,b});
  }
  for(const c of bits)if(b===Math.floor((x+c)/10)&&12===(x+a)%10+(4+9*a+b)%10){
   third.push([x,a,b,c]);if(x!==8+9*b)failures.push({case:"one_five_twelve_third",x,a,b,c});
  }
 }
 for(const b of bits)for(const c of bits){
  const y=(8+9*b+c)%10;lowerRemainders.push([b,c,y]);if(y<7)failures.push({case:"fourth_lower_bound",b,c,y});
 }
 let growingPairMaximum=0;
 for(let x=0;x<=18;x++)for(const b of bits)growingPairMaximum=Math.max(growingPairMaximum,x%10+(10+b)%10);
 for(const s of bits)for(let x=0;x<=18;x++)for(const a of bits)for(const b of bits){
  if(a===Math.floor((x+s)/10)&&1===Math.floor((x+b)/10)){
   const y=2*x+s+b-10*(a+1);
   fourthCells.push([s,x,a,b,y]);
   if(y<0||y>18||y!==(x+s)%10+(x+b)%10)failures.push({case:"fourth_expanded_equation",s,x,a,b,y});
  }
 }
 return {scope:"Finite checks of the displayed scalar formulas only; no graph or orbit census.",no_graph_census:true,
  one_five_second:second,one_five_twelve_third:third,fourth_reflected_remainders:lowerRemainders,
  nongrowing_eleven_eighteen_solutions:ngPair,growing_head_eleven:growingHeads,growing_eleven_second_maximum:growingPairMaximum,
  two_eleven_growing_second:growingSecond,nongrowing_two_eleven_nine_third:ngThird,
  retained_fourth_cells:fourthCells,failures,native_acceptance:false};
}
function checkReturnObstructions(I,H) {
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=I.source,A=I.audit,API=JSON.parse(I.api_file);
 const decls=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>{const e=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);return {name:m[3],private:!!m[1],start:m.index,full:s.slice(m.index,e).trimEnd()+"\n"};});};
 const ds=decls(S),ps=ds.filter(d=>!d.private),raw=ps.map(d=>d.full.slice(("theorem "+d.name).length,d.full.indexOf(":=")));
 const examples=[...A.matchAll(/^example\b/gm)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index)));
 add("complete source pin",same(H(S),I.source_pin)&&H(S).bytes===16657);
 add("complete audit pin",same(H(A),I.audit_pin)&&H(A).bytes===2802);
 add("five public endpoint names",same(ps.map(d=>d.name),I.names)&&ps.length===5);
 add("complete source/audit types",same(raw,I.raw_types)&&same(raw,examples));
 add("complete type byte lengths",same(raw.map(x=>H(x).bytes),[197,147,211,165,1125]));
 for(let i=0;i<5;i++){
  const head=raw[i].slice(0,raw[i].indexOf(" :\n")),args=[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
  add("full explicit caller "+i,same(args,I.callers[i])&&A.includes("exact "+I.module+"."+I.names[i]+" "+args.join(" ")));
 }
 for(const k of ["raw_public_types","raw_expanded_types"])add(k,same(Object.values(API[k]),raw));
 for(const k of ["full_public_types","full_expanded_types"])add(k,same(Object.values(API[k]),raw.map(r=>r.trim())));
 add("API caller maps",same(Object.values(API.argument_order),I.callers)&&same(Object.values(API.explicit_argument_counts),[7,6,8,7,8]));
 add("two direct accepted imports",same(S.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 add("no unchecked Lean proof command",![S,A].some(s=>/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|run_tac)\b/.test(s)));
 const copy=(name,donor)=>{const candidate=ds.find(d=>d.name===name),origin=decls(donor).find(d=>d.name===name);return !!candidate&&!!origin&&donor.slice(origin.start,origin.start+candidate.full.length)===candidate.full;};
 for(const n of I.dependencies.literal_private_helpers.names)add("literal utility "+n,copy(n,I.helper_source));
 add("literal earlier one-five second scalar",copy("one_five_second_scalar",I.scalar_source));
 for(const n of I.dependencies.failed_draft_provenance.reused_valid_components)add("complete reused scalar "+n,copy(n,I.failed_draft_source));
 add("accepted Foundation whole input",same(H(I.foundation_source),I.dependencies.direct_imports[0].hash));
 add("accepted PrefixObstruction whole input",same(H(I.prefix_source),I.dependencies.direct_imports[1].hash));
 add("whole utility donor",same(H(I.helper_source),I.dependencies.literal_private_helpers.hash));
 add("whole second-scalar donor",same(H(I.scalar_source),I.dependencies.literal_second_scalar.hash));
 add("failed draft retained only as provenance",same(H(I.failed_draft_source),I.dependencies.failed_draft_provenance.hash)&&I.dependencies.failed_draft_provenance.imported===false);
 add("failed profileB/profileG not consumed",!S.includes("nongrowing_one_six_fifteen_impossible")&&!S.includes("profileB")&&!S.includes("profileG"));
 add("physical one-five twelve same source",ps[0].full.includes("rw [hp2,hl3] at he3")&&ps[0].full.includes("have hright : 7 ≤ (8+9*b+c)%10"));
 add("physical pair both incoming widths",ps[1].full.includes("by_cases hng")&&ps[1].full.includes("ng_cell p L 1 0 1 18")&&ps[1].full.includes("have hright : (10+carry p (L-1))%10 ≤ 1"));
 add("actual lower bound same canonical predecessor",ps[2].full.includes("actual_predecessor k W d hk hcanon hW")&&ps[2].full.includes("hjoinP 3 (by omega)"));
 add("actual pair same canonical predecessor",ps[3].full.includes("actual_predecessor k W d hk hcanon hW")&&ps[3].full.includes("no_admissible_into_eleven_eighteen (columnSum p L)"));
 add("actual third-odd width exclusion",S.includes("ha.2.2.2.2 2 (by omega) (by omega)")&&ps[4].full.includes("two_eleven_nine_width_six"));
 add("growing branch actual-clock obstruction",ps[4].full.includes("actual196_eleven_eighteen_impossible (k-1) L p hcanP hL5 hp0 hp1"));
 add("growing predecessor has adequate actual width",ps[4].full.includes("have hLW : L+1 = W")&&ps[4].full.includes("have hL5 : 5 ≤ L"));
 add("both third9/14 retained",raw[4].includes("[1,5,9+5*s,x]")&&raw[4].includes("s ≤ 1"));
 add("same exact predecessor clock and width",raw[4].includes("Canonical (orbit 196 (k-1)) p W")&&raw[4].includes("0 < k ∧ (k-1) < k"));
 add("complete nextWidth and join",raw[4].includes("nextWidth (columnSum p W) W = W")&&raw[4].includes("∀ i : Nat, i < W →"));
 add("same low and reflected histories",raw[4].includes("[0,0,0,s,a]")&&raw[4].includes("[0,0,1,1,b]"));
 add("full fourth-cell quotient and output equations",raw[4].includes("a = (x+s)/10 ∧ 1 = (x+b)/10")&&raw[4].includes("columnSum d W 3+10*(a+1) = 2*x+s+b"));
 const E=boundedReturnEvidence();
 add("exact finite scalar evidence",same(E,I.scalar_evidence)&&E.failures.length===0);
 add("second scalar four solutions",same(E.one_five_second,[[4,0,0],[4,0,1],[13,1,0],[13,1,1]]));
 add("third12 scalar eight solutions",E.one_five_twelve_third.length===8&&E.one_five_twelve_third.every(r=>r[0]===8+9*r[2]));
 add("fourth lower bound7",same(E.fourth_reflected_remainders,[[0,0,8],[0,1,9],[1,0,7],[1,1,8]]));
 add("nongrowing pair no cell",E.nongrowing_eleven_eighteen_solutions.length===0);
 add("growing pair head and second cap",same(E.growing_head_eleven,[[10,0,0],[10,0,1]])&&E.growing_eleven_second_maximum===10);
 add("actual growing source18",same(E.two_eleven_growing_second,[[18,1,0],[18,1,1]]));
 add("both nongrowing third rows",same(E.nongrowing_two_eleven_nine_third,[[9,0,1],[14,1,1]]));
 add("fourth-cell equations preserve all38 bit states",E.retained_fourth_cells.length===38);
 add("physical and actual scope retained",raw[0].includes("(_hL : 4 ≤ L)")&&raw[1].includes("(_hL : 2 ≤ L)")&&raw.slice(2).every(r=>r.includes("(hW : 5 ≤ W)")));
 add("native pending, no graph census",I.native_acceptance===false&&API.native_acceptance===false&&E.no_graph_census===true);
 return {schema:"p196-author-source-checks-v1",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks,native_acceptance:false,lean_execution:false,new_graph_census_executions:0};
}

function checkStdRepair(I,H){
 const r=checkReturnObstructions(I,H),C=[],add=(name,pass)=>C.push({name,pass:!!pass});
 const f=I.repair.frame,old=I.repair.before_source,S=I.source;
 add("unique exact correction frame",old.split(f.before).length===2&&old.replace(f.before,f.after)===S);
 add("exact reverse correction",S.replace(f.after+"\nprivate theorem nongrowing_two_eleven_nine_profile",f.before+"\nprivate theorem nongrowing_two_eleven_nine_profile")===old);
 add("closed central contradiction retained",S.includes("rw [h2] at hcentral\n  omega\n"));
 add("unavailable tactic absent",!S.includes("norm_num"));
 add("whole audit unchanged",I.audit===I.repair.original_audit);
 const oldAPI=JSON.parse(I.repair.original_api),api=JSON.parse(I.api_file);
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])add("unchanged "+k,JSON.stringify(oldAPI[k])===JSON.stringify(api[k]));
 return {...r,checks_passed:r.checks_passed+C.filter(c=>c.pass).length,checks_failed:r.checks_failed+C.filter(c=>!c.pass).length,checks:[...r.checks,...C],original_author_checks:61,repair_checks:C.length,native_acceptance:false};
}
