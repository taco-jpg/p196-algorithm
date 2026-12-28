function fourthBoundEvidence(){
 const cases=[{lo:1,hi:1,threshold:9,bound:14},{lo:0,hi:1,threshold:14,bound:17},{lo:1,hi:1,threshold:17,bound:18}],bits=[0,1],failures=[];
 const rows=cases.map(q=>{
  const all=[],retained=[];
  for(let x=0;x<=18;x++)for(const a of bits)for(const b of bits){
   if(a!==Math.floor((x+q.lo)/10)||q.hi!==Math.floor((x+b)/10))continue;
   const y=2*x+q.lo+b-10*(a+q.hi);if(y<0)continue;
   all.push([x,y,a,b]);if(y>=q.threshold){retained.push([x,y,a,b]);if(x<q.bound)failures.push({q,x,y,a,b});}
  }
  return {...q,all_fourth_cells:all,retained_cells:retained,minimum_source:Math.min(...retained.map(r=>r[0]))};
 });
 return {scope:"Three displayed paired fourth-cell inequalities only; no profile graph or orbit census.",cases:rows,failures,native_acceptance:false};
}
function checkTenThirteenFiveBound(I,H){
 const C=[],add=(name,pass)=>C.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),S=I.source,A=I.audit,API=JSON.parse(I.api_file);
 const decls=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);return{name:m[3],private:!!m[1],start:m.index,full:s.slice(m.index,end).trimEnd()+"\n"};});};
 const ds=decls(S),ps=ds.filter(d=>!d.private),p=ps[0],raw=p.full.slice(("theorem "+p.name).length,p.full.indexOf(":=")),ea=A.slice(A.indexOf("example")+7,A.indexOf(":=",A.indexOf("example"))),fq=I.module+"."+I.name;
 add("complete source pin",same(H(S),I.source_pin)&&H(S).bytes===18622);
 add("complete expanded audit pin",same(H(A),I.audit_pin)&&H(A).bytes===816);
 add("one full public endpoint",ps.length===1&&p.name===I.name);
 add("complete exact source and audit type",raw===ea&&raw===I.raw_type&&H(raw).bytes===212);
 const args=[...raw.slice(0,raw.indexOf(" :\n")).matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
 add("all eight explicit callers in order",same(args,I.callers)&&args.length===8&&A.includes("exact "+fq+" "+args.join(" ")));
 for(const k of["raw_public_types","raw_expanded_types"])add(k,Object.keys(API[k]).length===1&&API[k][fq]===raw);
 for(const k of["full_public_types","full_expanded_types"])add(k,Object.keys(API[k]).length===1&&API[k][fq]===raw.trim());
 add("full API count and caller contract",API.full_type_count===1&&API.full_endpoint_count===1&&API.explicit_imported_types===1&&API.explicit_argument_counts[fq]===8&&same(API.argument_order[fq],args));
 add("exact three imports",same(S.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","import P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions"]));
 add("no proof holes or unchecked mechanisms",![S,A].some(s=>/\b(sorry|admit|axiom|native_decide|norm_num|unsafe|implemented_by|run_tac)\b/.test(s)));
 const donor=decls(I.helper_source);
 for(const n of I.dependencies.literal_donor.names){
  const d=ds.find(x=>x.name===n),o=donor.find(x=>x.name===n);
  add("literal donor "+n,!!d&&!!o&&I.helper_source.slice(o.start,o.start+d.full.length)===d.full);
 }
 add("complete twenty-declaration donor pin",I.dependencies.literal_donor.names.length===20&&same(H(I.helper_source),I.dependencies.literal_donor.hash));
 add("whole accepted Foundation input",same(H(I.foundation_source),I.dependencies.direct_imports[0].hash));
 add("whole accepted PrefixObstruction input",same(H(I.prefix_source),I.dependencies.direct_imports[1].hash));
 const B=I.dependencies.direct_imports[2],BA=JSON.parse(I.bound_api),BR=JSON.parse(I.bound_genuine),bd=decls(I.bound_source).find(d=>d.name==="actual196_one_six_twelve_fourth_le_seventeen"),bt=bd.full.slice(("theorem "+bd.name).length,bd.full.indexOf(":="));
 add("complete actual-bound source and audit",same(H(I.bound_source),B.source)&&same(H(I.bound_audit),B.audit));
 add("whole consumed actual-bound interface",bt===B.complete_consumed_raw_type&&same(H(bt),B.raw_type)&&I.bound_audit.includes(bt)&&BA.raw_public_types[B.consumed_endpoint]===bt);
 add("bound genuine exact source authority",same(H(I.bound_genuine),B.genuine_report)&&BR.status==="SOURCE_API_PASS_NATIVE_PENDING"&&BR.source_origin_commit===B.source_core&&BR.native_acceptance===false);
 const qs=[
  ["incoming_ten_thirteen_five_fourth_ge_nine","incoming_ten_thirteen_five_eleven",9,14,1,"[0,0,0,1]","[0,0,1,1]"],
  ["incoming_five_six_twelve_fourth_ge_fourteen","incoming_five_six_twelve_fifteen",14,17,0,"[0,0,1,0]","[0,1,0,1]"],
  ["incoming_two_thirteen_five_fourth_ge_seventeen","incoming_two_thirteen_five_seventeen",17,18,1,"[0,0,0,1]","[0,0,1,1]"]
 ];
 for(const[n,old,threshold,bound,lo,low,high]of qs){
  const d=ds.find(d=>d.name===n),o=donor.find(d=>d.name===old),header=d.full.slice(0,d.full.indexOf(":= by"));
  const oldProof=o.full.slice(o.full.indexOf(":= by")+5,o.full.indexOf("  obtain ⟨hp3,hl4,hh4⟩ :=")),newProof=d.full.slice(d.full.indexOf(":= by")+5,d.full.indexOf("  have hc3 :="));
  add("literal first-three incoming proof "+n,newProof===oldProof);
  add("inequality threshold and source bound "+n,header.includes("(h3 : "+threshold+" ≤ nextColumns p L 3)")&&header.includes(bound+" ≤ p 3"));
  add("both full carry sides and fourth NgCell "+n,header.includes("= "+low)&&header.includes("= "+high)&&header.includes("NgCell (p 3) "+lo+" 1 (nextColumns p L 3) (carry p 4) (carry p (L-4))"));
 }
 add("only actual Canonical source asserted",raw.includes("Canonical (orbit 196 k) d W")&&raw.includes("(hW : 5 ≤ W)")&&raw.includes("columnSum d W 0 = 10")&&raw.includes("columnSum d W 1 = 13")&&raw.includes("columnSum d W 2 = 5")&&raw.endsWith("columnSum d W 3 ≤ 8 "));
 add("all target fourth values included",!raw.includes("(h3")&&!raw.includes("= 11"));
 add("three actual predecessor calls at exact nested clocks",p.full.includes("actual_predecessor k W d hk hcanon hW")&&p.full.includes("actual_predecessor (k-1) W p hkp hp hW")&&p.full.includes("actual_predecessor ((k-1)-1) W q hkq hq hW"));
 add("three same-width equalities from retained nextWidth",p.full.includes("simpa only [nextWidth,if_pos hng] using hnext")&&p.full.includes("simpa only [nextWidth,if_pos hqng] using hqnext")&&p.full.includes("simpa only [nextWidth,if_pos hrng] using hrnext"));
 add("same actual canonical positive clocks",p.full.includes("actual_positive_clock k W d hcanon hW")&&p.full.includes("actual_positive_clock (k-1) W p hp hW")&&p.full.includes("actual_positive_clock ((k-1)-1) W q hq hW"));
 add("full joins transport all lower bounds",p.full.includes("rw [hjoin 3 (by omega)]")&&p.full.includes("rw [hqjoin 3 (by omega)]")&&p.full.includes("rw [hrjoin 3 (by omega)]"));
 add("all three paired histories retained",p.full.includes("hp3,hplow,hphigh,hpcell")&&p.full.includes("hq3,hqlow,hqhigh,hqcell")&&p.full.includes("hr3,hrlow,hrhigh,hrcell"));
 add("terminal bound uses SAME actual r",p.full.includes("ZeroArmIncomingObstructions.actual196_one_six_twelve_fourth_le_seventeen\n    (((k-1)-1)-1) W r hr hW hr0 hr1 hr2"));
 add("existing actual bound imported once",S.split("ZeroArmIncomingObstructions.actual196_one_six_twelve_fourth_le_seventeen").length===2);
 const E=fourthBoundEvidence();
 add("complete isolated scalar evidence",same(E,I.scalar_evidence)&&E.failures.length===0);
 add("all three thresholds retain their exact minima",same(E.cases.map(c=>c.minimum_source),[14,17,18]));
 add("all sixteen qualifying paired-cell states",same(E.cases.map(c=>c.retained_cells.length),[10,4,2]));
 add("known wrap cells retained before inequalities",E.cases[0].all_fourth_cells.some(r=>same(r,[9,0,1,1]))&&E.cases[1].all_fourth_cells.some(r=>same(r,[9,9,0,1]))&&E.cases[1].all_fourth_cells.some(r=>same(r,[14,9,1,1])));
 add("native and global qualifications explicit",I.native_acceptance===false&&API.native_acceptance===false&&I.scope.full_B_exclusion===false&&I.scope.orbit_occurrence_not_asserted===true);
 return {schema:"p196-author-source-checks-v1",checks_passed:C.filter(c=>c.pass).length,checks_failed:C.filter(c=>!c.pass).length,checks:C,native_acceptance:false,lean_execution:false,new_graph_census_executions:0};
}
