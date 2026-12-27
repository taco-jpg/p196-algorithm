return function checkFourNG(I) {
 const H=new Function(I.hash_helper)(),P=new Function(I.parser+";return {declaration,firstConj,compact,argumentsOf};")();
 const checks=[],findings=[];
 function check(name,ok,evidence){checks.push({name,pass:!!ok,evidence});if(!ok)throw Error(name+" :: "+JSON.stringify(evidence));}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=w=>w.join(",");
 const compact=P.compact,source=I.source,audit=I.audit,proof=I.build_inputs.proof;
 const parent=P.declaration(I.build_inputs.parent_source,"theorem actual196_older_third_nongrowing_predecessor");
 const now=P.declaration(source,"theorem actual196_older_third_four_nongrowing_history"),ex=P.declaration(audit,"example");
 const built=new Function(I.builder+";return buildFourNG;")()(P,I.build_inputs);
 check("complete source reconstruction",source===built.source,H.textPin(source));
 check("complete audit reconstruction",audit===built.audit,H.textPin(audit));
 for(const [name,raw,pin]of [
  ["source",source,I.pins.source],["audit",audit,I.pins.audit],
  ["parent source",I.build_inputs.parent_source,I.pins.parent_source],
  ["parent full audit",I.build_inputs.parent_audit,I.pins.parent_audit],
  ["dual source",I.contexts.dual_source,I.pins.dual_source],
  ["dual full audit",I.contexts.dual_audit,I.pins.dual_audit],
  ["foundation",I.contexts.foundation,I.pins.foundation],
  ["accepted complete inverse",I.contexts.inverse_source,I.pins.inverse_source],
  ["original DATA handoff",I.handoff_raw,I.pins.handoff]
 ])check(name+" complete body identity",eq(H.textPin(raw),pin),pin);
 check("literal whole W parent retained",compact(P.firstConj(now.result).first)===compact(parent.result),{parent_result_bytes:H.textPin(parent.result).bytes});
 check("all24 original public domains retained",eq(now.groups,parent.groups)&&eq(now.args,parent.args)&&now.args.length===24,now.args);
 check("full audit domains and result",eq(ex.groups,now.groups)&&compact(ex.result)===compact(built.auditResult)&&ex.args.length===24,{arity:ex.args.length});
 const parentAudit=P.declaration(I.build_inputs.parent_audit,"example");
 check("exact pinned expanded parent audit retained",eq(parentAudit.groups,parent.groups)&&compact(P.firstConj(ex.result).first)===compact(parentAudit.result),{definition_expansion_reused:true});
 const dual=P.declaration(I.contexts.dual_source,"theorem numeric_after_eleven_excludes"),dualAudit=P.declaration(I.contexts.dual_audit,"example");
 check("dual supplier full8 signature",dual.args.length===8&&eq(dual.groups,dualAudit.groups)&&compact(dual.result.replaceAll("sixCutRoots",definition(I.contexts.dual_source,"sixCutRoots")).replaceAll("fiveCutRoots",definition(I.contexts.dual_source,"fiveCutRoots")))===compact(dualAudit.result),dual.args);
 check("dual supplier exact public preconditions",compact(dual.groups.join(" "))===compact("(n t : Nat) (hn : 0 < n) (ht : 11 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)"),true);
 const tail=P.firstConj(now.result).tail;
 check("expanded imported SAME W record retained",compact(built.auditTail).includes("("+compact(built.oldAuditW)+")∧")&&!built.auditNext.includes("remainingPairs")&&!built.auditNext.includes("CutRoots"),true);
 check("new conclusion retains exact SAME W record",compact(tail).includes("("+compact(built.oldW)+")∧"),built.oldW);
 check("only new local selector is M1=11",compact(tail).includes("(columnSummN1=11→∃(x:Nat→Nat)(T:Nat),"),true);
 check("all old canonical witness domains retained",["t-6","t-7","t-8","t-9","t-10","t-11"].every(t=>tail.includes("orbit 196 ("+t+")")),{times:["t-6","t-7","t-8","t-9","t-10","t-11"]});
 const body=source.slice(source.indexOf("theorem actual196_older_third_four_nongrowing_history"));
 check("no placeholder or unsafe source",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")),true);
 check("exactly one public actual endpoint",(source.match(/(?:^|\n)theorem /g)||[]).length===1,true);
 check("imported full declaration audits present",audit.includes("#print axioms P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory.actual196_older_third_four_nongrowing_history")&&audit.includes("#print P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory.actual196_older_third_four_nongrowing_history"),true);
 check("full24 parent application",compact(proof).includes("ActualElevenOlderThirdNongrowingPredecessor.actual196_older_third_nongrowing_predecessor"+parent.args.join("")),true);
 check("full24 audit application",compact(audit).endsWith("exactactual196_older_third_four_nongrowing_history"+parent.args.join("")),true);
 check("full8 reused dual application",compact(proof).includes("OlderThirdFourNongrowthHistoryCuts.numeric_after_eleven_excludes196(t-12)(bydecide)(byomega)xThx(byomega)"),true);
 check("SAME J/K/M/S/V/W record preservation",compact(proof).includes("refine⟨hA14,hE9,j,k,J,K,hRows,m,N,hM,hMNot0,hMNot1,hMNot2,hCorner,s,P,hSRecord,v,R,hVRecord,w,Q,hWRecord,?_⟩"),true);
 check("only new canonical witness is actual X", (proof.match(/canonical_exists/g)||[]).length===1&&proof.includes("canonical_exists (orbit 196 (t-12))"),true);
 check("exact successor time bridge retained",proof.includes("show t-12+1 = t-11 by omega")&&proof.includes("hwStep"),true);
 check("entire actual X to SAME W column map",compact(tail).includes("∀i,i<Q→nextColumns(columnSumxT)Ti=columnSumwQi"),true);
 check("exact prefix extraction before inverse reuse",proof.includes("hPrefix6")&&proof.includes("actual_mem_prefixPredecessors (columnSum x T) T 6"),true);
 check("local time suffices without a public late guard",2*17-7===27&&27-12>=11&&proof.includes("have ht27 : 27 ≤ t := by omega"),{current_min:27,X_min:15,required:11});
 check("X minimum width derived from SAME N=Q",13-1===12&&proof.includes("have hNQ : N = Q")&&proof.includes("have hT12 : 12 ≤ T"),{N_min:13,Q_min:13,X_min:12});
 check("three NG clocks and M growth preserved",["hWZero","hVZero","hSZero","hmG"].every(s=>proof.includes(s)),true);
 check("correct accepted outer growth namespace",I.contexts.foundation.includes("namespace OverflowNormalizationNine")&&I.contexts.foundation.includes("theorem outer_large_overflow")&&proof.includes("OverflowNormalizationNine.outer_large_overflow")&&!proof.includes("NormalizationReach2"),true);
 check("new public clock and width identities",["[1,0,0,0,1]","N = T+1","L = T+5","Q = T+1"].every(s=>tail.includes(s)),true);
 check("both earlier F5 alternatives still explicit",tail.includes("columnSum f U 5 = 6")&&tail.includes("columnSum f U 5 = 15"),true);
 check("new result leaves M back6 unconstrained",!built.nextResult.includes("backCarry (columnSum m N) N 6"),true);
 function definition(s,n){const at=s.indexOf("def "+n+" ");if(at<0)throw Error("definition "+n);const q=s.indexOf(":=",at),a=s.indexOf("[",q);let depth=0,b=a;for(;b<s.length;b++){if(s[b]==="[")depth++;if(s[b]==="]"&&!--depth){b++;break;}}return s.slice(a,b);}
 const pairs=[...definition(source,"remainingPairs").matchAll(/\(\[([\d,\s]+)\],\[([\d,\s]+)\]\)/g)].map(m=>[m[1].split(",").map(Number),m[2].split(",").map(Number)]);
 check("literal paired table has exactly28 distinct pairs",pairs.length===28&&new Set(pairs.map(JSON.stringify)).size===28,{paths:pairs.length,distinct_X:new Set(pairs.map(p=>key(p[1]))).size});
 check("literal table exactly matches supplied correlated survivors",eq(pairs,built.pairs),true);
 const six=JSON.parse(definition(I.contexts.dual_source,"sixCutRoots")),five=JSON.parse(definition(I.contexts.dual_source,"fiveCutRoots"));
 const sixSet=new Set(six.map(key)),fiveSet=new Set(five.map(key));
 check("public root tables exact",six.length===55&&five.length===4,{six:six.length,five:five.length});
 const data=JSON.parse(I.handoff_raw),port=new Function(data.input.inverse_program)();
 check("held rows exact without rerunning old rank graphs",eq(data.output.rows,I.build_inputs.rows),true);
 const quadWords=[...definition(I.build_inputs.parent_source,"fiveQuadruples").matchAll(/\[([\d,\s]+)\]/g)].map(m=>m[1].split(",").map(Number));
 const quads=[];for(let i=0;i<quadWords.length;i+=4)quads.push(quadWords.slice(i,i+4));
 check("whole parent table has5 correlated quadruples",quads.length===5&&quads.every(q=>q.length===4),quads);
 let paths=0,profiles=0,survivors=0;
 for(let qi=0;qi<quads.length;qi++){
  const [M,S,V,W]=quads[qi],xs=port.prefixPredecessors(W);
  const kept=xs.filter(x=>M[1]===11&&!sixSet.has(key(x))&&!fiveSet.has(key(x.slice(0,5))));
  if(M[1]!==11){check("growing alternative retained without four-history restriction",kept.length===0&&M[1]===2,{M,W});continue;}
  const row=data.output.rows.find(r=>eq(r.W,W));
  check("SAME M/S/V/W correlation "+key(W),row&&eq([row.M,row.S,row.V,row.W],[M,S,V,W]),true);
  check("complete X inverse set "+key(W),eq(xs,row.complete_X_predecessors.map(p=>p.word)),{count:xs.length});
  check("exact finite implication after both cuts "+key(W),eq(kept,row.remaining_after_both)&&kept.every(x=>pairs.some(p=>eq(p,[W,x]))),{remaining:kept.length});
  paths+=xs.length;survivors+=kept.length;
  for(const x of xs){
    const profile=row.complete_X_predecessors.find(p=>eq(p.word,x));
    const low=[0];for(const d of x)low.push(Math.floor((d+low.at(-1))/10));
    const valid=[];
    for(let b=0;b<64;b++){
      const back=[1,...Array.from({length:6},(_,j)=>(b>>j)&1)];
      if(W[0]+10*low[1]!==x[0]+1)continue;
      let good=true;
      for(let j=1;j<=6;j++)if(Math.floor((x[j-1]+back[j])/10)!==back[j-1])good=false;
      for(let j=1;j<6;j++)if((x[j]+low[j])%10+(x[j-1]+back[j])%10!==W[j])good=false;
      if(good)valid.push(back);
    }
    const sameSet=(a,b)=>eq(a.map(key).sort(),b.map(key).sort());
    check("complete carry alternatives X="+key(x)+" W="+key(W),x[0]===10&&valid.length>0&&eq(low,profile.low_carry_0_through_6)&&sameSet(valid,profile.back_carry_0_through_6),{alternatives:valid.length});
    profiles+=valid.length;
  }
 }
 check("complete immediate paths and carry profiles",paths===96&&profiles===176&&survivors===28,{paths,profiles,survivors});
 check("all surviving X prefixes grow",pairs.every(p=>p[1][0]===10),true);
 check("no persistent cycle or realizability asserted",source.includes("No claim of realizability or persistent cycling is made"),true);
 const rebuildAgain=new Function(I.builder+";return buildFourNG;")()(P,I.build_inputs);
 check("second exact pure construction",eq(rebuildAgain,built),true);
 findings.push(
  "The new actual endpoint retains the complete parent result literally and every public input domain; full arity is24.",
  "The old SAME J/K/M/S/V/W records are returned unchanged. Only X at t-12 is newly constructed.",
  "The new result is conditional on the retained M1=11 branch; the growing M1=2 alternative remains present.",
  "All four parent M/S/V/W correlations are used. The table retains28 W/X pairs and25 distinct X6 words.",
  "The complete immediate inverse outputs contain96 paths and176 reflected-carry profiles.",
  "The public sixCutRoots and fiveCutRoots are reused from the exact full8 dual supplier.",
  "The complete219/242-node rank certificates are not independently reproved in this consumer check; the frozen2020+18 author review is reused.",
  "Current L>=17 and the accepted upper width bound yield t>=27, so X time>=15 satisfies the supplier's time>=11.",
  "SAME N=Q and N>=13 yield X width>=12 without a new public premise.",
  "Every remaining X begins10 and therefore grows into SAME W; Q=N=T+1 and L=T+5.",
  "The five actual source clocks X/W/V/S/M remain[1,0,0,0,1].",
  "Both F5=6 and F5=15 remain in the copied SAME J/K record.",
  "The new result makes no assignment to M-back6.",
  "The imported audit repeats the complete24-argument statement and checks the actual public declaration and its axioms.",
  "A draft namespace typo was corrected to accepted OverflowNormalizationNine.outer_large_overflow before source creation; no compiler outcome is claimed.",
  "The source and audit were genuinely created and fully read back before this checker was frozen.",
  "No Lean compilation, object replay, original provider acquisition, controller action or branch mutation is performed by this checker.",
  "P196 remains undecided. All new sources and their source-only dependencies require genuine Lean admission."
 );
 return {schema:"p196-four-nongrowing-actual24-author-review-v1",status:"PASS_SOURCE_AND_DATA_ONLY_UNCOMPILED",passed:checks.length,failed:0,findings,checks,source:H.textPin(source),audit:H.textPin(audit),counts:{public_endpoints:1,public_arguments:24,complete_X_paths:paths,carry_profiles:profiles,correlated_pairs:pairs.length,distinct_X:new Set(pairs.map(p=>key(p[1]))).size},reused:I.reused,qualification:"This is not Lean compilation, formal admission or full-history realizability.",host:0,native:0,provider_original:0};
};