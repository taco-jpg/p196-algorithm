return function checkGroupTwoSource(input){
 const {U,X}=new Function(input.build_input.helper_code+"return {U,X};")(),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function ck(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);}
 const out=new Function(input.builder)()(input.build_input),ctx=input.build_input.context;
 for(const[k,raw]of Object.entries(out))ck("Complete reconstructed output "+k,raw===input.expected_outputs[k],U.pin(raw));
 for(const[k,p]of Object.entries(input.expected_context_pins))ck("Exact context "+k,same(U.pin(ctx[k]),p),p);
 const gs=out.generic_source,ga=out.generic_audit,as=out.actual_source,aa=out.actual_audit;
 const gn="third_sixth_history_impossible",an="actual196_older_third_seventh_exclusion";
 const gh=X.signature(gs,gn),gah=X.signature(ga,"",true),ah=X.signature(as,an),aah=X.signature(aa,"",true),ph=X.signature(ctx.parent_source,"actual196_older_third_four_nongrowing_history"),pah=X.signature(ctx.parent_audit,"",true);
 ck("Generic full24 exact literal audit",gh.type===gah.type,{arguments:U.args(gh.header,gn),complete_header:gh.header});
 ck("Actual full24 caller unchanged",ah.binders===ph.binders&&aah.binders===pah.binders&&U.args(ah.header,an).length===24);
 ck("Complete current parent source conclusion exact",X.strip(X.project(ah.result,[1]))===X.strip(ph.result));
 ck("Complete current parent literal audit exact",X.strip(X.project(aah.result,[1]))===X.strip(pah.result));
 const oldLast=X.split(ph.result,"∧")[1],newLast=X.split(ah.result,"∧")[1],oldAuditLast=X.split(pah.result,"∧")[1],newAuditLast=X.split(aah.result,"∧")[1];
 const tail="N = T+1 ∧ L = T+5",bad=[1,6,8,5,6,13],pairs=X.parseLiteral(ctx.parent_source,"remainingPairs"),newPairs=X.parseLiteral(as,"survivingPairs");
 ck("Exactly nine correlated rows removed",pairs.length===28&&newPairs.length===19&&same(newPairs,pairs.filter(p=>!same(p[0],bad))));
 ck("All eliminated X satisfy exact last coefficient alternatives",pairs.filter(p=>same(p[0],bad)).every(p=>p[1][5]===18||(p[1][4]===4&&p[1][5]===9)));
 const suffix=" ∧\n                  wordPrefix (columnSum w Q) 6 ≠ [1,6,8,5,6,13] ∧\n                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈\n                    survivingPairs";
 ck("Exact SAME X witness source inverse",newLast.replace(tail+suffix,tail)===oldLast);
 const literal="["+newPairs.map(p=>"("+JSON.stringify(p[0])+","+JSON.stringify(p[1])+")").join(",")+"]";
 ck("Exact SAME X witness full audit inverse",newAuditLast.replace(tail+suffix.replace("survivingPairs",literal),tail)===oldAuditLast);
 ck("New nineteen-pair audit fully expanded",newAuditLast.includes(literal)&&!newAuditLast.includes("survivingPairs"));
 const quads=X.parseLiteral(ctx.W_parent_source,"fiveQuadruples"),q=quads.filter(p=>same(p[3],bad));
 ck("SAME bad W selects unique full quadruple",q.length===1&&same(q[0],[[10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6],bad]));
 ck("Other four quadruple records preserved",quads.length===5&&quads.filter(p=>!same(p[3],bad)).length===4);
 const decl=U.declarations(gs),publicNames=Object.values(decl).filter(d=>d.kind==="theorem"&&!d.private).map(d=>d.name);
 ck("Generic has exactly one full endpoint",same(publicNames,[gn]));
 ck("Generic Foundation only",gs.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
 ck("No unimported wordPrefix in Foundation leaf",!gs.includes("wordPrefix"));
 ck("DecimalZeroGap lexical scopes source and audits",[gs,ga,as,aa].every(s=>s.includes("DecimalZeroGap")));
 ck("No unsafe or unproved proof tokens",[gs,ga,as,aa].every(s=>!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(s.replace(/#print axioms[^\n]*/g,""))));
 const foundation=ctx.foundation;
 for(const token of ["theorem column_equation (q : Nat → Nat) (i : Nat)","theorem back_column_equation (q : Nat → Nat) (L i : Nat)","theorem backCarry_bounded (q : Nat → Nat) (L i : Nat)","theorem output_bounded (q : Nat → Nat) (i : Nat)","theorem folded_emission_overflow (q : Nat → Nat) (L i : Nat)","def Admissible (L : Nat) (q : Nat → Nat)"])ck("Exact Foundation API "+token,foundation.includes(token));
 for(const token of [
 "change output q 5 + 10 * carry q 6 = q 5 + carry q 5 at ef",
 "change output w 6 + 10 * carry w 7 = w 6 + carry w 6 at ew",
 "change output v 6 + 10 * carry v 7 = v 6 + carry v 6 at ev",
 "change output x 4 + 10 * carry x 5 = x 4 + carry x 4 at ef4",
 "change output x 5 + 10 * carry x 6 = x 5 + carry x 5 at ef5",
 "q 5 + backCarry q L 6 at eb","w 6 + backCarry w L 7 at bw",
 "v 6 + backCarry v L 7 at bv","s 6 + backCarry s L 7 at bs",
 "x 5 + backCarry x P 6 at eb5","x 4 + backCarry x P 5 at eb4",
 "have hind : L - 5 = L - 1 - 4 := by omega",
 "have hind : L - 6 = L - 1 - 5 := by omega"
 ])ck("Literal arithmetic/index normalization "+token,gs.includes(token));
 ck("Only analytic Foundation balances used in leaf",!gs.includes("RankTree")&&!gs.includes("prefixPredecessors")&&!gs.includes("decide"));
 ck("Whole parent supplier called once",(as.match(/ActualElevenOlderThirdFourNongrowingHistory\.actual196_older_third_four_nongrowing_history/g)||[]).length===1);
 ck("Generic24 called once",(as.match(/FourNongrowingThirdSeventhObstruction\.third_sixth_history_impossible/g)||[]).length===1);
 ck("SAME selected witness unchanged",as.includes("hQT, hClocks, hNT, hLT, hForbidden, hSurvives hForbidden"));
 ck("No new canonical witness creation",!as.includes("canonical_exists"));
 ck("Widths transported from SAME current records",as.includes("have hRQ : R = Q := hWRecord.2.1.symm")&&as.includes("have hPN := hNongrowing.2.2"));
 ck("Original growing-family branch retained",oldLast.includes("columnSum m N 1 = 2")&&X.project(ah.result,[1]).includes("columnSum m N 1 = 2"));
 ck("Both F5 branches retained",X.project(ah.result,[1]).includes("columnSum f U 5 = 6")&&X.project(ah.result,[1]).includes("columnSum f U 5 = 15"));
 ck("No new M-back6 assertion",!suffix.includes("backCarry (columnSum m N) N 6"));
 const math=new Function(input.math_program)()();
 ck("Exact bounded arithmetic source reproduced",same(math,input.expected_math));
 ck("Fifteen complete necessary NG states",math.nongrowing_states.length===15&&same(math.nongrowing_W6_values,[0,1])&&math.maximum_nongrowing_W6===1);
 ck("190 exact growing states and incompatible lower bound",math.growing_states.length===190&&math.minimum_growing_W6===8&&math.minimum_four_nine_W6===9&&math.intersection===0);
 for(let k=0;k<math.nongrowing_states.length;k++){const r=math.nongrowing_states[k];ck("NG equation row "+k,r.v+10*r.low7[0]===2*r.w+1+r.back7[0]&&r.s+10*r.low7[1]===2*r.v+r.back7[1]&&r.w<=1&&r.v<=4&&r.s+r.back7[2]<=9,r);}
 for(let k=0;k<math.growing_states.length;k++){const r=math.growing_states[k];ck("Growing equation row "+k,r.w5===13&&r.w6>=8&&(r.kind!=="four_nine"||r.w6>=9),r);}
 function carry(w){const c=[0];for(const a of w)c.push(Math.floor((a+c.at(-1))/10));return c;}
 for(const[name,w,low5,low6]of [["W",bad,0,1],["V",[2,12,16,10,13,6],1,0],["S",[5,5,14,2,7,13],0,1]]){const c=carry(w);ck("Exact "+name+" low carries",c[5]===low5&&c[6]===low6,{word:w,carries:c});}
 function exbody(expr){const s=X.strip(expr);if(!s.startsWith("∃"))throw Error("Existential");let st=[];for(let p=1;p<s.length;p++){const c=s[p];if("([{".includes(c))st.push(c);else if(")]}".includes(c))st.pop();if(c===","&&!st.length)return s.slice(p+1).trim();}throw Error("Existential comma");}
 let t=oldLast;for(let k=0;k<3;k++)t=X.split(t,"→")[1];const jb=exbody(X.project(t,[2,2])),mb=exbody(X.project(jb,[2])),sb=exbody(X.project(mb,[2,2,2,2,2])),vb=exbody(X.project(sb,[2])),wb=exbody(X.project(vb,[2]));
 const records={hM:X.project(mb,[1]),hSRecord:X.project(sb,[1]),hVRecord:X.project(vb,[1]),hWRecord:X.project(wb,[1])};
 for(const p of input.build_input.actual_projections)ck("Exact retained projection "+p.record+"."+p.path.join("."),X.project(records[p.record],p.path)===p.type,p);
 return{schema:"p196-third-seventh-obstruction-author-review-v1",status:"AUTHOR_SOURCE_DATA_PASS_NOT_PEER_OR_NATIVE",passed:checks.length,failed:0,findings_count:20,checks,outputs:Object.fromEntries(Object.entries(out).map(([k,v])=>[k,U.pin(v)])),source_scope:{modules:2,full_endpoints:2,arguments:[24,24],actual28_to19:true,group2_nine_paths_excluded:true,other19_unresolved:true,F5:[6,15],M_back6:"UNASSIGNED",current_parent_source_only:true,fixed15_unchanged:true},mathematical_statement:"Actual column6 gives W6<=1, while either retained growing X5 pattern gives W6>=8.",complete_local_equations:math,projection_evidence:input.build_input.actual_projections,qualification:["No Lean elaboration, kernel or native execution occurred.","The table is a supplemental complete bounded arithmetic check; neither Lean proof consumes it.","Current parent packet2c693 remains a source-only dependency. No actual196 existence/exclusion admission follows from this author artifact.","The old711 DATA is preserved separately and is not imported or consumed by this new proof."],host:0,native:0,provider_original:0,refs:0};
};