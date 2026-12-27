return function independentGroupTwo(I){
 const H=new Function(I.hash_helper)(),P=new Function(I.parser+";return {compact,declaration,firstConj};")(),checks=[],findings=[];
 function ok(label,c,e){checks.push({label,pass:!!c,...(e===undefined?{}:{evidence:e})});if(!c)throw Error("FAIL "+label);}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),note=x=>findings.push(x);
 function table(s,n){let a=s.indexOf("def "+n+" ");if(a<0)throw Error(n);a=s.indexOf(":=",a)+2;while(/\s/.test(s[a]))a++;let d=0,b=a;do{if(s[b]==="[")d++;if(s[b]==="]")d--;b++;}while(d);return JSON.parse(s.slice(a,b).replace(/\(/g,"[").replace(/\)/g,"]"));}
 function carr(w,k){let c=0;for(let j=0;j<k;j++)c=Math.floor((w[j]+c)/10);return c;}
 for(const[k,s]of Object.entries(I.contexts)){const p=H.textPin(s);ok("whole context "+k,["bytes","sha256","git_blob"].every(x=>p[x]===I.pins[k][x]),p);}
 const C=I.contexts,G=P.declaration(C.generic_source,"theorem third_sixth_history_impossible"),GA=P.declaration(C.generic_audit,"example"),A=P.declaration(C.actual_source,"theorem actual196_older_third_seventh_exclusion"),AA=P.declaration(C.actual_audit,"example"),Par=P.declaration(C.parent_source,"theorem actual196_older_third_four_nongrowing_history"),ParA=P.declaration(C.parent_audit,"example");
 ok("generic full24 literal audit",G.args.length===24&&eq(G.groups,GA.groups)&&G.result===GA.result&&G.result==="False");
 ok("actual full24 original domain",A.args.length===24&&eq(A.groups,Par.groups)&&eq(AA.groups,ParA.groups));
 const ac=P.firstConj(A.result),aac=P.firstConj(AA.result),pc=P.firstConj(Par.result),pac=P.firstConj(ParA.result);
 ok("whole source parent",ac.first===Par.result);ok("whole expanded audit parent",aac.first===ParA.result);
 note("Both public contracts are full24; the entire current source parent and expanded imported audit are retained.");
 const all=table(C.parent_source,"remainingPairs"),keep=table(C.actual_source,"survivingPairs"),bad=[1,6,8,5,6,13],removed=all.filter(p=>eq(p[0],bad)),expected=all.filter(p=>!eq(p[0],bad));
 ok("exact literal19 survivors",all.length===28&&removed.length===9&&keep.length===19&&eq(keep,expected));ok("19 distinct X words",new Set(keep.map(p=>JSON.stringify(p[1]))).size===19);
 const addition="∧wordPrefix(columnSumwQ)6≠[1,6,8,5,6,13]∧(wordPrefix(columnSumwQ)6,wordPrefix(columnSumxT)6)∈survivingPairs",needle="N=T+1∧L=T+5";
 ok("one local source record extension",P.compact(pc.tail).split(needle).length===2&&P.compact(ac.tail)===P.compact(pc.tail).replace(needle,needle+addition));
 const lit="["+keep.map(([w,x])=>"("+JSON.stringify(w)+","+JSON.stringify(x)+")").join(",")+"]";
 ok("one expanded audit record extension",P.compact(pac.tail).split(needle).length===2&&P.compact(aac.tail)===P.compact(pac.tail).replace(needle,needle+addition.replace("survivingPairs",lit)));
 note("Only the existing SAME-X guarded record gains the W exclusion and literal19-pair membership.");
 const target=table(C.w_source,"fiveQuadruples").filter(p=>eq(p[3],bad));
 ok("unique M/S/V/W group",target.length===1&&eq(target[0],[[10,11,8,5,15,6],[5,5,14,2,7,13],[2,12,16,10,13,6],bad]));
 for(const[i,p]of removed.entries())ok("removed X disjunction "+i,p[1][5]===18||(p[1][4]===4&&p[1][5]===9),p);
 for(const[i,p]of keep.entries())ok("surviving pair "+i,all.some(x=>eq(x,p))&&!eq(p[0],bad));
 note("All9 removed X words satisfy the exact generic growing disjunction; the remaining three groups are not excluded.");
 const [M,S,V,W]=target[0];ok("low5 profiles",carr(W,5)===0&&carr(V,5)===1&&carr(S,5)===0&&W[5]===13&&V[5]===6&&S[5]===13&&M[5]===6);
 const cutRows=[];for(const[q,c,next]of[[13,0,6],[6,1,13]]){const rows=[];for(let b=0;b<=1;b++){const low=(q+c)%10,cl=Math.floor((q+c)/10),back=(q+b)%10,cb=Math.floor((q+b)/10);if(low+back===next)rows.push({q,c,next,b,cl,cb,low,back});}ok("cut5 unique "+q,rows.length===1&&rows[0].b===0&&rows[0].cl===(q===13?1:0),rows);cutRows.push(...rows);}
 note("Column5 forces W low6=1/back6=0, V low6=0/back6=0, and S back6=0.");
 const ng=[];for(let w=0;w<=18;w++)for(let v=0;v<=18;v++)for(let s=0;s<=18;s++)for(let wb=0;wb<=1;wb++)for(let vb=0;vb<=1;vb++)for(let sb=0;sb<=1;sb++){
  if(w+wb>9||v+vb>9||s+sb>9||v!==(w+1)%10+w+wb||s!==v%10+v+vb)continue;
  ng.push({w,v,s,low7:[Math.floor((w+1)/10),Math.floor(v/10),Math.floor((s+1)/10)],back7:[wb,vb,sb]});
 }
 const sort=x=>x.map(y=>JSON.stringify(y)).sort();
 ok("complete independent NG local states",ng.length===15&&eq(sort(ng),sort(I.author_local.nongrowing_states)));
 for(const[i,r]of ng.entries())ok("NG upper bound "+i,r.w<=1,r);
 note("Independent joint enumeration of three bounded columns and reflected carry7 values finds exactly15 states, each W6<=1.");
 const grow=[];for(const kind of["eighteen","four_nine"])for(let x4=0;x4<=18;x4++)for(let x6=0;x6<=18;x6++)for(let l4=0;l4<=1;l4++)for(let b5=0;b5<=1;b5++)for(let b6=0;b6<=1;b6++)for(let b7=0;b7<=1;b7++){
  const x5=kind==="eighteen"?18:9;if(kind==="four_nine"&&x4!==4)continue;
  const l5=Math.floor((x4+l4)/10),l6=Math.floor((x5+l5)/10),back5=x5+b6-10*b5,back4=(x4+b5)%10;
  if(back5<0||back5>9||Math.floor((x6+b7)/10)!==b6)continue;
  const w5=(x5+l5)%10+back4;if(w5!==13)continue;
  grow.push({kind,x4,x5,x6,low:[l4,l5,l6,Math.floor((x6+l6)/10)],back:[Math.floor((x4+b5)/10),b5,b6,b7],w5,w6:(x6+l6)%10+back5});
 }
 ok("complete independent growing states",grow.length===190&&eq(sort(grow),sort(I.author_local.growing_states)));
 for(const[i,r]of grow.entries())ok("growing lower bound "+i,r.w6>=(r.kind==="four_nine"?9:8),r);
 ok("disjoint exact ranges",ng.every(n=>grow.every(g=>n.w!==g.w6)));
 note("Independent growing equations yield190 local states with minimumW6=8, or9 in the X4=4/X5=9 branch.");
 note("The Lean argument consumes exact Foundation identities and omega; enumerated tables are supplemental diagnostics.");
 const g=P.compact(C.generic_source),a=P.compact(C.actual_source);
 for(const name of["column_equation","back_column_equation","output_bounded","backCarry_bounded","carry_bounded","folded_emission_overflow"])ok("Foundation API "+name,C.foundation.includes("theorem "+name));
 for(const n of[4,5,6])ok("explicit equation index "+n,new RegExp("change\\s+(?:output|backOutput)[\\s\\S]*?\\b"+n+"\\b").test(C.generic_source));
 ok("growing5 mirror4",g.includes("L-5=L-1-4")&&g.includes("folded_emission_overflowqL5"));ok("growing6 mirror5",g.includes("L-6=L-1-5")&&g.includes("folded_emission_overflowqL6"));
 ok("all reflected-output bounds",["changebackOutputwL6≤9atow","changebackOutputvL6≤9atov","changebackOutputsL6≤9atos"].every(s=>g.includes(s)));
 note("Fixed numeral equations and the growing mirror offsets are explicitly normalized before arithmetic.");
 for(const t of["hroom:6<P","hwidth:Q=P+1","hxg:carryxP=1","hwng:carrywQ=0","hvng:carryvQ=0","hsng:carrysQ=0","hsm5:nextColumnssQ5=6"])ok("generic premise "+t,P.compact(G.groups.join("")).includes(t));
 ok("all generic obligations supplied",a.includes("TQhxAdmhwAdmhvAdmQhsAdmQ(byomega)hQT")&&a.includes("(funihi=>hXWi(byomega))hWVhVShSM5"));
 ok("same-X record exact",a.includes("exact⟨x,T,hx,hT12,hXW,hPred,hSix,hFive,hPairs,hXGrow,hQT,hClocks,hNT,hLT,hForbidden,hSurviveshForbidden⟩"));
 ok("whole current parent constructor",a.includes("refine⟨hCurrent,?_⟩"));
 ok("same original24 call",a.includes("actual196_older_third_four_nongrowing_history"+P.compact(Par.args.join(" "))));
 note("All width, admissibility, clock and full-column-map premises come from the original SAME actual records.");
 const rebuilt=new Function(I.author_builder)()(I.author_inputs.build_input);
 for(const k of["generic_source","generic_audit","actual_source","actual_audit"])ok("whole generated "+k,rebuilt[k]===C[k]);
 ok("whole generated metadata",rebuilt.metadata===I.author_inputs.expected_outputs.metadata);
 note("All5 complete generated source/audit/metadata bodies reproduce byte-for-byte.");
 for(const[k,s]of[["generic",C.generic_source],["actual",C.actual_source]])ok("no unchecked proof "+k,!/\b(?:sorry|admit|native_decide|axiom)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
 ok("both F5 alternatives",A.result.includes("columnSum f U 5 = 6")&&A.result.includes("columnSum f U 5 = 15"));
 ok("M back6 unassigned",!/\bbackCarry\s+\(columnSum m N\)\s+N\s+6\s*=\s*[01]/.test(A.result));
 ok("separate width18 and Y proof absent",!C.actual_source.includes("WidthEighteen")&&!C.actual_source.includes("Y711"));
 note("Both F5 choices and free M-back6 remain; the independent width17 center proof and Y711 are not dependencies.");
 note("Existing NG875+17 and W1048+19 source reviews are reused without certificate reruns.");
 note("Native compilation, same-object replay and literal full-type/axiom admission remain pending.");
 note("This conditional group exclusion does not settle P196.");
 return{schema:"p196-group2-independent-review-v1",status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING",passed:checks.length,findings,checks,source_pins:I.pins,contracts:{generic:G,generic_audit:GA,actual:A,actual_audit:AA},removed_pairs:removed,surviving_pairs:keep,local_equations:{cut5:cutRows,nongrowing:ng,growing:grow,maximum_NG_W6:1,minimum_growing_W6:8,intersection:0},reused:I.reused,qualification:{source_changed:false,audit_changed:false,native:0,host:0,provider_original:0,ref:0,accepted:false,fixed15_unchanged:true,P196:"UNDECIDED"}};
};