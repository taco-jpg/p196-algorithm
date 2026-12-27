"use strict";
function review(input){
 const B=input.build_input,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return {decl,compact};")(),C=P.compact;
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function check(id,ok,evidence){checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);}
 function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const e=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(e<0?s.slice(p):s.slice(p,p+1+e)).trim();}
 function balanced(s){const st=[],mp={")":"(","]":"[","}":"{"};for(const c of s){if("([{".includes(c))st.push(c);if(")]}".includes(c)&&st.pop()!==mp[c])return false;}return st.length===0;}
 for(const[k,x]of Object.entries(input.files))check("output-pin-"+k,same(pin(x.raw),x.pin),x.pin);
 for(const[k,x]of Object.entries(B.dependencies))check("input-pin-"+k,same(pin(x.raw),x.pin),x.pin);
 check("statement-pin",same(pin(B.statement.raw),B.statement.pin),B.statement.pin);
 check("argument-pin",same(pin(B.analytic_argument.raw),B.analytic_argument.pin),B.analytic_argument.pin);
 check("root-data-input-pin",same(pin(B.root_data.input_body.raw),B.root_data.input_body.pin),B.root_data.input_body.pin);
 check("two-builds",input.custody.two_builds_exact===true,input.custody);
 check("saved-before-build",input.custody.builder.whole_readback&&input.custody.builder.saved_before_execution&&input.custody.input.whole_readback&&input.custody.input.saved_before_execution,input.custody);
 const S=input.files.source.raw,A=input.files.audit.raw,E=JSON.parse(input.files.endpoints.raw),L=JSON.parse(input.files.ledger.raw),F=B.dependencies.Foundation.raw;
 const marker="theorem high_matched_adjacent_following_restrictions",d=P.decl(S,marker),old=P.decl(B.dependencies.old14_source.raw,"theorem high_exit_older_following_bounds"),fq=B.module+".high_matched_adjacent_following_restrictions";
 check("literal-original27-header",d.header===B.header&&B.statement.raw.trimEnd().endsWith(B.header),pin(d.header));
 check("full27-count",d.names.length===27,d.names);
 check("exact-input-list",same(d.names,["m","k","j","c","b","f","N","hm","hk","hj","hc","hb","hRoom","hMGrow","hKNG","hJNG","hCNG","hBNG","hMK","hKJ","hJC","hCB","hBF","hLow","hBack","hMatched","hExit"]),d.names);
 check("whole-proof-retained",d.body.trim()===B.proof.trim(),pin(d.body.trim()));
 check("balanced-fulltype",balanced(d.header),d.header);
 check("full-audit",A.includes(d.header.replace(marker,"example")+" := by\n  exact "+fq+" "+d.names.join(" ")+"\n\n#print axioms "+fq),A);
 check("metadata-fulltype",E.arguments.length===1&&E.arguments[0]===27&&E.complete_type==="∀ "+d.domain+", "+d.result&&same(E.source,pin(S))&&same(E.audit,pin(A)),E);
 check("exact-imports",same([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GroupThreeHighOlderFollowing"]),"No other dependency imported.");
 check("unchanged-resource-options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>S.includes(x)&&B.dependencies.old14_source.raw.includes(x)),"Same source options; no resource widening.");
 check("no-unproved-features",!/\b(sorry|admit|native_decide|by_contra|unsafe)\b|^axiom /m.test(S),"Ordinary proof only; native not executed.");
 for(const n of B.helper_names){
  const b=block(S,"private theorem "+n);
  check("literal-helper-"+n,b===block(B.dependencies.helper_donor.raw,"private theorem "+n)&&b===B.helpers[n].trim(),pin(b));
 }
 for(const api of ["carry_bounded","folded_carry_transition","next_column_overflow_interior","next_column_no_overflow","column_equation","output_bounded"])
  check("Foundation-public-"+api,new RegExp("(?:theorem|lemma) "+api+"\\b").test(F),api);
 check("old14-full-domain",old.names.length===14,old.names);
 check("old14-native-status",B.old14_peer.source_status==="SOURCE_REVIEWED_NATIVE_PENDING"&&B.old14_peer.rerun===false,B.old14_peer);
 const p=C(d.body),facts=[
 ["literal-old14-call","GroupThreeHighOlderFollowing.high_exit_older_following_bounds c b f (N+1) hc hb (by omega) hCNG hBNG (hCB 8 (by omega)) (hBF 8 (by omega)) hCLow8 hBLow8 hExit"],
 ["F16-exact-application","exact hOld.1 (Or.inr hSixteen)"],
 ["M-low8","have hMLow8 : carry m 8=backCarry m N 7"],
 ["M8-map","rw [hMK 8 (by omega)] at hM8Eq"],
 ["M9-map","rw [hMK 9 (by omega)] at hM9Eq"],
 ["M8-column-normalized","output m 8+10*carry m 9=m 8+carry m 8"],
 ["M9-column-normalized","output m 9+10*carry m 10=m 9+carry m 9"],
 ["matched-output","have hK8Out : k 8+backCarry m N 7=output m 8+3+backCarry m N 8"],
 ["K8-upper","have hK8Upper : k 8+backCarry m N 7≤13"],
 ["K8-lower","have hK8Lower : 9≤k 8"],
 ["J8-cases","have hJ8Cases : j 8=9 ∨ j 8≤7"],
 ["C8-lower","have hC8Lower : 1≤c 8"],
 ["C8-upper","have hC8Upper : c 8≤16"],
 ["ten-next-lower","have hK9LowerTen : k 8=10 → 6≤k 9"],
 ["ten-wraps","(m 8=7 ∧ backCarry m N 8=0) ∨ (m 8=16 ∧ backCarry m N 8=1)"],
 ["eleven-next-lower","have hK9LowerEleven : k 8=11 → 7≤k 9"],
 ["eleven-wraps","(m 8=8 ∧ backCarry m N 8=0) ∨ (m 8=17 ∧ backCarry m N 8=1)"],
 ["all-four-arms","refine ⟨hK8Upper,hC8Lower,hC8Upper,?_,?_,?_,?_⟩"],
 ["F14-small","have hSmall : f 8≤7"],
 ["F14-K10","have hK8 : k 8=10"],
 ["F14-lower-actual","have hK9Lower : 6≤k 9 := hK9LowerTen hK8"],
 ["C9-eighteen","have hC9 : c 9=18"],
 ["B9-large","have hB9Lower : 16≤b 9"],
 ["F15-small","have hSmall : f 8≤5"],
 ["F15-K11","have hK8 : k 8=11"],
 ["F15-C-split","have hC8Cases : c 8=5 ∨ c 8=6"],
 ["F15-lower-actual","have hK9Lower : 7≤k 9 := hK9LowerEleven hK8"],
 ["F15-J9-split","have hJ9Cases : j 9=9 ∨ 15≤j 9"],
 ["F15-C9-nine","have hC9 : c 9=9"],
 ["F15-B9-eighteen","have hB9 : b 9=18"],
 ["F15-C9-large","have hC9Lower : 10≤c 9"],
 ["F17-nonzero","by_cases hZero : f 8=0"],
 ["F17-C15-16","have hC8Cases : c 8=15 ∨ c 8=16"],
 ["F17-K13","have hK8 : k 8=13"],
 ["F17-M7-zero","have hMBack7 : backCarry m N 7=0"],
 ["F17-M8-nine","have hM8 : m 8=9"],
 ["F17-M9-output","have hK9Output : k 9=output m 9"],
 ["F17-M9-nine","have hM9 : m 9=9"],
 ["F17-J9-zero","have hJ9 : j 9=0"],
 ["F17-C9-small","have hC9Upper : c 9≤1"],
 ["F17-B9-small","have hB9Upper : b 9≤4"],
 ["F17-F1","have hF8 : f 8=1"],
 ["all-positive-fields","exact Or.inr ⟨hF8,hM7,hM8,hM9,hK8,hK9,hJ8,hJ9,hC8,hC9Upper,hB8,hB9Upper⟩"]
 ];
 for(const[id,x]of facts)check("proof-"+id,p.includes(C(x)),x);
 for(const[q,n,map,next]of[["k","K","hKJ","j"],["j","J","hJC","c"],["c","C","hCB","b"],["b","B","hBF","f"]])for(const i of[8,9]){
  check("same-map-"+n+i,p.includes(C("rw ["+map+" "+i+" (by omega)] at h"+n+i+"Eq")),map);
  check("normalized-NG-"+n+i,p.includes(C(next+" "+i+"+10*(carry "+q+" "+(i+1)+"+backCarry "+q+" (N+1) "+i+")=2*"+q+" "+i+"+carry "+q+" "+i+"+backCarry "+q+" (N+1) "+(i+1))),n+i);
 }
 check("all-five-domains",["Admissible N m","Admissible (N+1) k","Admissible (N+1) j","Admissible (N+1) c","Admissible (N+1) b"].every(x=>C(d.domain).includes(C(x))),d.domain);
 check("no-new-guard-or-tail",!/(Canonical|Palindrome|DoubleLowGuard|selected|∀ i, i≥|f 8)/.test(d.domain),d.domain);
 check("room-explicit",C(d.domain).includes(C("(hRoom : 9 < N)")),d.domain);
 check("original-exit-correlation",C(d.domain).includes(C("f 7 = 14 + 2 * backCarry c (N+1) 8 + backCarry b (N+1) 8")),d.domain);
 check("F14-result",C(d.result).includes(C("(f 7 = 14 → 8 ≤ f 8)")),d.result);
 check("F15-result",C(d.result).includes(C("(f 7 = 15 → f 8 = 0 ∨ f 8 = 4 ∨ 6 ≤ f 8)")),d.result);
 check("F16-result",C(d.result).includes(C("(f 7 = 16 → 1 ≤ f 8)")),d.result);
 check("F17-all-ports",C(d.result).includes(C("f 8 = 1 ∧ m 7 = 3 ∧ m 8 = 9 ∧ m 9 = 9 ∧ k 8 = 13 ∧ k 9 = 9 ∧ j 8 = 7 ∧ j 9 = 0 ∧ c 8 = 15 ∧ c 9 ≤ 1 ∧ b 8 = 10 ∧ b 9 ≤ 4")),d.result);
 check("Root-table-not-executed",B.root_data.executed_here===false&&B.root_data.assignments===23104&&B.root_data.records===7968,B.root_data);
 const div=x=>Math.floor(x/10),helperRows=[];
 for(const e of[0,1])for(let m8=0;m8<=18;m8++)for(const mb9 of[0,1]){
  const ml8=e,ml9=div(m8+e),mb8=div(m8+mb9),out8=(m8+e)%10,k8=out8+3+mb8-e;
  if(k8!==10&&k8!==11&&k8!==13)continue;
  const row={e,m8,mb9,mb8,ml9,out8,k8};helperRows.push(row);
  if(k8===10)check("matched-ten-local-"+helperRows.length,(m8===7&&mb8===0)||(m8===16&&mb8===1),row);
  if(k8===11)check("matched-eleven-local-"+helperRows.length,(m8===8&&mb8===0)||(m8===17&&mb8===1),row);
  if(k8===13)check("matched-thirteen-local-"+helperRows.length,e===0&&m8===9&&mb8===1&&mb9===1&&ml9===0,row);
  if(k8===10||k8===11)check("following-lower-local-"+helperRows.length,m8+mb9-10*mb8>=(k8===10?6:7),row);
 }
 check("matched-helper-positive",helperRows.some(x=>x.k8===10)&&helperRows.some(x=>x.k8===11)&&helperRows.some(x=>x.k8===13),helperRows);
 const nineRows=[];
 for(let k9=6;k9<=9;k9++)for(const kb10 of[0,1]){
  if(div(k9+kb10)!==0)continue;
  const j9=2*k9+1+kb10-10*div(k9+1);
  for(const jb10 of[0,1]){
   if(div(j9+jb10)!==0)continue;const row={k9,kb10,j9,jb10};nineRows.push(row);
   check("double-zero-following-nine-"+nineRows.length,k9===9&&kb10===0&&j9===9&&jb10===0,row);
  }
 }
 check("following-nine-positive",nineRows.length===1,nineRows);
 for(let j9=15;j9<=18;j9++)for(const jb10 of[0,1]){
  const c9=2*j9+jb10-20;check("F15-large-J9-C9-"+j9+"-"+jb10,c9>=10,{j9,jb10,c9});
 }
 check("ledger-arity",L.caller_arguments===27&&L.no_added_premise&&L.exact_maps_at.join(",")==="8,9",L);
 const findings=[
 "Author analytic source/API/assembly review only. No Lean compilation, replay, or native audit was performed.",
 "The complete27-input header is byte-identical to Root's frozen statement fragment; all actual rows, widths, clocks and maps remain explicit.",
 "All public conclusions and the imported audit retain the four high-exit arms and every correlated F17 positive field.",
 "The four private helper bodies are literal copies of the frozen donor2907; they call public Foundation APIs only.",
 "Actual matchedM7 and carry recurrences give lowM8=backM7 and K8+backM7=outputM8+3+backM8<=13.",
 "The adjacent growing map at9 is used explicitly. K8=10 forces M8=7or16 and K9>=6; K8=11 forces M8=8or17 and K9>=7.",
 "The F14 small-arm proof derives K9=J9=9,C9=18,B9>=16 and therefore F8=8, contradicting the presumed upper7.",
 "The F15 proof preserves0 and4. Its C8=5 branch yields4; its C8=6 branch contradicts the same reflectedB9 through the exact J9=9 orJ9>=15 split.",
 "The F16 positive bound is a literal application of the prior reviewed full14 public supplier, with its width instantiated asN+1.",
 "The F17 nonzero arm forces K8=13 and backM7=0; actual M8/M9 quotient relations give M7/8/9=3/9/9 and K9=9.",
 "Subsequent same-row equations give J9=0,C8=15,C9<=1,B8=10,B9<=4,andF8=1. F8=0 remains explicitly available.",
 "No future-palindrome guard, actual196 occurrence, selected certificate, independent row witness or arbitrary tail premise is added.",
 "The only supplemental numeric checks concern the new matched lower-bound helper facts and the short double-zero inlet. They do not reconstruct Root's23104-assignment/7968-record dataset.",
 "Root's complete DATA and preliminary argument remain provenance, with executed_here=false. Prior sources/censuses and the full14 peer were not rerun.",
 "The prior full14 supplier remains SOURCE_REVIEWED_NATIVE_PENDING. This source does not claim its native acceptance or recompile any accepted module.",
 "Code and complete inputs were saved/read before author executions. Two builds and two whole reports are required to agree exactly.",
 "Support owns the separate original24 attachment; Root owns native and checkpoint routing."
 ];
 return{schema:"p196-high-matched-following-author-v1",verdict:"PASS_SOURCE_API_DATA_ONLY",checks:checks.length,findings_count:findings.length,checks_detail:checks,findings,complete_type:E.complete_type,source:pin(S),audit:pin(A),full_arguments:[27],matched_local_rows:helperRows,double_zero_nine_rows:nineRows,prior_full14:B.old14_peer,Root_full_data_executed:false,native_stages:0,status:"SOURCE_ONLY_UNCOMPILED"};
}