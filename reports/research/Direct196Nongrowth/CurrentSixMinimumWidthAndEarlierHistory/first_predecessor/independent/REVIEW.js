return function review(input) {
const H=new Function(input.hash_helper)();
const P=new Function(input.parser_helper+";return {compact,declaration,firstConj,privatePart};")();
const {compact,declaration,firstConj,privatePart}=P;
const checks=[];function ok(id,condition,evidence){if(!condition)throw Error(id);checks.push({id,pass:true,evidence});}
function ctx(path){return input.contexts[path].text;}
function balanced(s){const stack=[];const pairs={")":"(","]":"[","}":"{"};for(const c of s){if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){if(stack.pop()!==pairs[c])return false;}}return stack.length===0;}
function block(s,start){let d=0,j=start;for(;j<s.length;j++){if(s[j]==="(")d++;if(s[j]===")"&&--d===0)return s.slice(start+1,j);}throw Error("balanced block");}
for(const [key,item] of Object.entries({...input.files,...input.contexts})){
 const pin=H.textPin(item.text);ok("exact-input-"+key,JSON.stringify(pin)===JSON.stringify(item.pin),pin);
}
const g=input.files.generic.text,a=input.files.actual.text,ga=input.files.genericAudit.text,aa=input.files.actualAudit.text;
const parent=ctx("P196/Direct196Nongrowth/ActualElevenFirstOlderSixthColumn.lean");
const parentAudit=ctx("ActualElevenFirstOlderSixthColumn.ImportedAudit.lean");
const older=ctx("P196/Direct196Nongrowth/ActualElevenOlderIncomingForks.lean");
const branches=ctx("P196/Direct196Nongrowth/ElevenOlderIncomingBranches.lean");
const foundation=ctx("P196/Foundations/LychrelDigitSums.lean");
const g1=declaration(g,"theorem first_older_predecessor_prefix");
const g2=declaration(g,"theorem nongrowing_sixth_four_cases");
const ac=declaration(a,"theorem actual196_first_older_predecessor");
const pc=declaration(parent,"theorem actual196_first_older_sixth_refinement");
const aud=declaration(aa,"example"),paud=declaration(parentAudit,"example");
const ga1=declaration(ga,"example"),ga2=declaration(ga.slice(ga.indexOf("\nexample",ga.indexOf("example")+7)),"example");
for(const [name,d,n] of [["generic-prefix",g1,5],["generic-sixth",g2,5],["actual",ac,24],["generic-audit1",ga1,5],["generic-audit2",ga2,5],["actual-audit",aud,24]]){
 ok(name+"-arity",d.args.length===n,{args:d.args});
 ok(name+"-balanced",balanced(d.result),{characters:d.result.length});
}
ok("actual-domain-parent",compact(ac.groups.join(""))===compact(pc.groups.join("")),ac.args);
ok("actual-domain-audit",compact(ac.groups.join(""))===compact(aud.groups.join("")),aud.args);
ok("actual-whole-parent-retained",compact(firstConj(ac.result).first)===compact(pc.result),{parent:input.contexts["P196/Direct196Nongrowth/ActualElevenFirstOlderSixthColumn.lean"].pin});
ok("actual-whole-parent-audit",compact(firstConj(aud.result).first)===compact(paud.result),{parent_audit:input.contexts["ActualElevenFirstOlderSixthColumn.ImportedAudit.lean"].pin});
const growthText=branches.match(/def growthSources[^\n]*:= (\[[^\n]+\])/)[1];
const pairText=g.match(/def firstPredecessorPairs[^\n]*:= (\[[^\n]+\])/)[1];
const growth=JSON.parse(growthText),pairs=JSON.parse(pairText.replaceAll("(","[").replaceAll(")","]"));
const growthLit="("+growthText+" : List Word)",pairLit="("+pairText+" : List (Word × Word))";
const expand=s=>s.replaceAll("ElevenOlderIncomingBranches.growthSources",growthLit).replaceAll("FirstOlderNongrowingPredecessor.firstPredecessorPairs",pairLit);
ok("generic-prefix-audit-domain",compact(expand(g1.groups.join("")))===compact(ga1.groups.join("")),{arity:5});
ok("generic-prefix-audit-result",compact(g1.result.replaceAll("firstPredecessorPairs",pairLit))===compact(ga1.result),{pairs:pairs.length});
ok("generic-sixth-audit-domain",compact(g2.groups.join(""))===compact(ga2.groups.join("")),{arity:5});
ok("generic-sixth-audit-result",compact(g2.result)===compact(ga2.result),{four_cases:[2,4,11,13]});
ok("actual-new-tail-full-audit",compact(expand(firstConj(ac.result).tail))===compact(firstConj(aud.result).tail),{expanded_tables:["growthSources","firstPredecessorPairs"]});
const marker="(columnSum f U 1 = 7 ∧ columnSum f U 2 = 4 ∧";
const rec=block(older,older.indexOf(marker));
const tail=firstConj(ac.result).tail;
const actualRec=block(tail,tail.indexOf(marker));
ok("same-complete-first-record",compact(rec)===compact(actualRec),{record:rec,bytes:H.textPin(rec).bytes});
ok("actual-canonical-t-minus6-preserved",tail.includes("Canonical (orbit 196 (t-6)) j J →"),{same_j:true});
ok("actual-canonical-t-minus7-created",tail.includes("Canonical (orbit 196 (t-7)) k K ∧"),{new_k:true});
ok("actual-guards-only-in-conclusion",!ac.groups.join("").includes("=14")&&!ac.groups.join("").includes("r=6")&&tail.includes("(r=6 → columnSum d L 5=14 →"),{domain:ac.args});
ok("private-outer-test-exact-accepted-reuse",privatePart(g,"source_outer_test_nongrowth")===privatePart(branches,"source_outer_test_nongrowth"),{accepted_source:input.contexts["P196/Direct196Nongrowth/ElevenOlderIncomingBranches.lean"].pin.git_blob});
const api=ctx("P196/Agent104P620Witness/ActualPrefix.lean");
ok("accepted-prefix-inverse-signature",api.includes("(ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L) :")&&api.includes("wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k)"),{call:"actual_mem_prefixPredecessors q W 5 ha (by decide) hW"});
ok("source-accepted-inverse-used",g.includes("actual_mem_prefixPredecessors q W 5 ha (by decide) hW"),{width:5});
ok("growth-outer-shape-existing",branches.includes("growthSources.all (fun w => decide (w.length = 5 ∧ w[0]! = 13)) = true")&&g.includes("checked_rows.2.2.1"),{all13:growth.every(p=>p.length===5&&p[0]===13)});
ok("numeric-width-source-api",foundation.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7")&&a.includes("have ht19 : 19≤t := by omega"),{derivation:"13<=L and L=N and 2*N<=t+7 imply t>=19"});
ok("canonical-representation-api",foundation.includes("∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧")&&a.includes("representation_next (orbit 196 (t-7)) k (columnSum k K) K hk"),{same_input:"orbit196(t-7)"});
ok("canonical-columns-transfer-api",ctx("P196/Drafts/ResearchMainExistenceAttempt/PrefixObstruction.lean").includes("L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i"),{comparison:"zNext,j at same step(orbit196(t-7))"});
for(const [name,s] of [["generic",g],["actual",a],["genericAudit",ga],["actualAudit",aa]]){
 const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ok(name+"-no-proof-bypass",!(/\b(sorry|admit|native_decide)\b|(?:^|\n)\s*(axiom|unsafe)\s/m.test(code)),{source_only:true});
 ok(name+"-explicit-options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"),{native_admission:false});
}
const proof=a.slice(a.indexOf(" := by")+6);
for(const [label,snippet] of [
 ["same-parent-call","t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent"],
 ["same-j-conclusion-introduction","intro j J hj hFirst"],
 ["old-first-record-fields","obtain ⟨_hF1,_hF2,_hCP,hJ9,_hCJ,_hLJ,hJP,_hJG,_hJClock⟩ := hFirstFields"],
 ["nontruncated-previous-step","rw [show t-7+1=t-6 by omega]"],
 ["explicit-pre-width-room","have hK8 : 8≤K := by"],
 ["old-j-at-actual-step","have hjStep : Canonical (step (orbit 196 (t-7))) j J := by"],
 ["equal-width-from-NG","simpa only [nextWidth,hNG,ite_true] using hWidth"],
 ["same-parent-sixth-consumer","hParent.2 hrSix hD5 j J hj hFirst"],
 ["fourth-case-projection","hSix.2.2.2 hThirteen"]
])ok(label,proof.includes(snippet),{snippet});
for(const name of ["carry_bounded","backCarry_bounded","output_bounded","column_equation","back_column_equation"]){
 ok("generic-physical-api-"+name,g.includes(name)&&foundation.includes(name),{api:name});
}
function inverseNG(p){
 let rows=[{q:[],lo:0,hi:0}];
 for(const v of p){const next=[];for(const s of rows)for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){
  if(Math.floor((x+z)/10)===s.hi&&(x+s.lo)%10+(x+z)%10===v)
   next.push({q:s.q.concat(x),lo:Math.floor((x+s.lo)/10),hi:z});
 }rows=next;}return rows.filter(s=>s.q[0]>0).map(s=>s.q);
}
const reconstructed=growth.flatMap(p=>inverseNG(p).map(q=>[p,q]));
const key=JSON.stringify,sortRows=xs=>xs.map(key).sort();
ok("complete-independent-twelve-pairs",JSON.stringify(sortRows(reconstructed))===JSON.stringify(sortRows(pairs)),{rows:reconstructed});
ok("two-empty-inverses",inverseNG([13,7,17,2,18]).length===0&&inverseNG([13,16,17,11,18]).length===0,{empty:[[13,7,17,2,18],[13,16,17,11,18]]});
ok("overflow-excluded-for-all-targets",growth.every(p=>p[0]>10),{accepted_overflow_cap:10});
const wraps=[[[13,7,17,2,9],[6,13,18,0,9]],[[13,7,17,2,9],[6,13,18,0,14]],[[13,16,8,2,9],[6,18,3,11,9]],[[13,16,8,2,9],[6,18,3,11,4]]];
ok("both-nine-wrap-pairs-retained",wraps.every(w=>sortRows(pairs).includes(key(w))),{wraps});
const scalarRows=[];
for(let x=0;x<=18;x++)for(let lo=0;lo<=1;lo++)for(let inner=0;inner<=1;inner++){
 const next=Math.floor((x+lo)/10),back=Math.floor((x+inner)/10),v=(x+lo)%10+(x+inner)%10;
 if(![2,4,11,13].includes(v))continue;
 const good=v%2===0 ? x+lo===v/2+10*back&&next===back&&inner===lo : x===(v-1)/2+10*back&&next===back&&inner+lo===1;
 scalarRows.push({x,lo,inner,next,back,v});
 ok("physical-scalar-"+[x,lo,inner].join("-"),good,{x,lo,inner,next,back,v});
}
ok("all-four-targets-realized-in-data",[2,4,11,13].every(v=>scalarRows.some(r=>r.v===v)),{counts:Object.fromEntries([2,4,11,13].map(v=>[v,scalarRows.filter(r=>r.v===v).length]))});
ok("odd-large-guard-needed",9===9%10+10%10&&Math.floor(9/10)!==Math.floor(10/10),{counterexample_if_a4:{x:9,lo:0,inner:1,sum:9,next:0,back:1}});
const findings=[
{topic:"Scope",status:"SOURCE_REVIEW_PASS",detail:"Generic endpoints have5+5 parameters. The actual endpoint keeps the original24 domain and entire corrected parent conclusion. No extra older-prefix, time or room premise."},
{topic:"Witness identity",status:"SOURCE_REVIEW_PASS",detail:"Every SAME t-6 canonical j/J and complete first-family record is retained. The proof constructs k/K at t-7, transfers the actual step to that j, and derives K=J from nongrowth."},
{topic:"Time and width",status:"MATHEMATICAL_SOURCE_ARGUMENT",detail:"L>=13 and accepted2L<=t+7 imply t>=19. J>=9 and nextWidth(K)=J imply K>=8 before nongrowth, supplying nontruncated time and sixth-column room."},
{topic:"Inverse data",status:"FINITE_DATA_PASS",detail:"The independent nongrowing recurrence gives exactly all12 pairs and2 empty J inverses. Every target begins13, beyond the accepted growing exterior cap10. Both nine-wrap pairs survive."},
{topic:"Even scalar",status:"MATHEMATICAL_SOURCE_ARGUMENT",detail:"Even output sum forces the two incoming bits equal. Bounded equal output residues then force equal output digits and outgoing carries, yielding x+low=a+10back with both incoming bits free."},
{topic:"Odd scalar",status:"MATHEMATICAL_SOURCE_ARGUMENT",detail:"Odd output sum forces incoming bits to add1. Unequal outgoing carries require output difference9 and hence sum9, excluded by a>=5. Thus next=back and x=a+10back. The a4 counterexample is retained."},
{topic:"Guarded branches",status:"SOURCE_REVIEW_PASS",detail:"Whole parent F5=6/H5=11/G5=3 with J5=2or11 and F5=15/H5=13/G5=7 with J5=4or13 are preserved with exact K balances, under conclusion-side r6/D5=14 only."},
{topic:"Audits",status:"SOURCE_REVIEW_PASS",detail:"All three complete public types match imported audits after literal table expansion. The entire old parent audit is retained."},
{topic:"Admission boundary",status:"NOT_LEAN_VERIFIED",detail:"Independent source/API and finite DATA review is not elaboration, same-object replay or axiom admission. New sources remain uncompiled. Accepted258 unchanged; P196 UNDECIDED."}
];
return {schema:"P196_INDEPENDENT_SOURCE_REVIEW_V1",subject:"FirstOlderNongrowingPredecessor + ActualElevenFirstOlderPredecessor",status:"PASS_SOURCE_ONLY_UNCOMPILED",packet:input.packet,checks_passed:checks.length,findings_count:findings.length,checks,findings,physical_scalar_rows:scalarRows,complete_pairs:reconstructed,reused_parent_review:input.predecessorParentReview,native_actions:0,provider_original_actions:0,host_actions:0};
};