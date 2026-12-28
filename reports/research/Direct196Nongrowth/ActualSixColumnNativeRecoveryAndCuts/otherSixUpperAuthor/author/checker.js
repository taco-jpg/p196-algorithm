
return function(I){
"use strict";
const {H,U}=new Function(I.utility+"return {H,U};")(),checks=[],findings=[],calls=[];
const norm=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(id,c,detail=null){checks.push({id,pass:!!c,...(detail===null?{}:{detail})});if(!c)throw Object.assign(new Error(id),{checks,findings});}
function same(id,a,b){check(id,eq(a,b),eq(a,b)?null:{actual:a,expected:b});}
function has(id,s,v){check(id,norm(s).includes(norm(v)));}
function splitTop(s,sep){const out=[],stack=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};let start=0;for(let i=0;i<s.length;i++){const c=s[i];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==close[c])throw Error("unbalanced split");}else if(!stack.length&&s.slice(i,i+sep.length)===sep){out.push(s.slice(start,i).trim());start=i+sep.length;i+=sep.length-1;}}out.push(s.slice(start).trim());return out;}
function unwrap(s){s=s.trim();if(s[0]==="("){let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(!d){if(i===s.length-1)return s.slice(1,-1).trim();break;}}}return s;}
function definition(s,name){return U.decl(s,name).split(":=").slice(1).join(":=").trim();}
function chainParts(s,name){const body=definition(s,name),chunks=splitTop(body,",");if(chunks.length!==2||!chunks[0].startsWith("∃"))throw Error("chain shape");const binders=chunks[0].slice(1);const ws=U.signature("theorem temp "+binders+" : True := by trivial","temp").names;return{witnesses:ws,fields:splitTop(chunks[1],"∧")};}
function args(s,start,count){let p=start;const out=[],close={"(":")","[":"]","{":"}"};for(let i=0;i<count;i++){while(/\s/.test(s[p]||""))p++;const b=p;if(close[s[p]]){let stack=[close[s[p++]]];while(stack.length){const c=s[p++];if(close[c])stack.push(close[c]);else if(c===stack[stack.length-1])stack.pop();if(p>s.length)throw Error("argument bound");}}else{while(p<s.length&&!/\s|\)|\]|⟩/.test(s[p]))p++;}if(p===b)throw Error("argument empty");out.push(s.slice(b,p));}return out;}
function call(id,s,token,ordinal,expected,result){let p=-1,from=0;for(let i=0;i<=ordinal;i++){p=s.indexOf(token,from);if(p<0)throw Error("call absent:"+id);from=p+token.length;}const got=args(s,from,expected.length);same(id,got.map(norm),expected.map(norm));calls.push({id,callee:token,arguments:got,result});}
for(const [k,s]of Object.entries(I.bodies))same("body:"+k,H.textPin(s),I.pins[k]);
const S=I.bodies.source,A=I.bodies.audit,P=I.bodies.parent,F=I.bodies.foundation;
const name=I.build.new_name,old=I.build.old_name;
const sig=U.signature(S,name),ps=U.signature(P,old),as=U.signature(A,"","example");
same("original8-names",sig.names,I.expected_names);
same("original8-binders",sig.groups,ps.groups);
same("source-parent-header-binding",I.build.parent_header,ps.header);
same("whole-parent-result-plus-addition",norm(sig.returnType),norm(ps.returnType+" ∧ "+I.build.extra_branch));
same("audit8-binders",as.groups,sig.groups);
same("audit-full-return",norm(as.returnType),norm(sig.returnType));
same("source-imports",S.match(/^import .+$/gm),I.build.imports.map(s=>"import "+s));
same("audit-imports",A.match(/^import .+$/gm),["import "+I.build.module]);
same("source-query",S.match(/^#print axioms .+$/gm),["#print axioms "+name]);
same("audit-query",A.match(/^#print axioms .+$/gm),["#print axioms "+I.build.namespace+"."+name]);
check("no-placeholder",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(S));
has("source-namespace",S,"namespace "+I.build.namespace);
has("source-namespace-end",S,"end "+I.build.namespace);
const oc=chainParts(P,"ActualFirstJHighTailChain"),nc=chainParts(S,"ActualAllJTailBoundsChain");
same("SAME14-names",nc.witnesses,I.constructor.witnesses);same("old-SAME14",oc.witnesses,nc.witnesses);
same("old61-count",oc.fields.length,61);same("new63-count",nc.fields.length,63);
same("all61-literal-parent-fields",nc.fields.slice(0,61),oc.fields);
same("only-two-added-fields",nc.fields.slice(61).map(norm),I.added_fields.map(norm));
same("raw-chain-inverse",I.new_chain.slice(0,I.new_chain.length-(" ∧\n"+I.added_fields.join(" ∧\n")).length).replace("def ActualAllJTailBoundsChain","def ActualFirstJHighTailChain"),I.old_chain);
const oldNamed=I.constructor.old_fields,ws=I.constructor.witnesses,allNamed=I.constructor.fields,kept=I.constructor.kept;
same("old-names-count",oldNamed.length,61);same("new-names-count",allNamed.length,63);same("new-names-extension",allNamed,[...oldNamed,"hTenTail","hElevenTail"]);
has("canonical-J-same-clock",oc.fields[45],"Canonical (orbit 196 ((t - 6) - 7)) x B");
same("canonical-J-width",norm(oc.fields[46]),norm("25 ≤ B"));
same("retained-three-ports-field",norm(oc.fields[57]),norm("ThreeFourthCarryProfile (columnSum x B) B (columnSum y P)"));
for(let i=0;i<61;i++)check("retained-field:"+i,norm(nc.fields[i])===norm(oc.fields[i]),{name:oldNamed[i]});
const proof=I.build.proof;
same("selected-public-proof-literal",U.decl(S,name).slice(U.decl(S,name).indexOf(":=")+2).trim(),proof);
has("outer-whole-parent-destructure",proof,"obtain ⟨"+kept.join(", ")+"⟩ :=");
has("outer-whole-parent-rebuild",proof,"refine ⟨"+kept.join(", ")+", ?_⟩");
has("same-inner-destructure",proof,"obtain ⟨"+[...ws,...oldNamed].join(", ")+"⟩ :=");
const final=proof.slice(proof.lastIndexOf("exact ⟨")+"exact ⟨".length).trim();
same("same-inner-final-constructor",splitTop(final.slice(0,-1),","),[...ws,...allNamed]);
check("no-new-witness-construction",!/\bcanonical_exists\b/.test(proof));
call("parent8",proof,old,0,I.expected_names,"whole parent on the exact original8 callers");
call("existing-branch9",proof,"hHighTailBranch ",0,["hEleven","hcU","hcT","hcR","hTwo","hFifteen","hThird","hSixteen","hFour"],"same14 witnesses and61 retained facts");
call("bounded-column5",proof,"DecimalDigits.columnSum_bounded",0,["x","B","hx.2.1","5","(by omega)"],"columnSum x B 5 <=18");
call("other-profile4",proof,"other_I_five_ports",0,["(columnSum x B)","(columnSum y P)","B","hThreePorts"],"two conditional SAME prefix/lower-bound facts");
call("ten-profile1",proof,"hTenPorts ",0,["hI"],"wordPrefix SAME J5=tenPrefix and9<=J5");
call("ten-six-prefix3",proof,"six_prefix_with_tail",0,["(columnSum x B)","10","hPrefix"],"wordPrefix SAME J6=[1,3,10,13,10,J5]");
call("ten-rank8",proof,"Direct196Nongrowth.TwoLowJSixEmptyRank.numeric196_ten_sixth_upper",0,["((t - 6) - 7)","hTime","x","B","hx","(columnSum x B 5)","hBound","hSix"],"SAME J5<=15");
call("eleven-profile1",proof,"hElevenPorts ",0,["hI"],"wordPrefix SAME J5=elevenPrefix and9<=J5");
call("eleven-six-prefix3",proof,"six_prefix_with_tail",1,["(columnSum x B)","11","hPrefix"],"wordPrefix SAME J6=[1,3,10,13,11,J5]");
call("eleven-rank8",proof,"Direct196Nongrowth.TwoLowJSixEmptyRank.numeric196_eleven_sixth_upper",0,["((t - 6) - 7)","hTime","x","B","hx","(columnSum x B 5)","hBound","hSix"],"SAME J5<=16");
const auditBody=A.slice(as.end,A.indexOf("#print",as.end));
same("whole-imported-audit-application",norm(auditBody),norm(":= by exact "+name+" t ell W d e g hCommon hK3"));

const six=U.signature(S,"six_prefix_with_tail"),ports=U.signature(S,"other_I_five_ports");
same("private-six-names",six.names,["q","c","hPrefix"]);
same("private-six-groups",six.groups.map(norm),["(q : Nat → Nat)","(c : Nat)","(hPrefix : wordPrefix q 5 = [1,3,10,13,c])"].map(norm));
same("private-six-result",norm(six.returnType),norm("wordPrefix q 6 = [1,3,10,13,c,q 5]"));
same("private-ports-names",ports.names,["q","u","N","hPorts"]);
same("private-ports-groups",ports.groups.map(norm),["(q u : Nat → Nat)","(N : Nat)","(hPorts : ThreeFourthCarryProfile q N u)"].map(norm));
same("private-ports-result",norm(ports.returnType),norm("(wordPrefix u 5 = [2,7,1,8,2] → wordPrefix q 5 = [1,3,10,13,10] ∧ 9 ≤ q 5) ∧ (wordPrefix u 5 = [2,7,1,8,4] → wordPrefix q 5 = [1,3,10,13,11] ∧ 9 ≤ q 5)"));
has("wordPrefix-provider",I.bodies.actual_prefix,"def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k");
has("wordPrefix-segment-zero",I.bodies.actual_prefix,"| 0 => []");
has("wordPrefix-segment-successor",I.bodies.actual_prefix,"| n + 1 => q start :: segment q (start + 1) n");
const sh=U.decl(S,"six_prefix_with_tail");
has("five-prefix-five-fields",sh,"have hColumns : q 0 = 1 ∧ q 1 = 3 ∧ q 2 = 10 ∧ q 3 = 13 ∧ q 4 = c := by simpa [wordPrefix, segment] using hPrefix");
const projections=[".1",".2.1",".2.2.1",".2.2.2.1",".2.2.2.2"];
for(let i=0;i<5;i++)has("six-prefix-field-projection:"+i,sh,"hColumns"+projections[i]);
has("six-prefix-retains-arbitrary-sixth",sh,"wordPrefix q 6 = [1,3,10,13,c,q 5]");
const profile=definition(I.bodies.three_profile,"ThreeFourthCarryProfile");
const arms=splitTop(profile,"∨").map(unwrap).map(s=>splitTop(s,"∧"));
same("three-ports-I-prefixes",arms.map(x=>norm(x[0])),["wordPrefix u 5 = [13,7,8,2,9]","wordPrefix u 5 = [2,7,1,8,2]","wordPrefix u 5 = [2,7,1,8,4]"].map(norm));
same("three-ports-J-prefixes",arms.map(x=>norm(x[1])),["wordPrefix q 5 = [6,13,13,10,14]","wordPrefix q 5 = [1,3,10,13,10]","wordPrefix q 5 = [1,3,10,13,11]"].map(norm));
for(const a of [1,2]){
 same("other-arm-lower9:"+a,norm(arms[a][4]),norm("9 ≤ q 5"));
 same("other-arm-ordinary-carry6:"+a,norm(arms[a][5]),norm("carry q 6 = 1"));
}
const ph=U.decl(S,"other_I_five_ports");
has("ten-prefix-projection",ph,"exact ⟨hTen.2.1, hTen.2.2.2.2.1⟩");
has("eleven-prefix-projection",ph,"exact ⟨hEleven.2.1, hEleven.2.2.2.2.1⟩");
const badPairs=[[[13,7,8,2,9],[2,7,1,8,2]],[[2,7,1,8,4],[2,7,1,8,2]],[[13,7,8,2,9],[2,7,1,8,4]],[[2,7,1,8,2],[2,7,1,8,4]]];
for(let i=0;i<badPairs.length;i++){const [a,b]=badPairs[i];check("incompatible-list-identity:"+i,!eq(a,b));has("incompatible-list-source:"+i,ph,"("+JSON.stringify(a)+" : List Nat) = "+JSON.stringify(b));}
same("all-four-list-contradictions",(ph.match(/simp at hBad/g)||[]).length,4);
const bs=U.signature(F,"columnSum_bounded");
same("columnSum-bounded-header3",bs.names,["d","L","hd"]);
same("columnSum-bounded-return2",norm(bs.returnType),norm("∀ i, i < L → columnSum d L i ≤ 18"));
has("canonical-digit-bound-projection",U.decl(F,"Canonical"),"0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧");
has("room-internal",proof,"DecimalDigits.columnSum_bounded x B hx.2.1 5 (by omega)");
check("room25-implies5less",25>=6,{allNat:"25<=B implies5<B; source hBLarge is a retained parent field."});
has("age-internal-from-common",proof,"have hTime : 51 ≤ (t - 6) - 7 := by have hTime0 := hCommon.1 omega");
has("common-frame110",I.bodies.common_frame,"110 ≤ T");
check("age110-implies97",110-6-7===97&&97>=51,{allNat:"For t>=110, both natural subtractions are unsaturated, so(t-6)-7=t-13>=97>=51."});
for(const n of ["numeric196_ten_sixth_upper","numeric196_eleven_sixth_upper"]){
 const rs=U.signature(I.bodies.rank,n);
 same("rank-supplier8:"+n,rs.names,["t","ht","d","L","hd","v","hv","hp"]);
 has("rank-supplier-age:"+n,rs.source_type,"(ht : 51 ≤ t)");
 has("rank-supplier-same-canonical:"+n,rs.source_type,"(hd : Canonical (orbit 196 t) d L)");
}
same("typed-new-call-count",calls.length,10);
same("typed-new-operand-count",calls.reduce((n,c)=>n+c.arguments.length,0),50);
same("audit-complete-operands",as.names.length,8);
check("rank-peer-exact-selected-source",I.bodies.rank_peer.includes(I.pins.rank.git_blob));
check("parent-peer-exact-selected-source",I.bodies.parent_peer.includes(I.pins.parent.git_blob));
check("no-new-inverse",!/\bprefixPredecessors\b/.test(proof));
check("no-new-ranked-row",!/\bRankTree\b/.test(proof));
check("no-extra-actual-assumption",sig.names.length===8);
same("source-build-count",I.accounting.builds,1);
same("old-proof-replay-count",I.accounting.old_proof_replays,0);
same("native-attempt-count",I.accounting.native_attempts,0);
findings.push(
 {id:"F1",finding:"One new additive original8 theorem retains every old caller and the full ce70 result."},
 {id:"F2",finding:"The SAME14 canonical witnesses are destructured and returned in the same order; all61 old inner facts are byte-preserved as the first61 of63."},
 {id:"F3",finding:"Only two conditional SAME-I/J bounds are appended: I=[2,7,1,8,2] gives9<=J5<=15 and I=[2,7,1,8,4] gives9<=J5<=16."},
 {id:"F4",finding:"The existing first-I high-tail7/8/9 conclusion and both other arms remain. No branch occurrence or whole-arm exclusion is claimed."},
 {id:"F5",finding:"The new prefix helper retains the unrestricted sixth coefficient and obtains its exact six-word by five literal list projections."},
 {id:"F6",finding:"The new profile selector reads only the old ThreeFourthCarryProfile. Four incompatible literal I equalities eliminate the irrelevant local alternatives; the correct branch keeps its lower9."},
 {id:"F7",finding:"J5<=18 follows from the SAME canonical digit bound via columnSum_bounded, with5<B derived from retained25<=B."},
 {id:"F8",finding:"The generic age51 premise follows internally from CommonFrame110, giving SAME J age(t-6)-7>=97."},
 {id:"F9",finding:"Both independent-source-reviewed full8 rank consequences receive the exact same x,B,hx and exact six-prefix. No new width, growth, carry or guard premise is supplied."},
 {id:"F10",finding:"Ten typed applications/50 proof operands and8 complete imported-audit operands agree. Source and imported audit each retain one axiom query."},
 {id:"F11",finding:"No ordinary or reflected after-carry is newly assigned. Every prior carry correlation stays in the retained61-field payload."},
 {id:"F12",finding:"Parent592/14 and generic705/15 are separately reused, with historical frozen pending labels retained. No parent, rank, producer, or old inverse comparison is replayed."},
 {id:"F13",finding:"The candidate is SOURCE_ONLY_UNCOMPILED. One construction and one author comparison do not establish native acceptance; Long196 current object compatibility remains pending."},
 {id:"F14",finding:"The first exact source/audit pair is unchanged, with no failed comparison or source/audit correction in this author scope."}
);
return{schema:"support388-all-J-tail-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,calls,source:H.textPin(S),audit:H.textPin(A),summary:{public_arity:8,private_arities:[3,4],same_witnesses:14,retained_fields:61,current_fields:63,typed_calls:10,proof_operands:50,audit_operands:8,comparisons:1,source_changes:0,audit_changes:0,native:0,old_proof_replays:0,inverse_calls:0},qualification:I.qualification};
};
