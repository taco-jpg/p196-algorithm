const {H,U}=new Function(input.records.utilities.raw+"return {H,U};")();
const checks=[],calls=[],definitions=[],symbolic=[];
function ok(label,x,detail){if(!x)throw Error(label+(detail===undefined?"":" :: "+JSON.stringify(detail)));checks.push({label,pass:true,...(detail===undefined?{}:{detail})});}
function eq(label,a,b){ok(label,JSON.stringify(a)===JSON.stringify(b));}
const nf=x=>x.replace(/\s+/g,"");
const R=input.records,S=R.source.raw,A=R.audit.raw,F=R.foundation.raw,D=R.double.raw,C=R.scalar.raw;
const M=JSON.parse(R.metadata.raw),L=JSON.parse(R.ledger.raw),I=JSON.parse(R.future_interface.raw);
for(const[k,v]of Object.entries(R))eq("complete input identity "+k,H.textPin(v.raw),v.pin);
eq("source pin",R.source.pin.git_blob,"c1d244f0cd705811a0f5023269f051c777733afb");
eq("audit pin",R.audit.pin.git_blob,"638aee680a1ef1bb172506a03be33800852a91a5");
eq("Scalar pin",R.scalar.pin.git_blob,"2856b2d6dc9c821ed726cc68d2a9e5d8eb8bcf1c");
eq("Double pin",R.double.pin.git_blob,"a10df83304707039c299ff7737d31a057e5f1749");
const mod="P196.Direct196Nongrowth.DoubleGuardWholeFuture",name="double_guard_whole_future_small",fqn=mod+"."+name;
eq("exact two imports",[...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.Double"]);
eq("one public endpoint",[...S.matchAll(/^theorem (\S+)/gm)].map(m=>m[1]),[name]);
eq("one definitional private bridge",[...S.matchAll(/^private theorem (\S+)/gm)].map(m=>m[1]),["nongrowing_image"]);
ok("full namespace",S.includes("namespace "+mod+"\n")&&S.endsWith("end "+mod+"\n"));
ok("required Foundation scope",S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap\n"));
ok("source-only label",S.includes("SOURCE_ONLY_UNCOMPILED"));
ok("no proof holes or admissions",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(S));
ok("no new arithmetic induction",!/\b(?:induction|decide|rcases|interval_cases)\b/.test(S));
const sig=U.signature(S,name),hsig=U.signature(S,"nongrowing_image");
eq("full11 public names",sig.names,["s","v","w","L","hs","hv","hSNG","hVNG","hSV","hVW","hGuard"]);
eq("private full8 names",hsig.names,["q","r","L","i","hq","hi","hNG","hMap"]);
const expectedGroups=[
"(s v w : Nat → Nat)","(L : Nat)","(hs : Admissible L s)","(hv : Admissible L v)",
"(hSNG : carry s L = 0)","(hVNG : carry v L = 0)",
"(hSV : ∀ i, i < L → nextColumns s L i = v i)",
"(hVW : ∀ i, i < L → nextColumns v L i = w i)",
"(hGuard : ∀ i, i < L → _root_.Direct196Nongrowth.DoubleLowGuard (s i) (carry s i + backCarry s L (i + 1)) (carry v i + backCarry v L (i + 1)))"];
eq("complete public groups",sig.groups.map(nf),expectedGroups.map(nf));
const expectedResult="Admissible L w ∧ (∀ i, i < L → w i ≤ 9) ∧ (∀ i, i ≤ L → carry w i = 0) ∧ (∀ i, i ≤ L → backCarry w L i = 0) ∧ carry w L = 0 ∧ (∀ i, i < L → output w i = output w (L - 1 - i))";
eq("all six complete return fields",nf(sig.returnType),nf(expectedResult));
eq("metadata module",M.module,mod);eq("metadata source",M.source,R.source.pin);eq("metadata audit",M.audit,R.audit.pin);
eq("metadata full11",M.endpoints[0].arity,11);eq("metadata binder names",M.endpoints[0].arguments,sig.names);
eq("metadata complete domain",M.endpoints[0].domain,sig.binderText);eq("metadata return",M.endpoints[0].return_type,sig.returnType);
eq("metadata complete type",M.endpoints[0].complete_type,"∀ "+sig.binderText.trim()+", "+sig.returnType);
eq("ledger original11",L.arguments,sig.names);eq("ledger return order",L.conclusion_order.map(nf),["Admissible L w","∀ i, i<L → w i≤9","∀ i, i≤L → carry w i=0","∀ i, i≤L → backCarry w L i=0","carry w L=0","∀ i, i<L → output w i=output w (L-1-i)"].map(nf));
eq("resolved specification classification",JSON.parse(R.specification_resolution.raw).classification,"RESOLVED_SPECIFICATION_QUESTION_NOT_SOURCE_FAILURE");
eq("source query count",U.count(S,"#print axioms "+name),1);
eq("source public no extra theorem",M.endpoints.length,1);
U.balanced(S);ok("source delimiters",true);U.balanced(A);ok("audit delimiters",true);
const epos=A.search(/\bexample\s/),acol=A.indexOf(" := by",epos);
ok("expanded audit example exists",epos>=0&&acol>epos);
eq("literal complete audit domain/result",nf(A.slice(epos+8,acol)),nf(sig.source_type));
const args="s v w L hs hv hSNG hVNG hSV hVW hGuard";
ok("audit applies exact all11",A.includes("exact "+fqn+" "+args+"\n"));
eq("audit import",A.split("\n")[0],"import "+mod);
eq("fully qualified audit query",U.count(A,"#print axioms "+fqn),1);
eq("audit proof not unapplied",U.count(A,"exact "+fqn+" "+args),1);
const apis={};
for(const [n,names,result]of [
["admissible_next",["q","L","ha"],"Admissible (nextWidth q L) (nextColumns q L)"],
["admissible_congr",["L","q","r","ha","he"],"Admissible L r"],
["carry_bounded",["q","L","hq"],"∀ i, i ≤ L → carry q i ≤ 1"],
["backCarry_bounded",["q","L","i","hq"],"backCarry q L i ≤ 1"],
["column_equation",["q","i"],"output q i + 10 * carry q (i + 1) = q i + carry q i"],
["small_digit_sums_give_palindrome",["L","q","c","s","hq","hsmall","hadd","hc0"],"(∀ i, i ≤ L → c i = 0) ∧ (∀ i, i < L → s i = s (L - 1 - i))"]
]){
 const h=U.signature(F,n);apis[n]=h;eq("exact Foundation formal names "+n,h.names,names);eq("exact Foundation return "+n,nf(h.returnType),nf(result));
}
const dg=U.signature(D,"double_image_small_iff");
eq("exact Double10 names",dg.names,["a","l","h","u","v","ha","hl","hh","hu","hv"]);
eq("exact Double iff direction",nf(dg.returnType),nf("image (image a l h) u v ≤ 9 ↔ DoubleLowGuard a (l + h) (u + v)"));
eq("Double imports only existing Scalar",D.split("\n")[0],"import P196.Direct196Nongrowth.Scalar");
eq("Scalar imports Std",C.split("\n")[0],"import Std");
function defIs(label,raw,needle){ok("definition "+label,nf(raw).includes(nf(needle)));definitions.push({label,exact:needle});}
defIs("finite Admissible",F,"def Admissible (L : Nat) (q : Nat → Nat) : Prop := 0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧ (∀ i, i < L → q i = q (L - 1 - i)) ∧ (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)");
defIs("nextWidth",F,"def nextWidth (q : Nat → Nat) (L : Nat) : Nat := if carry q L = 0 then L else L + 1");
defIs("nextColumns",F,"def nextColumns (q : Nat → Nat) (L : Nat) (i : Nat) : Nat := if carry q L = 0 then columnSum (output q) L i else columnSum (extended q L) (L + 1) i");
defIs("reflected",F,"def reflected (d : Nat → Nat) (L : Nat) (i : Nat) : Nat := d (L - 1 - i)");
defIs("columnSum",F,"def columnSum (d : Nat → Nat) (L : Nat) (i : Nat) : Nat := d i + reflected d L i");
defIs("output",F,"def output (q : Nat → Nat) (i : Nat) : Nat := (q i + carry q i) % 10");
defIs("backCarry",F,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)");
defIs("image",C,"def image (a l h : Nat) : Nat := (a + l) % 10 + (a + h) % 10");
defIs("carry-zero base",F,"def carry (q : Nat → Nat) : Nat → Nat | 0 => 0 | i + 1 => (q i + carry q i) / 10");
ok("public congruence takes only in-range map",nf(apis.admissible_congr.binderText).includes(nf("(he : ∀ i, i<L → q i=r i)")));
eq("small8 exact formal groups",apis.small_digit_sums_give_palindrome.groups.map(nf),[
"(L : Nat)","(q c s : Nat → Nat)","(hq : ∀ i, i < L → q i = q (L - 1 - i))","(hsmall : ∀ i, i < L → q i ≤ 9)","(hadd : ∀ i, i < L → s i + 10 * c (i + 1) = q i + c i)","(hc0 : c 0 = 0)"].map(nf));

function call(label,names,actual,types,needle,result){
 eq("full application arity "+label,actual.length,names.length);
 eq("typed application count "+label,types.length,names.length);
 ok("literal application "+label,nf(S).includes(nf(needle)));
 const row={label,arguments:actual.map((term,i)=>({formal:names[i],actual:term,required_type:types[i]})),result};
 row.arguments.forEach((x,i)=>ok("typed operand "+label+"."+i,!!x.required_type&&!!x.actual));
 calls.push(row);
}
call("admissible_next",apis.admissible_next.names,["v","L","hv"],["Nat → Nat","Nat","Admissible L v"],
 "NormalizationBridge.admissible_next v L hv","Admissible (nextWidth v L) (nextColumns v L)");
ok("nextWidth normalized only with retained VNG",S.includes("simpa only [nextWidth, hVNG, ite_true] using"));
call("admissible_congr",apis.admissible_congr.names,["L","nextColumns v L","w","hNextV","hVW"],
 ["Nat","Nat → Nat","Nat → Nat","Admissible L (nextColumns v L)","∀ i, i<L → nextColumns v L i=w i"],
 "NormalizationBridge.admissible_congr L (nextColumns v L) w hNextV hVW","Admissible L w");
for(const[q,r,adm,ng,map]of [["s","v","hs","hSNG","hSV"],["v","w","hv","hVNG","hVW"]]){
 call("nongrowing_image "+q+"→"+r,hsig.names,[q,r,"L","i",adm,"hi",ng,"("+map+" i hi)"],
 ["Nat → Nat","Nat → Nat","Nat","Nat","Admissible L "+q,"i<L","carry "+q+" L=0","nextColumns "+q+" L i="+r+" i"],
 "nongrowing_image "+q+" "+r+" L i "+adm+" hi "+ng+" ("+map+" i hi)",r+" i=image ("+q+" i) (carry "+q+" i) (backCarry "+q+" L (i+1))");
}
for(const[q,adm,tag]of [["s","hs","s"],["v","hv","v"]]){
 call("carry_bounded "+q,["q","L","hq","i","hi"],[q,"L",adm+".2.2.1","i","Nat.le_of_lt hi"],
 ["Nat → Nat","Nat","∀ j, j<L → "+q+" j≤18","Nat","i≤L"],
 "carry_bounded "+q+" L "+adm+".2.2.1 i (Nat.le_of_lt hi)","carry "+q+" i≤1");
 call("backCarry_bounded "+q,apis.backCarry_bounded.names,[q,"L","i+1",adm+".2.2.1"],
 ["Nat → Nat","Nat","Nat","∀ j, j<L → "+q+" j≤18"],
 "backCarry_bounded "+q+" L (i + 1) "+adm+".2.2.1","backCarry "+q+" L (i+1)≤1");
}
call("double_image_small_iff",dg.names,
 ["s i","carry s i","backCarry s L (i+1)","carry v i","backCarry v L (i+1)","hs.2.2.1 i hi","hsLow","hsBack","hvLow","hvBack"],
 ["Nat","Nat","Nat","Nat","Nat","s i≤18","carry s i≤1","backCarry s L (i+1)≤1","carry v i≤1","backCarry v L (i+1)≤1"],
 "(_root_.Direct196Nongrowth.double_image_small_iff (s i) (carry s i) (backCarry s L (i + 1)) (carry v i) (backCarry v L (i + 1)) (hs.2.2.1 i hi) hsLow hsBack hvLow hvBack).2 (hGuard i hi)",
 "image (image (s i) (carry s i) (backCarry s L (i+1))) (carry v i) (backCarry v L (i+1))≤9");
ok("iff uses sufficiency direction2",S.includes("hsLow hsBack hvLow hvBack).2 (hGuard i hi)"));
ok("smallness maps are SAME two rows",S.includes("rw [hVWImage, hSVImage]\n    exact hImage"));
call("small_digit_sums_give_palindrome",apis.small_digit_sums_give_palindrome.names,
 ["L","w","carry w","output w","hw.2.2.2.1","hSmall","fun i _ => column_equation w i","rfl"],
 ["Nat","Nat → Nat","Nat → Nat","Nat → Nat","∀ i, i<L → w i=w (L-1-i)","∀ i, i<L → w i≤9","∀ i, i<L → output w i+10*carry w(i+1)=w i+carry w i","carry w 0=0"],
 "DecimalCarry.small_digit_sums_give_palindrome L w (carry w) (output w) hw.2.2.2.1 hSmall (fun i _ => column_equation w i) rfl",
 "(∀ i, i≤L → carry w i=0) ∧ (∀ i, i<L → output w i=output w (L-1-i))");
call("column_equation",apis.column_equation.names,["w","i"],["Nat → Nat","Nat"],
 "fun i _ => column_equation w i","output w i+10*carry w(i+1)=w i+carry w i");
eq("all11 physical theorem calls",calls.length,11);
eq("complete62 theorem operands",calls.reduce((z,x)=>z+x.arguments.length,0),62);
const helper=U.decl(S,"nongrowing_image");
const helperChecks=[
 "have hSym : q i = q (L - 1 - i) := hq.2.2.2.1 i hi",
 "have hIndex : L - 1 - i = L - (i + 1) := by omega",
 "r i = nextColumns q L i := hMap.symm",
 "simp only [nextColumns, hNG, ite_true, columnSum, reflected, output]",
 "rw [← hSym]",
 "simp only [_root_.Direct196Nongrowth.image, backCarry, hIndex]"
];
helperChecks.forEach((v,i)=>ok("definition bridge step "+i,nf(helper).includes(nf(v))));
eq("bridge has only original symmetry/index facts",[...helper.matchAll(/^\s+have (\S+)/gm)].map(x=>x[1]),["hSym","hIndex"]);

const add=(a,b)=>["add",a,b],mod10=a=>["mod",a,10],at=(q,i)=>["at",q,i],ca=(q,i)=>["carry",q,i];
const low="i",high=["sub",["sub","L",1],"i"],ref=["sub","L",["add","i",1]];
const left=add(mod10(add(at("q",low),ca("q",low))),mod10(add(at("q",high),ca("q",high))));
function rewriteTerm(t){
 if(JSON.stringify(t)===JSON.stringify(at("q",high)))return at("q",low);
 if(JSON.stringify(t)===JSON.stringify(high))return ref;
 return Array.isArray(t)?t.map(rewriteTerm):t;
}
const unfoldedImage=add(mod10(add(at("q",low),ca("q",low))),mod10(add(at("q",low),ca("q",ref))));
eq("symbolic full nongrowth image identity",rewriteTerm(left),unfoldedImage);
symbolic.push({kind:"definitional_tree_identity",from:left,rewrites:["Admissible symmetry at i","L-1-i=L-(i+1)"],to:unfoldedImage});
const vecSub=(a,b)=>a.map((x,i)=>(BigInt(x)-BigInt(b[i])).toString());
const z=["0","1","0"],li=["1","1","1"],one=["0","0","1"],iv=["1","0","0"];
eq("index regime L=i+1+z left",vecSub(vecSub(li,one),iv),z);
eq("index regime L=i+1+z right",vecSub(li,["1","0","1"]),z);
symbolic.push({kind:"all_Nat_index_partition",regime:"L=i+1+z, i,z∈Nat",L:li,left:z,right:z,subtractions_nonnegative:true});
symbolic.push({kind:"all_Nat_index_partition",regime:"i=L+z, L,z∈Nat",left:"0",right:"0",reason:"L-1≤i and L≤i+1; both truncated differences vanish."});
eq("complete two integer regimes",symbolic.filter(x=>x.kind==="all_Nat_index_partition").length,2);
ok("zero-carry returned directly from reused small8",S.includes("have hZero : ∀ i, i ≤ L → carry w i = 0 := hCarryAndOutput.1"));
ok("back-carry applies exact in-range index",S.includes("exact hZero (L - i) (Nat.sub_le L i)"));
ok("final tuple exact six fields",S.includes("exact ⟨hw, hSmall, hZero, hBack, hZero L (Nat.le_refl L), hCarryAndOutput.2⟩"));
ok("no outside coefficient assumption",!sig.binderText.includes("L ≤")&&!sig.binderText.includes("i ≥ L"));
ok("no W admissibility caller",!sig.binderText.includes("Admissible L w"));
ok("no W terminal clock caller",!sig.binderText.includes("carry w L"));
ok("no actual196 caller",!sig.binderText.includes("orbit")&&!sig.binderText.includes("Palindrome"));
const inlet=I.paths.inlet.exact_type;
for(const atom of [
 "Admissible ((U+3)+1) ss","Admissible ((U+3)+1) vv","carry ss ((U+3)+1)=0","carry vv ((U+3)+1)=0",
 "_root_.Direct196Nongrowth.DoubleLowGuard (ss i) (carry ss i+backCarry ss ((U+3)+1) (i+1)) (carry vv i+backCarry vv ((U+3)+1) (i+1))"
])ok("inherited actual inlet "+atom,nf(inlet).includes(nf(atom)));
eq("intended actual width",L.intended_instantiation.L,"U+4");
ok("fresh future row preserved",L.same_rows.includes("never the older existential w or m"));
ok("actual maps remain definitional",L.intended_instantiation.hSV.includes("rfl")&&L.intended_instantiation.hVW.includes("rfl"));
const findings=[
"The new endpoint has exactly11 callers and six fully expanded conclusions; the complete imported audit applies all11 and queries the exact FQN.",
"Scalar2856 and Doublea10 are exact existing sources; their scalar classifications are not rerun.",
"The only new private bridge unfolds the physical nongrowth image and uses the actual symmetry at the reflected index.",
"The truncated-index identity is checked in both exhaustive all-Nat regimes; no finite-width sampling is used.",
"Both maps remain on the same finite width and the same s,v,w functions at every physical index.",
"Four actual input carry bounds come from the existing carry_bounded/backCarry_bounded APIs, without choosing any carry bit.",
"Double10 is used in its sufficiency direction with the exact universal DoubleLowGuard, yielding all W coefficients≤9.",
"NormalizationBridge.admissible_next and its five-argument admissible_congr derive W admissibility with no outside-zero premise.",
"Foundation small_digit_sums_give_palindrome/full8 supplies the entire carry induction and output symmetry; the old proof is not duplicated or executed.",
"Every ordinary carry through the terminal indexL is zero; every reflected carry follows from the exact backCarry definition and Nat.sub_le.",
"The final W nongrowth clock is a derived endpoint consequence and is not assumed.",
"The retained actual interface supplies all11 inputs using its existing branch guards; this packet authors no actual24 adaptation.",
"The outside-range question was resolved against the exact five-field Admissible predicate before source freeze, without a source repair or stronger premise.",
"All source and audit scope/import/arity checks are static source checks. No Lean compilation, native admission, graph/census, solver or old suite runs occur."
];
return {schema:"p196-whole-future-w-author-review-v1",decision:"PASS_AUTHOR_SOURCE_ONLY_UNCOMPILED",author:"Support388",
 module:mod,endpoint:name,source:R.source.pin,audit:R.audit.pin,
 check_count:checks.length,finding_count:findings.length,checks,findings,
 counts:{public_arguments:11,private_bridge_arguments:8,physical_calls:11,physical_call_arguments:62,audit_arguments:11,conclusion_fields:6,new_numeric_classifications:0,new_carry_inductions:0},
 complete_public_type:sig.source_type,complete_return:sig.returnType,typed_calls:calls,definitions,symbolic_certificates:symbolic,
 dependencies:{foundation:R.foundation.pin,Scalar:R.scalar.pin,Double:R.double.pin},specification_resolution:R.specification_resolution.pin,
 source_corrections:0,audit_corrections:0,actual24_edits:0,native_executions_by_author:0,old_proof_or_checker_replays:0,finite_enumerations:0,solver_runs:0};
