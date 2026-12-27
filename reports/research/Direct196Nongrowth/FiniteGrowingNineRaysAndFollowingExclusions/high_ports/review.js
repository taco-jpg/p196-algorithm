"use strict";
function review(input){
 const B=input.build_input,H=new Function(B.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return {decl,compact,prop};")(),C=P.compact;
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function check(id,ok,evidence){checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);}
 function ps(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
 function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const e=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(e<0?s.slice(p):s.slice(p,p+1+e)).trim();}
 const O=input.files,S=O.source.raw,A=O.audit.raw,E=JSON.parse(O.endpoints.raw),F=B.dependencies.Foundation.raw,old=B.parent.source.raw;
 for(const[k,x]of Object.entries(O))check("output-pin-"+k,ps(pin(x.raw),x.pin),x.pin);
 for(const[k,x]of Object.entries(B.parent))check("parent-pin-"+k,ps(pin(x.raw),x.pin),x.pin);
 check("Foundation-pin",ps(pin(F),B.dependencies.Foundation.pin),B.dependencies.Foundation.pin);
 check("old-ray-pin",ps(pin(B.old_fixed_ray.raw),B.old_fixed_ray.pin),B.old_fixed_ray.pin);
 check("uncompiled",E.status==="SOURCE_ONLY_UNCOMPILED"&&E.native_stages===0&&B.native_stages===0,E.status);
 check("saved-before-build",input.custody.two_builds_exact===true&&input.custody.builder.saved_before_execution&&input.custody.builder.whole_readback&&input.custody.input.saved_before_execution&&input.custody.input.whole_readback,input.custody);
 const names=["high_matched_adjacent_following_restrictions","high_matched_seventeen_nine_ray_ports"],ds=names.map(n=>P.decl(S,"theorem "+n)),od=P.decl(old,"theorem "+names[0]),d=ds[1];
 const end="\nend "+B.module+"\n",join="\n/-! Additive SAME-ray port extraction; the original full27 remains literal. -/\n\n";
 check("whole-parent-source-inverse",S.slice(0,S.indexOf(join))+end===old,pin(old));
 check("whole-parent-audit-prefix",A.startsWith(B.parent.audit.raw+"\n"),B.parent.audit.pin);
 check("old-public-block",block(S,"theorem "+names[0])===block(old,"theorem "+names[0]),pin(block(old,"theorem "+names[0])));
 for(const n of ["back_bit","back_step","growing_balance","nongrowing_balance"])check("private-block-"+n,block(S,"private theorem "+n)===block(old,"private theorem "+n),pin(block(old,"private theorem "+n)));
 check("new-header",d.header===B.header,d.header);
 check("new-proof",d.body===B.proof.trim(),pin(d.body));
 check("exact-domain",d.domain===od.domain&&d.names.length===27,d.domain);
 check("exact-order",same(d.names,od.names),d.names);
 check("no-extra-premise",!/(Palindrome|Canonical|DoubleLowGuard|selected|f 8=|m 9=|k 9=)/.test(d.domain),d.domain);
 const pp=P.prop(d.result);
 check("whole-parent-result",pp.kind==="and"&&C(pp.left.raw)===C(od.result),pp.kind);
 const port="f 7=17 → f 8=0 ∨ (f 8=1 ∧ m 9=9 ∧ k 9=9 ∧ carry m 9=0 ∧ backCarry m N 9=1 ∧ backCarry k (N+1) 9=1)";
 check("added-result",C(pp.right.raw)===C("("+port+")")||C(pp.right.raw)===C(port),pp.right.raw);
 check("two-full27",same(E.arguments,[27,27])&&E.full_endpoints===2,E.arguments);
 for(let i=0;i<2;i++){
  const z=ds[i],fq=B.module+"."+names[i],e=E.endpoints[i];
  check("complete-metadata-"+i,e.name===fq&&e.header===z.header&&e.complete_type==="∀ "+z.domain+", "+z.result&&same(e.names,z.names),e);
  check("literal-full-audit-"+i,A.includes(z.header.replace("theorem "+names[i],"example")+" := by\n  exact "+fq+" "+z.names.join(" ")+"\n\n#print axioms "+fq),z.header);
 }
 check("two-audit-examples",[...A.matchAll(/^example\b/gm)].length===2,"2");
 check("two-source-axiom-lines",[...S.matchAll(/^#print axioms /gm)].length===2,"2");
 check("two-audit-axiom-lines",[...A.matchAll(/^#print axioms /gm)].length===2,"2");
 check("metadata-pins",ps(E.source,pin(S))&&ps(E.audit,pin(A)),{source:E.source,audit:E.audit});
 check("imports-unchanged",same([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[...old.matchAll(/^import (.+)$/gm)].map(x=>x[1])),"No ray import.");
 check("options-unchanged",same([...S.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),[...old.matchAll(/^set_option (.+)$/gm)].map(x=>x[1])),"No resource change.");
 check("ordinary-proof",!/\b(sorry|admit|native_decide|by_contra|unsafe)\b|^axiom /m.test(S),"Native not executed.");
 for(const n of ["carry_bounded","folded_carry_transition","next_column_overflow_interior","next_column_no_overflow","column_equation","output_bounded"])check("Foundation-"+n,new RegExp("(?:theorem|lemma) "+n+"\\b").test(F),n);
 const facts=[
 "high_matched_adjacent_following_restrictions m k j c b f N hm hk hj hc hb hRoom hMGrow hKNG hJNG hCNG hBNG hMK hKJ hJC hCB hBF hLow hBack hMatched hExit",
 "refine ⟨hBase,?_⟩","rcases h17 hSeventeen with hZero | hOne","exact Or.inl hZero",
 "obtain ⟨hF8,hM7,hM8,hM9,hK8,hK9,hJ8,hJ9,_hC8,_hC9,_hB8,_hB9⟩ := hOne",
 "carry_bounded m N hm.2.2.1 7 (by omega)",
 "change (m 7+carry m 7)/10=0","rw [hM7]",
 "change (m 8+carry m 8)/10=0","rw [hM8,hMLow8]",
 "change (m 9+carry m 9)/10=0","rw [hM9,hMLow9]",
 "back_bit m N 8 hm","back_bit m N 9 hm",
 "growing_balance m N 9 hm (by omega) (by omega) hMGrow",
 "rw [hMK 9 (by omega)] at hMEq",
 "k 9+10*(carry m 10+backCarry m N 8)=m 9+m 8+carry m 9+backCarry m N 9",
 "rw [hK9,hM9,hM8,hMLow9,hMLow10] at hMEq",
 "have hMBack9 : backCarry m N 9=1 := by omega",
 "have hKLow8 := hLow.1",
 "change (k 8+carry k 8)/10=1","rw [hK8,hKLow8]",
 "change (k 9+carry k 9)/10=1","rw [hK9,hKLow9]",
 "back_bit k (N+1) 9 hk","back_bit k (N+1) 10 hk",
 "nongrowing_balance k (N+1) 9 hk (by omega) hKNG",
 "rw [hKJ 9 (by omega)] at hKEq",
 "j 9+10*(carry k 10+backCarry k (N+1) 9)=2*k 9+carry k 9+backCarry k (N+1) 10",
 "rw [hJ9,hK9,hKLow9,hKLow10] at hKEq",
 "have hKBack9 : backCarry k (N+1) 9=1 := by omega",
 "exact Or.inr ⟨hF8,hM9,hK9,hMLow9,hMBack9,hKBack9⟩"];
 facts.forEach((x,i)=>check("proof-site-"+i,C(d.body).includes(C(x)),x));
 const arithmetic={low_m:[],low_k:[],growing_m:[],nongrowing_k:[]};
 for(const c7 of[0,1]){
  const c8=Math.floor((3+c7)/10),c9=Math.floor((9+c8)/10),c10=Math.floor((9+c9)/10);
  const row={c7,c8,c9,c10};arithmetic.low_m.push(row);check("M-low-chain-"+c7,c8===0&&c9===0&&c10===0,row);
 }
 const k9=Math.floor(13/10),k10=Math.floor((9+k9)/10);arithmetic.low_k.push({k8:13,low8:0,low9:k9,k9:9,low10:k10});
 check("K-low-chain",k9===1&&k10===1,arithmetic.low_k);
 for(const b8 of[0,1])for(const b9 of[0,1]){
  const holds=9+10*b8===18+b9,row={back8:b8,back9:b9,holds};arithmetic.growing_m.push(row);
  check("M-growing-bits-"+b8+b9,!holds||(b8===1&&b9===1),row);
 }
 for(const b9 of[0,1])for(const b10 of[0,1]){
  const holds=10*(1+b9)===19+b10,row={back9:b9,back10:b10,holds};arithmetic.nongrowing_k.push(row);
  check("K-NG-bits-"+b9+b10,!holds||(b9===1&&b10===1),row);
 }
 check("M-balance-unique",arithmetic.growing_m.filter(x=>x.holds).length===1,arithmetic.growing_m);
 check("K-balance-unique",arithmetic.nongrowing_k.filter(x=>x.holds).length===1,arithmetic.nongrowing_k);
 check("fixed-donor-unused",B.old_fixed_ray.used_in_new_proof===false&&!S.includes("import P196.Direct196Nongrowth.GroupThreeShortCarryBridge"),B.old_fixed_ray.pin);
 check("fixed-donor-scope",B.old_fixed_ray.raw.includes("theorem growing_nine_zero_low_forces_next_back_zero")&&B.old_fixed_ray.raw.includes("have hWalk"),"Fixed-index propagation only.");
 check("no-contradiction-claim",!d.body.includes("GrowingMatchedNineFiniteRay"),B.generic_ray_owner);
 const findings=[
 "Original full27 source/audit and all private helpers are literal; old mathematics was not rerun.",
 "New endpoint preserves the identical 27 names/types/order and returns the entire original result.",
 "F8=0 remains an explicit alternative; positive branch retains SAME M9=K9=9.",
 "Actual M7=3, M8=M9=9 force lowM8=lowM9=lowM10=0.",
 "Growing M9 balance is 9+10*backM8=18+backM9; actual binary bounds force backM9=1.",
 "K8=13 and lowK8=0 force lowK9=lowK10=1.",
 "NG K9 balance with J9=0 is 10*(1+backK9)=19+backK10; actual binary bounds force backK9=1.",
 "All carried bits belong to the same actual pointwise maps; no scalar witness is substituted.",
 "Both index9 equations are explicitly normalized before omega.",
 "No selected, palindrome, tail or ray assumption is added to callers.",
 "The fixed-index donor is custody context only; Root owns generic finite-ray contradiction.",
 "Supplementary arithmetic checks only two bit balances and short low-carry chains; no census was replayed.",
 "Author source/DATA verification only: compilation/replay/native admission pending."
 ];
 return {schema:"p196-high-matched-ports-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:pin(S),audit:pin(A),checks_count:checks.length,checks,findings_count:findings.length,findings,arithmetic,parent_source:B.parent.source.pin,parent_audit:B.parent.audit.pin,complete_types:E.endpoints.map(x=>x.complete_type),native_stages:0,old_census_replayed:false};
}
