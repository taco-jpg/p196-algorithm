function check(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();
const P=new Function(I.parser+";return{decl,prop,spine,compact,binders,topAt};")();
const pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const C=[],F=[],add=(id,ok,evidence)=>{C.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);};
const eq=(a,b)=>P.compact(a)===P.compact(b);
const B=I.build_input,O=I.outputs;
for(const k of["foundation","donor","bounds","bounds_audit","one_ray","matched_offset","prior_future"]){
 const v=B[k],p=pin(v.raw);for(const f of["git_blob","bytes","sha256"])add("input-"+k+"-"+f,p[f]===v.pin[f],p[f]);
}
for(const[k,v]of Object.entries(O)){
 const p=pin(v.raw);for(const f of["git_blob","bytes","sha256"])add("output-"+k+"-"+f,p[f]===v.pin[f],p[f]);
 add("output-"+k+"-custody",I.output_custody[k].genuine_read===true&&I.output_custody[k].full_readback===true,"Created blob and whole readback before author checking.");
}
add("saved-builder-pin",pin(I.builder.raw).git_blob===I.builder.pin.git_blob,I.builder.pin);
add("saved-complete-build-input",pin(I.build_input_raw).git_blob===I.build_input_pin.git_blob,I.build_input_pin);
add("whole-build-input-equal",JSON.stringify(JSON.parse(I.build_input_raw))===JSON.stringify(B),"Exact complete builder input is retained.");
add("two-builds",I.build_receipt.whole_equal===true&&I.build_receipt.saved_before_execution===true&&I.build_receipt.runs===2,I.build_receipt);
function block(s,name){const start=s.indexOf("private theorem "+name);if(start<0)throw Error("helper "+name);const tail=s.slice(start);const cut=tail.slice(1).search(/\n(?:private theorem |theorem |#print axioms |end )/);return(cut<0?tail:tail.slice(0,cut+1)).trim();}
for(const key of["older_source","future_source"]){
 const s=O[key].raw;
 for(const n of["back_bit","growing_balance","nongrowing_balance","column_constraints"])
  add(key+"-literal-"+n,block(s,n)===block(B.donor.raw,n),{donor:B.donor.pin.git_blob,bytes:H.utf8(block(s,n)).length});
 for(const option of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])
  add(key+"-"+option,s.includes(option),option);
 add(key+"-no-admissions",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(s),"No admission, unsafe declaration, native_decide, or unsupported bare by_contra.");
}
const specs=[["older",B.older.module,{name:B.older.endpoint,arity:B.older.arity,domain:B.older.domain,result:B.older.result}],
 ...B.future.endpoints.map(e=>["future",B.future.module,e])];
for(const[prefix,module,e]of specs){
 const d=P.decl(O[prefix+"_source"].raw,"theorem "+e.name);
 add(e.name+"-arity",d.names.length===e.arity,{arity:d.names.length,names:d.names});
 add(e.name+"-whole-domain",eq(d.domain,e.domain),d.domain);
 add(e.name+"-whole-result",eq(d.result,e.result),d.result);
 const audit=O[prefix+"_audit"].raw,body="exact "+module+"."+e.name,bi=audit.indexOf(body),ai=audit.lastIndexOf("example : ∀ ",bi),ae=audit.indexOf(" := by",ai);
 add(e.name+"-literal-audit",ai>=0&&bi>ae&&eq(audit.slice(ai+"example : ∀ ".length,ae),e.domain+", "+e.result),audit.slice(ai,bi+body.length));
 add(e.name+"-audit-axioms",audit.includes("#print axioms "+module+"."+e.name),module+"."+e.name);
 add(e.name+"-source-axioms",O[prefix+"_source"].raw.includes("#print axioms "+e.name),e.name);
 const meta=JSON.parse(O[prefix+"_metadata"].raw),me=meta.endpoints.find(x=>x.name===e.name);
 add(e.name+"-metadata",me&&me.arity===e.arity&&eq(me.complete_type,"∀ "+d.domain+", "+d.result),me);
}
add("three-endpoints-sixty-six-arguments",specs.length===3&&specs.reduce((a,x)=>a+x[2].arity,0)===66,{endpoints:3,arities:specs.map(x=>x[2].arity)});
const old=P.decl(O.older_source.raw,"theorem "+B.older.endpoint),s=O.older_source.raw;
add("older-result-thirteen-fields",P.spine(P.prop(old.result)).length===13,P.spine(P.prop(old.result)).map(x=>x.raw));
for(const [id,fragment]of[
 ["room-is-next-only","(hRoom : i+1<N)"],
 ["same-global-growing-map","(hMK : ∀ r, r<N → nextColumns m N r=k r)"],
 ["matched-seven-actual-back","m i=7+9*backCarry m N i ∧ carry m (i+1)=backCarry m N i"],
 ["low-0100","carry k (i+1)=0 ∧ carry j (i+1)=1 ∧ carry c (i+1)=0 ∧ carry b (i+1)=0"],
 ["back-111","backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=1"],
 ["current-four-plus-actual-bit","f i=4+backCarry b (N+1) (i+1)"]])
 add(id,P.compact(old.domain).includes(P.compact(fragment)),fragment);
add("no-future-room-premise",!P.compact(old.domain).includes("i+2<N"),"The stricter room is derived in the result.");
add("bound-ten-existing",s.includes("OlderHighAdjacentBounds.growing_next_bound_of_matched_previous\n    m k N i 7")&&s.includes("change k (i+1)+backCarry m N i≤17 at hBound"),B.bounds.pin.git_blob);

for(const label of["hK","hJ","hC","hB","hM1","hM2","hK2"])add("normalized-"+label,new RegExp(" at "+label+"(?:\\n|$)").test(s),"Typed next-index normalization before omega: "+label);
for(const label of["hKEq","hJEq","hCEq","hBEq","hMEq","hMEq2"])add("normalized-balance-"+label,s.includes(" at "+label),"Actual column balance with normalized indices.");
for(const fragment of["have hJLowAfter : carry j (i+2)=1","have hJLower : 14≤j (i+1)","have hKNext : k (i+1)=17","have hMBack : backCarry m N i=0","have hMNext : m (i+1)=9","have hMBackAfter : backCarry m N (i+2)=1","have hJFourteen : j (i+1)=14","have hCExact : c (i+1)=9+backCarry j (N+1) (i+2)"])
 add("analytic-"+fragment,s.includes(fragment),fragment);
add("terminal-reflection-room",s.includes("have hEnd : backCarry m N N=0")&&s.includes("simp only [backCarry,Nat.sub_self,carry]")&&s.includes("rw [hAt] at hMBackAfter"),"Boundary equality contradicts reflected carry1, deriving i+2<N.");
const ray=P.decl(B.one_ray.raw,"theorem growing_matched_nine_ray_impossible");
add("existing-ray-fourteen",ray.names.length===14,{source:B.one_ray.pin,header:ray.header});
add("same-ray-application",P.compact(s).includes(P.compact("m k N (i+2) hm hk hMG hMK hFurther hMNine hKNine hMLowAfter hMBackAfter hOne")),"SAME m/k/N/map; actual low0/back1/back1 at i+2.");
add("ray-only-one-call",(s.match(/GrowingMatchedNineFiniteRay\.growing_matched_nine_ray_impossible/g)||[]).length===1,"No recreated finite-ray proof.");
add("post-ray-reflected-zero",s.includes("have hKBackAfter : backCarry k (N+1) (i+2)=0"),"The ray removes backKafter1.");
add("both-five-four-implications",P.spine(P.prop(old.result)).slice(-2).every(x=>x.kind==="arrow"),"Both current values remain guarded.");
const derived=[
 {c:9,b:9,fc:4,fn:18,jb:0,cb:1,bb:0,bc:0,cl:0},
 {c:9,b:9,fc:5,fn:9,jb:0,cb:1,bb:1,bc:1,cl:0},
 ...[0,1].flatMap(cb=>[0,1].map(bb=>({c:10,b:cb,fc:4,fn:2*cb+bb,jb:1,cb,bb,bc:0,cl:1})))
];
for(const[x,z]of derived.entries()){
 add("derived-row-"+x+"-KJ",14+20===34,"K17/low0/back1 emits J14 with nextlow1/back0.");
 add("derived-row-"+x+"-JC",z.c+20===29+z.jb,z);
 add("derived-row-"+x+"-CB",z.b+10*(z.cl+1)===2*z.c+z.cb,z);
 add("derived-row-"+x+"-BF",z.fn+10*z.bc===2*z.b+z.bb,z);
 add("derived-row-"+x+"-reflected",10<=z.c+z.cb&&z.c+z.cb<=19&&10*z.bc<=z.b+z.bb&&z.b+z.bb<=10*z.bc+9,z);
 add("derived-row-"+x+"-result",z.fc===5?z.c===9&&z.b===9&&z.fn===9:z.fn===18||(z.c===10&&z.fn<=3),z);
}

const grow=P.decl(O.future_source.raw,"theorem three_growing_five_nine_large_next");
add("three-growth-ten-results",P.spine(P.prop(grow.result)).length===10,grow.result);
for(const fragment of["have hPrevious : i+1-1=i","have hAExact : a (i+1)=14+backCarry f L (i+1)","have hEExact : e (i+1)=13+backCarry f L (i+1)","have hDExact : d (i+1)=12+backCarry f L (i+1)"])
 add("future-explicit-"+fragment,O.future_source.raw.includes(fragment),fragment);
for(const beta of[0,1]){
 const a=14+beta,e=13+beta,d=12+beta;
 add("future-"+beta+"-FA",a===9+5+beta,{a,beta});
 add("future-"+beta+"-AE",e+10===a+8+1,{a,e});
 add("future-"+beta+"-ED",d+20===e+17+1+1,{e,d});
 add("future-"+beta+"-actual-low-back",Math.floor(a/10)===1&&Math.floor(e/10)===1&&12<=d&&d<=13,{a,e,d});
}
const upper=P.decl(O.future_source.raw,"theorem nongrowing_one_zero_zero_backs_upper");
add("upper-exact-low10",["(hDLow : carry d i=1)","(hULow : carry u i=0)"].every(x=>P.compact(upper.domain).includes(P.compact(x))),upper.domain);
add("upper-reflected100",["(hDBack : backCarry d L i=1)","(hUBack : backCarry u L i=0)","(hRBack : backCarry r L i=0)"].every(x=>P.compact(upper.domain).includes(P.compact(x))),"The first reflected carry is1; this differs from the older zero-zero-zero bound.");
add("upper-four-results",P.spine(P.prop(upper.result)).length===4,upper.result);
for(const fragment of["have hDNextLow : carry d (i+1)=1","have hUSmall : u i≤9","have hRSmall : r i≤9","have hUUpper : u i≤4","have hDUpper : d i≤11"])
 add("upper-step-"+fragment,O.future_source.raw.includes(fragment),fragment);
add("upper-U-inequality",2*5>9,"R≤9 and R=2U+afterBackU imply U≤4.");
add("upper-D-inequality",2*12+1>4+20,"U≤4 and U+20=2D+1+afterBackD imply D≤11.");
add("growth-upper-disjoint",12>11,"The actual application requires these derived ports on SAME D15; it is not asserted in these generic modules.");
const offset=P.decl(B.matched_offset.raw,"theorem physical_matched_growing_offset");
add("existing-offset-fourteen",offset.names.length===14,{source:B.matched_offset.pin,header:offset.header});
add("offset-complement-two-seven",2+7===9,"Actual attachment will use the existing matched offset at14; no new offset proof.");
for(const id of["next_column_overflow_interior","next_column_no_overflow","carry_bounded","column_equation","back_column_equation","output_bounded"])
 add("Foundation-public-"+id,new RegExp("(?:theorem|def)\\s+"+id+"\\b").test(B.foundation.raw),B.foundation.pin.git_blob);
add("older-imports-exact",JSON.stringify(O.older_source.raw.match(/^import .*$/gm))===JSON.stringify(B.older.imports.map(x=>"import "+x)),B.older.imports);
add("future-Foundation-only",JSON.stringify(O.future_source.raw.match(/^import .*$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]),B.future.imports);
add("plan-does-not-claim-actual",B.plan.native===0&&B.plan.no_census===true&&B.plan.current_actual==="fefaa00819f2ff9531fae5da3ddfd6c6a3e3363b",B.plan);
F.push(
 "All three complete public statements and imported audits are retained literally.",
 "The explicit domain arities are28,20,18, totaling66 arguments.",
 "Four private Foundation consequences are copied literally from the held da1ab source.",
 "The growing-next bound is reused at base7 rather than reproved.",
 "J lower14 and K upper17 force K17 and the previous M base7.",
 "Actual M reflected carry at i+2 derives strict interior room before the ray.",
 "Only the existing low0/back1/back1 finite ray is applied; no mixed phase is used.",
 "Six derived output rows illustrate the proved branches; they are not a completeness census or symmetric models.",
 "Fcurrent5 forces Fnext9; Fcurrent4 retains Fnext18 and Fnext0..3.",
 "The three-growing point keeps the actual F reflected bit free.",
 "The new nongrowing bound has reflected ports100 and is distinct from the old000 supplier.",
 "The contradiction Dnext≥12 versusDnext≤11 needs SAME actual-row attachment, still separate.",
 "No terminal palindrome guard or actual196 occurrence is asserted by these generic leaves.",
 "No host, native compiler, provider-original, ref mutation, or old producer execution occurred.",
 "This author check is not independent review or Lean compilation.");
return {schema:"p196-nine-arm-four-five-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",independent:false,
 checks:C.length,findings:F.length,check_results:C,finding_results:F,outputs:Object.fromEntries(Object.entries(O).map(([k,v])=>[k,v.pin])),
 builder:I.builder.pin,build_input:I.build_input_pin,derived_arithmetic_rows:derived,native:0};
}
