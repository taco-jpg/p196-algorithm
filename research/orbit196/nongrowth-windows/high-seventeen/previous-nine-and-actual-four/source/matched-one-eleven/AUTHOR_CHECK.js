function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact};")(),checks=[];
function ok(n,v,d){if(!v)throw Error("FAILED "+n+(d===undefined?"":" "+JSON.stringify(d)));checks.push({name:n,pass:true,...(d===undefined?{}:{detail:d})});}
function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(n,x){const a=pin(x.raw);for(const k of["git_blob","bytes","sha256"])ok("whole-"+n+"-"+k,a[k]===x.pin[k]);}
for(const[k,x]of Object.entries(O))vp(k,x);
for(const[k,x]of Object.entries({foundation:I.foundation,donor:I.helperDonor,admission:I.helperDonorAdmission,older69:I.olderBound}))vp(k,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),a=P.decl(O.audit.raw,"example"),s=P.decl(O.source.raw,"private theorem one_eleven_scalar");
ok("exact-public-body",O.source.raw.includes(I.public));
ok("full9-only-public",d.names.length===9&&(O.source.raw.match(/^theorem /gm)||[]).length===1);
ok("all-six-fields",P.spine(P.prop(d.result)).length===6);
ok("current-output-eleven",d.groups.at(-1).type==="nextColumns q L i=11");
ok("exact-matched-base-one",P.compact(d.groups.at(-2).type)===P.compact("q (i-1)=1+9*h ∧ carry q i=h ∧ backCarry q L (i-1)=h"));
ok("room-current-only",P.compact(d.groups.find(g=>g.names.includes("hRoom")).type)===P.compact("0<i ∧ i<L"));
ok("no-next-strict-room-required",!d.domain.includes("i+1<L")&&!d.domain.includes("i + 1 < L"));
ok("single-Foundation-import",(O.source.raw.match(/^import /gm)||[]).length===1&&O.source.raw.startsWith("import P196.Foundations.LychrelDigitSums\n"));
const hb=I.helpers.slice(0,I.helpers.indexOf("private theorem growing_balance")),hg=I.helpers.slice(I.helpers.indexOf("private theorem growing_balance"));
ok("back-bit-literal",I.helperDonor.raw.includes(hb)&&O.source.raw.includes(hb));
ok("growing-balance-literal",I.helperDonor.raw.includes(hg)&&O.source.raw.includes(hg));
ok("no-ray-proof-or-call",!d.body.includes("ray_impossible")&&!O.source.raw.includes("import P196.Direct196Nongrowth.GrowingMatchedNine"));
ok("new-scalar-full14",s.names.length===14&&P.spine(P.prop(s.result)).length===5);
const need=[
"growing_balance q L i hq hRoom.1 hRoom.2 hGrow",
"rw [hOutput] at hBalance",
"11+10*carry q (i+1)=q i+1+backCarry q L i",
"column_equation q i",
"rw [hLow] at hColumn",
"hq.2.2.1 i hRoom.2",
"back_bit q L i hq",
"back_bit q L (i+1) hq",
"back_column_equation q L i hq.2.2.2.1 hRoom.2",
"backOutput q L i+10*backCarry q L i =\n    q i+backCarry q L (i+1)",
"backOutput q L i≤9 := output_bounded q (L-1-i)",
"output_bounded q i",
"one_eleven_scalar (q i) (backCarry q L i) (backCarry q L (i+1))\n      (carry q (i+1)) h (output q i)\n      hBound hBit hNextBit (by omega) (by omega) hGrowing hColumn hOutBound",
"exact ⟨hZero,hNine,hLow.trans hZero,hLowNext,hBack,hBackNext⟩"];
need.forEach((t,i)=>ok("exact-physical-binding-"+i,d.body.includes(t)));
for(const n of ["column_equation","back_column_equation","output_bounded","carry_bounded","next_column_overflow_interior"])ok("Foundation-API-"+n,I.foundation.raw.includes("theorem "+n));
ok("scalar-current-value-bound",P.compact(s.groups.find(g=>g.names.includes("hv")).type)==="v≤18");
ok("scalar-two-reflected-bounds",P.compact(s.groups.find(g=>g.names.includes("hb")).type)==="b≤1"&&P.compact(s.groups.find(g=>g.names.includes("hbn")).type)==="bn≤1");
ok("scalar-growing-balance",P.compact(s.groups.find(g=>g.names.includes("hGrow")).type)==="11+10*n=v+1+b");
ok("scalar-column-balance",P.compact(s.groups.find(g=>g.names.includes("hColumn")).type)==="o+10*n=v+h");
ok("scalar-output-bound",P.compact(s.groups.find(g=>g.names.includes("hOutput")).type)==="o≤9");
ok("scalar-physical-reflected-low",P.compact(s.groups.find(g=>g.names.includes("hBackLow")).type)==="10*b≤v+bn");
ok("scalar-six-Nat-variables",s.groups[0].names.join(",")==="v,b,bn,n,h,o"&&s.groups[0].type==="Nat");
const vectors={g:[-1,-1,0,10,0,0,10],c:[-1,0,0,10,-1,1,0],vBound:[1,0,0,0,0,0,-18],bBound:[0,1,0,0,0,0,-1],bnBound:[0,0,1,0,0,0,-1],out:[0,0,0,0,0,1,-9],backLow:[-1,10,-1,0,0,0,0],hNat:[0,0,0,0,-1,0,0],nZero:[0,0,0,1,0,0,0],vNine:[1,0,0,0,0,0,-9],bOne:[0,1,0,0,0,0,-1],hZero:[0,0,0,0,1,0,0]};
const combination=terms=>terms.reduce((a,[name,coef])=>a.map((v,i)=>v+coef*vectors[name][i]),Array(7).fill(0));
function cert(name,terms,target){const out=combination(terms);ok("universal-affine-"+name,JSON.stringify(out)===JSON.stringify(target),{variable_order:["v","b","bn","n","h","o","constant"],terms,polynomial:out});vectors[name]=out;}
cert("tenNAtMostNine",[["g",1],["vBound",1],["bBound",1]],[0,0,0,10,0,0,-9]);
ok("integer-Nat-rounding-for-n-zero",Math.floor(9/10)===0&&10>0);
cert("vPlusHAtMostNine",[["out",1],["c",-1],["nZero",10]],[1,0,0,0,1,0,-9]);
cert("vAtLeastNine",[["bBound",1],["g",1],["nZero",-10]],[-1,0,0,0,0,0,9]);
cert("vAtMostNine",[["vPlusHAtMostNine",1],["hNat",1]],[1,0,0,0,0,0,-9]);
cert("hAtMostZero",[["vPlusHAtMostNine",1],["vNine",-1]],[0,0,0,0,1,0,0]);
cert("bEqualsOne",[["g",1],["vNine",1],["nZero",-10]],[0,-1,0,0,0,0,1]);
cert("bnAtLeastOne",[["backLow",1],["vNine",1],["bOne",-10]],[0,0,-1,0,0,0,1]);
cert("outputEqualsNine",[["c",1],["vNine",1],["hZero",1],["nZero",-10]],[0,0,0,0,0,1,-9]);
ok("Nat-nonnegative-h-and-n",s.groups[0].type==="Nat");
ok("v-and-bn-opposite-bounds",vectors.vAtLeastNine.every((x,i)=>x===-vectors.vAtMostNine[i])&&vectors.bnAtLeastOne.every((x,i)=>x===-vectors.bnBound[i]));
ok("all-five-scalar-results-returned",P.compact(s.result)==="h=0∧v=9∧n=0∧b=1∧bn=1");
ok("no-numerical-case-enumeration",!s.body.includes("interval_cases")&&!s.body.includes("native_decide"));
ok("audit-full-domain-and-result",a.domain===d.domain&&P.compact(a.result)===P.compact(d.result));
ok("audit-all9-applied",a.body.includes("exact "+I.module+"."+I.endpoint+" "+d.names.join(" ")));
ok("one-source-and-audit-axiom-query",(O.source.raw.match(/^#print axioms /gm)||[]).length===1&&(O.audit.raw.match(/^#print axioms /gm)||[]).length===1);
ok("no-assumption-or-proof-shortcut",!/\bsorry\b|\badmit\b|\baxiom\b/.test(d.body)&&!O.source.raw.includes("native_decide"));
const meta=JSON.parse(O.metadata.raw);
ok("metadata-exact9",meta.endpoints[0].arity===9&&meta.endpoints[0].header===d.header);
ok("not-an-actual-wrapper",meta.actualAttachment===false&&meta.rayApplied===false);
ok("no-execution-or-producer",I.native===0&&I.host===0&&I.oldSuiteReplay===0&&I.newEnumeration===0);
const findings=[
"The new Foundation-only endpoint has exactly9 explicit arguments and6 exact carry conclusions.",
"Both helper bodies are literal copies of the held admitted one-ray source; the new module does not import or apply that ray.",
"All previous/current matched carries remain correlated through the single actual h parameter.",
"The growing balance reduces to11+10n=v+1+b; the lower column remains o+10n=v+h.",
"Eight explicit affine combinations plus one Nat rounding step verify the scalar implication for all Nat inputs without enumeration.",
"The reflected next bit is bounded through Foundation even at i+1=L; no stronger room is inserted.",
"The endpoint forces h0/current coefficient9/current and next lower0/current and next reflected1.",
"The public result makes no claim about a following output or another row's reflected bit.",
"The intended i20 actual use is conditional K20eleven under the retained base-one matched M19 relation.",
"Root's separate stronger14 will supply the later K21 reflected-zero conclusion; no overlapping shifted proof is authored here.",
"The complete9-argument audit is applied and all original assumptions remain explicit.",
"Source remains uncompiled; no actual branch closure, producer replay or native execution is claimed."
];
return{schema:"p196-one-eleven-full9-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:pin(O.source.raw),audit:pin(O.audit.raw),module:I.module,endpoint:I.endpoint,arity:9,check_count:checks.length,findings_count:findings.length,checks,findings,affineCertificates:8,natRoundingSteps:1,sourceCorrections:0,native:0,host:0,oldSuiteReplay:0,newEnumeration:0,rayApplied:false};
}
