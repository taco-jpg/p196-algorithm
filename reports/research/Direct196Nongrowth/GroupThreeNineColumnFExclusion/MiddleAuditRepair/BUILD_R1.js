function buildFOneAZero(I){
const {H,U}=new Function(I.utils+"return {H,U};")();
const checks=[],ck=(n,v)=>{checks.push({name:n,passed:!!v});if(!v)throw new Error(n);};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const list=(q,n)=>"["+Array.from({length:n},(_,i)=>q+" "+i).join(", ")+"]";
const nums=a=>"["+a.join(", ")+"]";
function extract(a){return a.map((v,i)=>"  have hq"+i+" : q "+i+" = "+v+" := by\n    have he := congrArg (fun xs : List Nat => xs["+i+"]?.getD 0) hPrefix\n    exact he\n").join("");}
function lows(a){let s="  have hl0 : carry q 0 = 0 := rfl\n";for(let i=1;i<a.length;i++)s+="  have hl"+i+" : carry q "+i+" = "+a[i]+" := by\n    change (q "+(i-1)+" + carry q "+(i-1)+") / 10 = "+a[i]+"\n    rw [hq"+(i-1)+", hl"+(i-1)+"]\n";return s;}
function backs(a,top){let s="";for(let i=top;i>=0;i--)s+="  have hb"+i+" : backCarry q L "+i+" = "+a[i]+" := by\n    simpa only [hq"+i+", hb"+(i+1)+"] using back_step q L "+i+" ha (by omega)\n";return s;}
function frameE(){
 const E=I.e;
 let s="private theorem free_e_prefix (q : Nat → Nat) (L : Nat)\n    (ha : Admissible L q) (hRoom : 9 ≤ L)\n    (hPrefix : "+list("q",9)+" = "+nums(E.prefix)+") :\n    carry q L = 1 ∧\n    "+list("nextColumns q L",8)+" = "+nums(E.next)+" ∧\n    nextColumns q L 8 = 15 + backCarry q L 8 := by\n";
 s+=extract(E.prefix)+lows(E.low);
 s+="  have hb8Bound := back_bit q L 8 ha\n  have hb7 : backCarry q L 7 = 0 := by\n    have he := back_step q L 7 ha (by omega)\n    rw [hq7] at he\n    omega\n"+backs(E.back_fixed,6);
 s+="  have hGrow : carry q L = 1 := by\n    simpa only [backCarry, Nat.sub_zero] using hb0\n";
 for(let i=0;i<8;i++)s+="  have hn"+i+" : nextColumns q L "+i+" = "+E.next[i]+" := by\n    have he := "+(i===0?"next_column_overflow_outer q L (by omega) hGrow":"growing_balance q L "+i+" ha (by omega) (by omega) hGrow")+"\n    omega\n";
 s+="  have hn8 : nextColumns q L 8 = 15 + backCarry q L 8 := by\n    have he := growing_balance q L 8 ha (by omega) (by omega) hGrow\n    omega\n  refine ⟨hGrow, ?_, hn8⟩\n  simp only ["+Array.from({length:8},(_,i)=>"hn"+i).join(", ")+"]\n";
 return s;
}
function frameD(){
 const D=I.d;
 let s="private theorem free_d_prefix (q : Nat → Nat) (L : Nat)\n    (ha : Admissible L q) (hRoom : 9 ≤ L)\n    (hPrefix : "+list("q",8)+" = "+nums(D.prefix)+")\n    (h8lo : 15 ≤ q 8) (h8hi : q 8 ≤ 16) :\n    carry q L = 0 ∧\n    "+list("nextColumns q L",8)+" = "+nums(D.next)+" ∧\n    (10 ≤ nextColumns q L 8 ∧ nextColumns q L 8 ≤ 13) := by\n";
 s+=extract(D.prefix)+lows(D.low);
 s+="  have hl9 : carry q 9 = 1 := by\n    change (q 8 + carry q 8) / 10 = 1\n    rw [hl8]\n    omega\n  have hb9Bound := back_bit q L 9 ha\n  have hb8 : backCarry q L 8 = 1 := by\n    have he := back_step q L 8 ha (by omega)\n    omega\n"+backs(D.back_fixed,7);
 s+="  have hGrow : carry q L = 0 := by\n    simpa only [backCarry, Nat.sub_zero] using hb0\n";
 for(let i=0;i<8;i++)s+="  have hn"+i+" : nextColumns q L "+i+" = "+D.next[i]+" := by\n    have he := nongrowing_balance q L "+i+" ha (by omega) hGrow\n    omega\n";
 s+="  have hn8 : 10 ≤ nextColumns q L 8 ∧ nextColumns q L 8 ≤ 13 := by\n    have he := nongrowing_balance q L 8 ha (by omega) hGrow\n    constructor <;> omega\n  refine ⟨hGrow, ?_, hn8⟩\n  simp only ["+Array.from({length:8},(_,i)=>"hn"+i).join(", ")+"]\n";
 return s;
}
ck("parent source pin",eq(H.textPin(I.parent_source),I.parent_source_pin));
ck("Foundation source identity",H.textPin(I.foundation.body).git_blob===I.foundation.source);
ck("Foundation actual module",I.foundation.module==="P196.Foundations.LychrelDigitSums");
ck("current full7 source pin",eq(H.textPin(I.supplier.source),I.supplier.source_pin));
ck("current full7 audit pin",eq(H.textPin(I.supplier.audit),I.supplier.audit_pin));
const helperNames=Object.keys(I.helpers);
ck("nine literal helper copies",helperNames.length===9);
for(const n of helperNames){ck(n+" body exact",U.decl(I.parent_source,n)===I.helpers[n]);ck(n+" body pin",eq(H.textPin(I.helpers[n]),I.helper_pins[n]));}
for(const [name,X]of [["E",I.e],["D",I.d]])for(let i=1;i<X.low.length;i++)ck(name+" low"+i,Math.floor((X.prefix[i-1]+X.low[i-1])/10)===X.low[i]);
ck("E variable back7 interval",Math.floor((I.e.prefix[7]+0)/10)===0&&Math.floor((I.e.prefix[7]+1)/10)===0);
for(let i=6;i>=0;i--)ck("E back"+i,Math.floor((I.e.prefix[i]+I.e.back_fixed[i+1])/10)===I.e.back_fixed[i]);
ck("E growing outer",I.e.prefix[0]+1-10*I.e.low[1]===I.e.next[0]);
for(let i=1;i<8;i++)ck("E output"+i,I.e.prefix[i]+I.e.prefix[i-1]+I.e.low[i]+I.e.back_fixed[i]-10*(I.e.low[i+1]+I.e.back_fixed[i-1])===I.e.next[i]);
ck("E eighth affine constant",I.e.prefix[8]+I.e.prefix[7]+I.e.low[8]-10*(I.e.low[9]+I.e.back_fixed[7])===15);
ck("D variable low9 interval",Math.floor((I.d.q8_range[0]+I.d.low[8])/10)===1&&Math.floor((I.d.q8_range[1]+I.d.low[8])/10)===1);
ck("D variable back8 interval",Math.floor((I.d.q8_range[0]+0)/10)===1&&Math.floor((I.d.q8_range[1]+1)/10)===1);
for(let i=7;i>=0;i--)ck("D back"+i,Math.floor((I.d.prefix[i]+I.d.back_fixed[i+1])/10)===I.d.back_fixed[i]);
for(let i=0;i<8;i++)ck("D output"+i,2*I.d.prefix[i]+I.d.low[i]+I.d.back_fixed[i+1]-10*(I.d.low[i+1]+I.d.back_fixed[i])===I.d.next[i]);
ck("D eighth whole affine range",2*I.d.q8_range[0]+I.d.low[8]+0-10*(I.d.low9+I.d.back_fixed[8])===10&&2*I.d.q8_range[1]+I.d.low[8]+1-10*(I.d.low9+I.d.back_fixed[8])===13);
const module="P196.Direct196Nongrowth.GroupThreeFOneAZeroFuture",name="f_back_one_a_back_zero_future";
const prelude="import P196.Foundations.LychrelDigitSums\nimport P196.Direct196Nongrowth.GroupThreeUNineFuture\n\nnamespace "+module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 4000\nset_option maxHeartbeats 8000000\n\n";
const e=frameE(),d=frameD(),decl=I.public_head+I.public_proof;
const source=prelude+Object.values(I.helpers).join("\n")+"\n"+e+"\n"+d+"\n"+decl+"\n#print axioms "+name+"\nend "+module+"\n";
const sig=U.signature(source,name),supplier=U.signature(I.supplier.source,"u_eight_prefix_bounded_ninth_forces_thirteen");
ck("public full8",sig.names.length===8);
ck("supplier exact full7",eq(supplier.names,["u","L","hu","hL","hp","h8lo","h8hi"]));
ck("single current scalar call",(I.public_proof.match(/u_eight_prefix_bounded_ninth_forces_thirteen/g)||[]).length===1);
ck("copied four width proofs",I.public_proof.includes(I.width_block));
ck("exact caller names",eq(sig.names,["f","L","hf","hL","hp","h4","hFBack6","hABack7"]));
ck("actual two backward cuts",sig.binderText.includes("backCarry f L 6 = 1")&&sig.binderText.includes("backCarry (nextColumns f L) (L + 1) 7 = 0"));
ck("no cut or high-exit caller",!/\bcut\b|\bhExit\b|\bFullProfiledRun\b/.test(sig.binderText));
ck("width13 symmetry exclusion",I.public_proof.includes("(hf0.symm.trans (hs.trans hf12))")&&I.public_proof.includes("have hL14 : 14 ≤ L"));
ck("both F4 choices preserved",I.public_proof.includes("frame_F86 f L")&&I.public_proof.includes("frame_F176 f L"));
ck("F and A fixed-nine transport",I.public_proof.includes("back_nines f L 6 13")&&I.public_proof.includes("back_nines a (L + 1) 7 13"));
ck("actual A boundary input",I.public_proof.includes("exact he.symm.trans hABack7"));
ck("actual four normalization bridges",(I.public_proof.match(/NormalizationBridge.admissible_next/g)||[]).length===4);
ck("E8 reflected bit remains free",e.includes("nextColumns q L 8 = 15 + backCarry q L 8"));
ck("D9 reflected bit remains free",d.includes("have hb9Bound := back_bit q L 9 ha")&&!d.includes("backCarry q L 9 ="));
ck("three SAME iterates",I.public_proof.includes("hSameU : iterPairs f L 4")&&I.public_proof.includes("hSameQ : iterPairs f L 6")&&I.public_proof.includes("hSameS : iterPairs f L 7"));
ck("no proof placeholders",!/\bsorry\b|\badmit\b|\bunsafe\b|\baxiom\b/.test(source));
ck("one full public endpoint",(source.match(/^theorem /gm)||[]).length===1);
const fullType="∀ "+sig.binderText.trim()+",\n    "+sig.returnType.trim();
const audit="import "+module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\nexample"+sig.binderText+":\n    "+sig.returnType+" := @"+module+"."+name+" "+sig.names.join(" ")+"\n\n#print axioms "+module+"."+name+"\n";
const af=audit.replace(/^example\b/m,"theorem audit_endpoint").replace(" := @"," := by\n  exact @");
ck("complete literal audit binder",U.signature(af,"audit_endpoint").binderText===sig.binderText);
ck("complete literal audit result",U.signature(af,"audit_endpoint").returnType===sig.returnType);
ck("explicit audit application includes all eight arguments",audit.includes(" := @"+module+"."+name+" "+sig.names.join(" ")+"\n"));
const meta={schema:"p196-f-one-a-zero-endpoints-v1",module,source_path:"GroupThreeFOneAZeroFuture.lean.txt",audit_path:"ImportedAudit.lean.txt",source:H.textPin(source),audit:H.textPin(audit),imports:["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GroupThreeUNineFuture"],full_endpoints:1,endpoints:[{name,fully_qualified_name:module+"."+name,arguments:8,argument_names:sig.names,complete_type:fullType}],status:"SOURCE_ONLY; PEER_AND_NATIVE_PENDING"};
const provenance={schema:"p196-f-one-a-zero-provenance-v1",parent_source:I.parent_source_pin,helpers:I.helper_pins,literal_copies:helperNames,private_free_e:H.textPin(e),private_free_d:H.textPin(d),public_declaration:H.textPin(decl),foundation_source:I.foundation.source,supplier_source:I.supplier.source_pin,supplier_audit:I.supplier.audit_pin,supplier_header:U.signature(I.supplier.source,"u_eight_prefix_bounded_ninth_forces_thirteen").source_type,peer_context:I.peer_context,supplier_new_full7_status:I.supplier.new_full7_status};
const findings=[
"New full8 branch keeps arbitrary admissible F and the exact fixed thirteen-column prefix.",
"F4 may be8 or17; no midpoint, long interval, exit-threshold or actual196 premise is added.",
"The two branch cuts are actual backF6=1 and actual backA7=0 at width L+1.",
"Width13 is internally impossible by F symmetry at0/12; copied frames use derived width>=14.",
"Nine helper bodies retain exact reviewed provenance, including three fixed F/A frames.",
"Only finite fixed F/A nine windows transport the given reflected cuts to13.",
"The E reflected bit at8 remains arbitrary; D8 equals15 plus that actual bit.",
"The D reflected bit at9 remains arbitrary; U8+20 equals2*D8 plus that actual bit.",
"Affine interval bounds prove10<=U8<=13 without choosing either free bit.",
"Four normalization bridges identify the actual SAME U fourth iterate.",
"One unchanged public full7 call supplies SAME Q prefix7 and S6=13.",
"The complete literal audit checks eight arguments and every U/Q/S field.",
"Validation evaluates fixed identities and monotone interval endpoints, not a model search or old census.",
"Parent reviews are referenced without replay; source-only and native elaboration pending."
];
const report={schema:"p196-f-one-a-zero-author-review-v1",passed:checks.every(x=>x.passed),checks,findings,source:H.textPin(source),audit:H.textPin(audit),full_endpoints:1,arguments:[8],new_public_endpoint:meta.endpoints[0],peer_context:I.peer_context,supplier_status:I.supplier.new_full7_status,actions:{native:0,host:0,provider_original:0,ref:0,old_producer:0,old_census:0,model_search:0}};
return{source,audit,metadata:U.json(meta),provenance:U.json(provenance),report:U.json(report)};
}
