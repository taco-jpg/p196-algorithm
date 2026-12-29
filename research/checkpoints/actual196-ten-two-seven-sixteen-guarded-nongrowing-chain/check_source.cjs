"use strict";
function checkSource(input,H){
 const rows=[];const ck=(name,ok)=>rows.push({name,pass:!!ok});
 const {source,audit,donor,fiveSource,expectedType,module,endpoint}=input;
 const short=endpoint.slice(endpoint.lastIndexOf(".")+1),start=source.indexOf("theorem "+short)+"theorem ".length+short.length,end=source.indexOf(":= by",start);
 const raw=source.slice(start,end),astart=audit.indexOf("example")+"example".length,aend=audit.indexOf(":=",astart),araw=audit.slice(astart,aend);
 ck("single complete public endpoint",source.split("\ntheorem ").length-1===1);
 ck("exact full source type",raw==="\n"+expectedType);
 ck("exact full imported audit type",araw===raw);
 ck("eleven exact supplied arguments",audit.includes(endpoint+"\n    k W d b hcanon hW hb h0 h1 h2 hbranch"));
 ck("explicit essential disjunctive guard",raw.includes("(hbranch : b = 1 ∨ columnSum d W 3 ≤ 2)"));
 ck("same first actual predecessor",raw.includes("Canonical (orbit 196 (k-1)) p W"));
 ck("same second actual predecessor",raw.includes("Canonical (orbit 196 ((k-1)-1)) q W"));
 ck("both complete pointwise joins",(raw.match(/∀ i : Nat, i < W →/g)||[]).length===2);
 ck("both nongrowth and exact width",(raw.match(/nextWidth \(columnSum [pq] W\) W = W/g)||[]).length===2&&(raw.match(/carry \(columnSum [pq] W\) W = 0/g)||[]).length===2);
 ck("all correlated carry vectors",["[0,0,0,0]","[0,0,0,1-b]","[0,0,1,1]","[0,1,1,b]"].every(x=>raw.includes(x)));
 ck("no forbidden proof escape",!(/\b(sorry|admit|axiom|native_decide)\b/.test(source)));
 ck("source and audit axiom commands",source.includes("#print axioms "+short)&&audit.includes("#print axioms "+endpoint));
 ck("accepted cover called",source.includes("Direct196Nongrowth.FiveSmallIncoming.five_small_incoming_cover\n    p L ha hL h0 (Or.inr (Or.inl h1))"));
 ck("accepted cover signature held",fiveSource.includes("theorem five_small_incoming_cover")&&fiveSource.includes("namespace Direct196Nongrowth.FiveSmallIncoming"));
 const a=donor.indexOf("private def NgCell"),b=donor.indexOf("private theorem ng_zero_one_three");
 ck("complete twelve-helper donor region literal",a>=0&&b>a&&source.includes(donor.slice(a,b)));
 ck("no extra imports",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.FiveSmallIncoming"]));
 ck("strict elaboration settings",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
 ck("correct unresolved-case disclosure",source.includes("The third7/large-fourth case remains open."));
 return {schema:"p196-guarded-ten-two-source-checks-v1",status:rows.every(x=>x.pass)?"SOURCE_CHECK_PASS_NATIVE_PENDING":"FAILED",passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,checks:rows,source:H(source),audit:H(audit),raw_type:H(raw),scope:"Current whole source/API/literal reuse checks only; no Lean execution, no old proof/scalar replay."};
}
module.exports={checkSource};
