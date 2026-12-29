"use strict";
function check(I,H){
 const rows=[],ck=(id,p)=>rows.push({id,pass:!!p});
 const S=I.source,A=I.audit,V=I.inventory;
 ck("exact four public declarations",[...S.matchAll(/^theorem (actual196_\w+)/gm)].map(x=>V.module+"."+x[1]).join("\n")===V.endpoints.join("\n")&&V.endpoints.length===4);
 ck("source has no admitted proof or native decision shortcut",!/\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(S));
 ck("only accepted direct import",S.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal");
 ck("literal reused helper span",I.helper_donor.includes(I.helper_span)&&S.includes(I.helper_span));
 ck("accepted outer-one dependency exact",H(I.accepted_source).sha256===I.dependencies.accepted_dependency.sha256);
 for(const e of V.endpoints){
  const n=e.split(".").pop(),m=new RegExp("^theorem "+n+"([\\s\\S]*?) := by","m").exec(S);
  ck(e+" raw interface",m&&m[1]+" "===V.raw_public_types[e]&&V.full_public_types[e]===V.raw_public_types[e].trim());
  ck(e+" exact imported interface and caller order",A.includes("example"+V.raw_public_types[e]+":= by\n  exact "+e+" "+V.argument_order[e].join(" ")+"\n"));
  ck(e+" two axiom audit commands",S.split("#print axioms "+e+"\n").length===2&&A.split("#print axioms "+e+"\n").length===2);
 }
 ck("public claims retain supplied actual canonical row",V.endpoints.every(e=>V.raw_public_types[e].includes("(hcanon : Canonical (orbit 196 k) d W)")&&V.raw_public_types[e].includes("(hW : 5 ≤ W)")));
 ck("nested bounds use SAME actual predecessor clocks",S.includes("actual196_three_eight_third_le_fifteen (k-1) L p hp hL5 hp0 hp1")&&S.includes("actual196_six_seventeen_third_le_eleven (k-1) L p hp hL5 hp0 hp1"));
 ck("scalar diagnostic contains no failed bound",I.scalar_bounds.length===18&&I.scalar_bounds.every(x=>x.pass));
 return{schema:"p196-thirteen-lowsecond-source-checks-v1",qualification:"Structural/source checks only; no Lean compilation or theorem acceptance.",passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,checks:rows};
}
module.exports={check};
