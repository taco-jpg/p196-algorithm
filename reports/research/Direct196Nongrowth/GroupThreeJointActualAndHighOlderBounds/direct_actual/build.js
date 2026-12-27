"use strict";
function build(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(input.parser+";return {decl};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const pre=input.imports.map(x=>"import "+x).join("\n")+"\n\n"+
  "/-! SOURCE_ONLY_UNCOMPILED. The same canonical F and future palindrome supply every guard of the same seventh iterate. The original room9 and both ten/eleven callers are preserved. -/\n"+
  "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"+
  "open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n\nnamespace "+input.module+"\n\n";
 const source=pre+input.helpers.nongrowing_columns_congr+"\n\n"+input.helpers.actual_seven_step_guards+"\n\n"+
  input.header+" := "+input.proof+"\n\n#print axioms actual_seventh_ten_eleven_correlated_guards\n\nend "+input.module+"\n";
 const d=P.decl(source,"theorem actual_seventh_ten_eleven_correlated_guards"),name=input.module+".actual_seventh_ten_eleven_correlated_guards",type="∀ "+d.domain+", "+d.result;
 const audit="import "+input.module+"\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen Direct196Nongrowth\n"+
  "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
  "example : "+type+" := @"+name+"\n\n#print axioms "+name+"\n";
 const metadata={schema:"p196-seven-ten-eleven-actual-endpoints-v1",status:input.status,module:input.module,imports:input.imports,
  full_endpoints:1,arguments:[d.names.length],endpoints:[{name,arguments:d.names.length,argument_names:d.names,header:d.header,complete_type:type}],
  source:pin(source),audit:pin(audit),physical_supplier:input.dependencies.physical_source.pin,
  helper_donor:input.dependencies.donor.pin,helper_names:Object.keys(input.helpers),no_extra_guard_or_width10_domain:true,native_stages:0};
 const note=["# Actual ten/eleven seventh-exit correlations","",
  "The full8 caller is t,W,the same canonical digit row f at actual time t-3,3<=t,room9,the original folded first7 prefix,and the disjunction F7=10 or11.",
  "Under the future palindrome at t+7,the exact physical supplier retains both actual iterates Q6 and S7,their widths/admissibility/prefix,three subsequent nongrowth clocks,S6=11 and lowS6=1.",
  "The two literal private helpers from the pinned actual lower-frame source transport those three clocks and the palindrome to every DoubleLowGuard of the SAME S. Indices6,7,9 then discharge the physical conclusion without new caller premises.",
  "The eleven/ten corner derives width10 internally inside the physical theorem; the actual caller retains room9. No selected-frame,first-hit or new tail assumption is introduced.",
  "The remaining Q7/S7 pairs are4/9,5/10,6/11 for F7=10,and13/9,14/10,15/11 for F7=11. No complete ten/eleven exclusion is asserted.",
  "Status: SOURCE_ONLY_UNCOMPILED. All source dependencies retain their existing acceptance or pending status; no native execution or source admission is claimed.",""].join("\n");
 const out={source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},endpoints:{raw:JSON.stringify(metadata,null,2)+"\n"},note:{raw:note}};
 for(const x of Object.values(out))if(!x.pin)x.pin=pin(x.raw);return out;
}