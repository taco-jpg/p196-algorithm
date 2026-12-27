"use strict";
function build(I){
 const H=new Function(I.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return {decl};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 for(const[k,x]of Object.entries(I.dependencies))if(JSON.stringify(pin(x.raw))!==JSON.stringify(x.pin))throw Error("pin "+k);
 const source=I.imports.map(s=>"import "+s).join("\n")+"\n\n"+
 "/-! SOURCE_ONLY_UNCOMPILED. Matched previous base2 and actual four-row ports. -/\n"+
 "open DecimalDigits FoldedDecimal DecimalZeroGap\n"+
 "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
 "namespace "+I.module+"\n\n"+Object.values(I.helpers).join("\n\n")+"\n\n"+
 I.header+" := "+I.proof+"\n#print axioms matched_two_four_nongrowth_zero\nend "+I.module+"\n";
 const d=P.decl(source,"theorem matched_two_four_nongrowth_zero"),type="∀ "+d.domain+", "+d.result,name=I.module+".matched_two_four_nongrowth_zero";
 const audit="import "+I.module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap\n"+
 "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+
 "example : "+type+" := @"+name+"\n\n#print axioms "+name+"\n";
 const meta={schema:"p196-matched-two-next-zero-endpoints-v1",status:I.status,module:I.module,imports:I.imports,full_endpoints:1,arguments:[d.names.length],
 endpoints:[{name,arguments:d.names.length,argument_names:d.names,complete_type:type,header:d.header}],source:pin(source),audit:pin(audit),scope:I.scope,application_note:I.application_note,
 helper_provenance:{source:I.dependencies.prior_zero.pin,literal_helpers:Object.keys(I.helpers)},native_stages:0};
 const note=["# Matched base2 next zero","",I.application_note,
 "The actual growing balance bounds K8 by12. The actual four nongrowing balances with low0101/back1011 leave exactly K/J/C/B/F8=(9,9,9,9,0) or(12,4,9,9,0).",
 "The K8=12 boundary retains M8=9, lowM8=0, backM8=1 and lowM9=0.",
 "This is an arbitrary-width carry lemma. No later coefficient, palindrome, symmetric realization or actual196 occurrence is inferred.",""].join("\n");
 const O={source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},endpoints:{raw:JSON.stringify(meta,null,2)+"\n"},note:{raw:note}};
 for(const x of Object.values(O))if(!x.pin)x.pin=pin(x.raw);return O;
}
