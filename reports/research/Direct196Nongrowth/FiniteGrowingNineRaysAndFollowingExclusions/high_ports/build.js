"use strict";
function build(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(input.parser+";return {decl};")(),pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const end="\nend "+input.module+"\n";if(!input.parent.source.raw.endsWith(end))throw Error("parent end");
 const source=input.parent.source.raw.slice(0,-end.length)+"\n/-! Additive SAME-ray port extraction; the original full27 remains literal. -/\n\n"+input.header+" := "+input.proof+"\n\n#print axioms high_matched_seventeen_nine_ray_ports\n"+end;
 const names=["high_matched_adjacent_following_restrictions","high_matched_seventeen_nine_ray_ports"],ds=names.map(n=>P.decl(source,"theorem "+n)),fq=input.module+"."+names[1];
 const audit=input.parent.audit.raw+"\n"+ds[1].header.replace("theorem "+names[1],"example")+" := by\n  exact "+fq+" "+ds[1].names.join(" ")+"\n\n#print axioms "+fq+"\n";
 const endpoints={schema:"p196-high-matched-ports-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:input.module,full_endpoints:2,arguments:ds.map(d=>d.names.length),endpoints:ds.map((d,i)=>({name:input.module+"."+names[i],header:d.header,complete_type:"∀ "+d.domain+", "+d.result,names:d.names})),source:pin(source),audit:pin(audit),parent_source:input.parent.source.pin,parent_audit:input.parent.audit.pin,native_stages:0};
 const note=["# Same matched-nine ports","",
 "The whole previous full27 source/audit is retained. The second full27 endpoint also returns its entire parent conclusion.",
 "Under the existing F7=17 nonzero arm, the same M/K/J coefficients give lowM9=0 and both reflectedM9/K9=1; M9=K9=9.",
 "The new proof derives the bits from the actual M->K growing map and K->J nongrowing map at9, using exact carried values. No new hypothesis, selected witness, tail condition or future-palindrome premise is added.",
 "Root owns the separate generic finite-ray contradiction. The current source does not invoke that unfinished theorem or claim F8=0 yet.",
 "The earlier fixed-index carry-ray source d8e37 is supplied as provenance only, not imported or re-proved.",
 "Status: SOURCE_ONLY_UNCOMPILED.",""].join("\n");
 const out={source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},endpoints:{raw:JSON.stringify(endpoints,null,2)+"\n"},note:{raw:note}};
 for(const x of Object.values(out))if(!x.pin)x.pin=pin(x.raw);return out;
}