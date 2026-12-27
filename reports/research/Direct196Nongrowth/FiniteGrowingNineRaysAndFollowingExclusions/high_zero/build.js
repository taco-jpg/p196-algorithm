"use strict";
function build(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(input.parser+";return {decl};")(),pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const end="\nend "+input.module+"\n",line="import P196.Direct196Nongrowth.GrowingMatchedNineFiniteRay\n";if(!input.parent.source.raw.endsWith(end))throw Error("parent end");
 const withImport=input.parent.source.raw.replace("import P196.Foundations.LychrelDigitSums\n","import P196.Foundations.LychrelDigitSums\n"+line);
 const source=withImport.slice(0,-end.length)+"\n/-! Additive finite-ray closure of the retained F17 positive arm. -/\n\n"+input.header+" := "+input.proof+"\n\n#print axioms high_matched_seventeen_following_zero\n"+end;
 const names=["high_matched_adjacent_following_restrictions","high_matched_seventeen_nine_ray_ports","high_matched_seventeen_following_zero"],ds=names.map(n=>P.decl(source,"theorem "+n)),fq=input.module+"."+names[2];
 const audit=input.parent.audit.raw+"\n"+ds[2].header.replace("theorem "+names[2],"example")+" := by\n  exact "+fq+" "+ds[2].names.join(" ")+"\n\n#print axioms "+fq+"\n";
 const endpoints={schema:"p196-high-matched-ray-closure-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:input.module,full_endpoints:3,arguments:ds.map(d=>d.names.length),endpoints:ds.map((d,i)=>({name:input.module+"."+names[i],header:d.header,complete_type:"∀ "+d.domain+", "+d.result,names:d.names})),source:pin(source),audit:pin(audit),parent_source:input.parent.source.pin,parent_audit:input.parent.audit.pin,ray_source:input.ray.source.pin,ray_audit:input.ray.audit.pin,native_stages:0};
 const note=["# Same high matched finite-ray closure","",
 "Both prior full27 endpoints and their complete audits remain literal. The added endpoint retains the entire previous result and adds F7=17 implies F8=0.",
 "The sole new dependency is Root's full14 growing_matched_nine_ray_impossible. Its fourteen arguments are the original M/K witnesses, widths N/N+1, same pointwise growing map, index9 and the actual low/reflected carry ports already derived by the previous endpoint.",
 "The exact generic ray is source-only. The fixed-index donor and Foundation are retained in complete inputs for source/API review; no donor proof is recompiled or rerun.",
 "No caller premise, selected witness, future palindrome, arbitrary tail or new scalar classifier is introduced. Support owns the separate actual24 successor.",
 "Status: SOURCE_ONLY_UNCOMPILED. No native, host, ref or old-census action.",""].join("\n");
 const out={source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},endpoints:{raw:JSON.stringify(endpoints,null,2)+"\n"},note:{raw:note}};
 for(const x of Object.values(out))if(!x.pin)x.pin=pin(x.raw);return out;
}