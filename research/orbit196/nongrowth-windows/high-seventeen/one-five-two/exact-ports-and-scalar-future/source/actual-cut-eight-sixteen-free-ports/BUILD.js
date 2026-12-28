function build(I){
if(typeof I.donor.literal_helpers!=="string"||!I.donor.literal_helpers.includes("private theorem same_canonical_next_columns"))throw Error("Complete helper donor required");
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const p=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint);
if(p.header.split(I.sourceOldPal).length!==2||I.parent.audit.raw.split(I.auditOldPal).length!==2)throw Error("Nonunique Pal occurrence");
const header=p.header.replace("theorem "+I.parent.endpoint,"theorem "+I.endpoint).replace(I.sourceOldPal,I.sourceNewPal);
const source=I.imports.map(x=>"import "+x).join("\n")+"\n\n/-! SOURCE_ONLY_UNCOMPILED. Additive SAME-witness cut8 continuation with corrected free reflected ports. -/\n"+I.settings+"\nnamespace "+I.module+"\n\n"+I.donor.literal_helpers+"\n"+header+" := "+I.proof+"\n\n#print axioms "+I.endpoint+"\nend "+I.module+"\n";
const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
const audit=I.parent.audit.raw.replace("import "+I.parent.module+"\n","import "+I.module+"\n").split(oldfq).join(newfq).replace(I.auditOldPal,I.auditNewPal);
const d=P.decl(source,"theorem "+I.endpoint),a=P.decl(audit,"example");if(d.names.length!==24)throw Error("Original24");
const metadata=JSON.stringify({schema:"p196-cut8-sixteen-free-actual24-endpoints-v1",status:I.status,module:I.module,endpoints:[{name:I.endpoint,arity:24,arguments:d.names,complete_type:"∀ "+d.domain+", "+d.result,expanded_audit_type:a.result}],source:pin(source),audit:pin(audit),dependencies:Object.fromEntries(Object.entries(I.suppliers).map(([k,v])=>[k,v.source.pin])),native:0},null,2)+"\n";
const ledger=JSON.stringify({schema:"p196-cut8-sixteen-free-actual24-caller-ledger-v1",status:I.status,domain:d.domain,same_witnesses:["j","k","m","w","J","K","N","Q","matchedStop"],extra:I.extra,paths:I.paths,args43:I.args43,index:9,derived_room:"SAME stop8 givesU>=17; F2thirteen/F3five/F14four androom7 giveU>=19/17<N. Only temporaryF17eighteen invokesroom6 usingF1sixteen, givingU>=20/18<N.",exact_results:["F16zero/one/two/three/six/seven","complete196smallports","ifF16zero: F17nine-through-sixteen and complete200freeports"],new_actual_premises:[],new_future_guards:[],rejected198_imported:false,native:0},null,2)+"\n";
return Object.fromEntries(Object.entries({source,audit,metadata,ledger}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}