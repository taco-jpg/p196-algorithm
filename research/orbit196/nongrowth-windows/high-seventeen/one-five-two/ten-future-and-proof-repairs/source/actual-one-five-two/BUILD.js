function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const p=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint);
if(p.header.split(I.sourceOldPal).length!==2||I.parent.audit.raw.split(I.auditOldPal).length!==2)throw Error("Nonunique Pal occurrence");
const header=p.header.replace("theorem "+I.parent.endpoint,"theorem "+I.endpoint).replace(I.sourceOldPal,I.sourceNewPal);
const source=I.imports.map(x=>"import "+x).join("\n")+"\n\n/-! SOURCE_ONLY_UNCOMPILED. Additive SAME-witness one-arm five/two continuation; complete actual24 parent retained. -/\n"+I.settings+"\nnamespace "+I.module+"\n\n"+I.donor.literal_helpers+"\n"+header+" := "+I.proof+"\n\n#print axioms "+I.endpoint+"\nend "+I.module+"\n";
const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
const audit=I.parent.audit.raw.replace("import "+I.parent.module+"\n","import "+I.module+"\n").split(oldfq).join(newfq).replace(I.auditOldPal,I.auditNewPal);
const d=P.decl(source,"theorem "+I.endpoint),a=P.decl(audit,"example");if(d.names.length!==24)throw Error("Original24");
const metadata=JSON.stringify({schema:"p196-one-five-two-actual24-endpoints-v1",status:I.status,module:I.module,endpoints:[{name:I.endpoint,arity:24,arguments:d.names,complete_type:"∀ "+d.domain+", "+d.result,expanded_audit_type:a.result}],source:pin(source),audit:pin(audit),dependencies:{parent:I.parent.source.pin,older30:I.older.source.pin,growing22:I.growing.source.pin,shared30:I.shared.source.pin,allguards7:I.allguards.source.pin,frame7:I.frame.source.pin},native:0},null,2)+"\n";
const ledger=JSON.stringify({schema:"p196-one-five-two-actual24-caller-ledger-v1",status:I.status,domain:d.domain,same_witnesses:["j","k","m","w","J","K","N","Q","matchedStop"],extra:I.extra,paths:I.paths,older_index:13,growing_index:15,derived_room:"16<=N; N=16 impliesU17 andF2=F14 by admissible symmetry, contradicting13=2. Thus16<N internally.",exact_results:["F15nine/ten","entire older30","entire growing22","entire shared30"],new_actual_premises:[],new_future_guards:[],native:0},null,2)+"\n";
return Object.fromEntries(Object.entries({source,audit,metadata,ledger}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}