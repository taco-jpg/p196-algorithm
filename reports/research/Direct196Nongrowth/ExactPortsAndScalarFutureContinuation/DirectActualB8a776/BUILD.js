function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
const pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}};
const p=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint);
if(p.header.split(I.sourceOldPal).length!==2||I.parent.audit.raw.split(I.auditOldPal).length!==2)throw Error("Nonunique Pal occurrence");
const header=p.header.replace("theorem "+I.parent.endpoint,"theorem "+I.endpoint).replace(I.sourceOldPal,I.sourceNewPal);
const source=I.imports.map(x=>"import "+x).join("\n")+"\n\n/-! SOURCE_ONLY_UNCOMPILED. Additive SAME-witness high17 nine/eleven next-column bounds. -/\n"+I.settings+"\nnamespace "+I.module+"\n\n"+header+" := "+I.proof+"\n\n#print axioms "+I.endpoint+"\nend "+I.module+"\n";
const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
const audit=I.parent.audit.raw.replace("import "+I.parent.module+"\n","import "+I.module+"\n").split(oldfq).join(newfq).replace(I.auditOldPal,I.auditNewPal);
const d=P.decl(source,"theorem "+I.endpoint),a=P.decl(audit,"example");
if(d.names.length!==24)throw Error("Original24");
const metadata=JSON.stringify({schema:"p196-nine-eleven-next-actual24-endpoints-v1",status:I.status,module:I.module,endpoints:[{name:I.endpoint,arity:24,arguments:d.names,complete_type:"∀ "+d.domain+", "+d.result,expanded_audit_type:a.result}],source:pin(source),audit:pin(audit),dependencies:{parent:I.parent.source.pin,point:I.point.source.pin,frame:I.frame.source.pin},native:0},null,2)+"\n";
const ledger=JSON.stringify({schema:"p196-nine-eleven-next-actual24-ledger-v1",status:I.status,domain:d.domain,same_witnesses:["j","k","m","w","J","K","N","Q","matchedStop"],extra:I.extra,paths:I.paths,future_lets:I.futureLets,full_point_calls:[{arity:29,index:14},{arity:20,index:13}],derived_room:"Existing high17 clause supplies16≤N; SAME U=N+1 supplies all room. No new width caller.",derived_inlet:"Existing thirteen-profile clause plus F12fourteen/F13eleven supplies Q13one, low01101/back01100 at14 and previous F/A/E11/7/11.",new_actual_premises:[],new_future_guards:[],full_parent_retained:true,native:0},null,2)+"\n";
return Object.fromEntries(Object.entries({source,audit,metadata,ledger}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}