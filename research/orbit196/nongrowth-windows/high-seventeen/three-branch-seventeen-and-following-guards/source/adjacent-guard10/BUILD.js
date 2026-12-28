function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
const pin=s=>{const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
for(const x of[I.foundation,I.double])for(const k of["git_blob","bytes","sha256"])if(pin(x.raw)[k]!==x.pin[k])throw Error("input identity");
const source=I.imports.map(x=>"import "+x).join("\n")+"\n\n/-! SOURCE_ONLY_UNCOMPILED. Exact adjacent DoubleLowGuards exclude a current coefficient seven when the previous coefficient is at least nine. The current reflected bit is derived from its backward equation and the next bit bound; no clock, next-room, or V-admissibility assumption is added. -/\n"+I.settings+"\nnamespace "+I.module+"\n\n"+I.header+" := "+I.proof+"\n#print axioms "+I.endpoint+"\nend "+I.module+"\n";
const d=P.decl(source,"theorem "+I.endpoint);
if(d.names.length!==10)throw Error("full10");
const audit="import "+I.module+"\n\n"+I.settings+"\n\nexample : ∀ "+d.domain+", "+d.result+" := by\n  intro "+d.names.join(" ")+"\n  exact "+I.module+"."+I.endpoint+" "+d.names.join(" ")+"\n\n#print axioms "+I.module+"."+I.endpoint+"\n";
const metadata={schema:"p196-adjacent-seven-guard-endpoints-v1",status:I.status,module:I.module,endpoints:[{name:I.endpoint,arity:10,arguments:d.names,domain:d.domain,complete_type:"∀ "+d.domain+", "+d.result}],source:pin(source),audit:pin(audit),provenance:I.provenance,native:0};
return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}