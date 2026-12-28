function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
for(const[k,x]of Object.entries({source:I.source,audit:I.audit,metadata:I.metadata})){const h=pin(x.raw);for(const v of["git_blob","bytes","sha256"])if(h[v]!==x.pin[v])throw Error("original identity "+k);}
if(I.source.raw.split(I.find).length!==2)throw Error("nonunique replacement");
const source=I.source.raw.replace(I.find,I.replace),audit=I.audit.raw;
if(source.replace(I.replace,I.find)!==I.source.raw)throw Error("inverse");
for(const name of["eleven_four_small_future_cases","twelve_after_large_growing_lower_one"]){const a=P.decl(I.source.raw,"theorem "+name),b=P.decl(source,"theorem "+name);if(a.header!==b.header)throw Error("public header change");}
const metadata=JSON.parse(I.metadata.raw);metadata.source=pin(source);metadata.audit=pin(audit);metadata.weakening_repair={original_source:I.source.pin,original_audit:I.audit.pin,original_metadata:I.metadata.pin,find:I.find,replace:I.replace,reason:"Explicit weakening of retained16<=q to helper's10<=q premise.",public_types_and_audit_literal:true,native:0};
const delta={schema:"p196-D4-weakening-repair-delta-v1",original_source:I.source.pin,source:pin(source),unchanged_audit:pin(audit),find:I.find,replace:I.replace,namespace_reproduction:I.namespace_reproduction,original_mathematical_reproduction:I.mathematical_reproduction,native:0};
return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",delta:JSON.stringify(delta,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}