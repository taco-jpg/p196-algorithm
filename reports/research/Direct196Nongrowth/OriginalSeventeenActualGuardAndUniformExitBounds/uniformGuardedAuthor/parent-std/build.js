function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 if(I.parentSource.raw.split(I.before).length!==2)throw Error("single least-index span");
 const source=I.parentSource.raw.replace(I.before,I.after),audit=I.parentAudit.raw;
 for(const n of I.publics){const a=P.decl(I.parentSource.raw,"theorem "+n),b=P.decl(source,"theorem "+n);if(a.header!==b.header)throw Error("public type changed");}
 const metadata={schema:"uniform-nine-std-repair-metadata-v1",status:"SOURCE_ONLY_UNCOMPILED",source:pin(source),audit:pin(audit),publics:I.publics,parentSource:I.parentSource.pin,parentAudit:I.parentAudit.pin,parentComplete:I.parentComplete.pin,qualification:I.qualification};
 const delta={schema:"uniform-nine-std-repair-exact-delta-v1",before:I.before,after:I.after,oldSource:I.parentSource.pin,newSource:pin(source),unchangedAudit:pin(audit),unchangedPublics:I.publics,reason:I.qualification.reason};
 return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",delta:JSON.stringify(delta,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}