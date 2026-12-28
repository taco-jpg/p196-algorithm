function buildFourThirteen(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}};
 const end="\nend "+I.module+"\n",insert="\n"+I.newDeclaration+"\n\n#print axioms "+I.endpoint+"\n";
 if(I.parent.source.raw.split(end).length!==2)throw Error("end uniqueness");
 const source=I.parent.source.raw.replace(end,insert+end);
 if(source.replace(insert+end,end)!==I.parent.source.raw)throw Error("whole source inverse");
 const d=P.decl(source,"theorem "+I.endpoint);
 if(d.names.length!==38)throw Error("arity");
 const add="\nexample "+d.domain+" :\n    "+d.result+" := by\n  exact @"+I.module+"."+I.endpoint+" "+d.names.join(" ")+"\n\n#print axioms "+I.module+"."+I.endpoint+"\n";
 const audit=I.parent.audit.raw+add;
 const metadata={schema:"p196-fifteen-four-thirteen-extension-endpoints-v1",status:I.status,module:I.module,arities:[38,38,38],newEndpoint:{name:I.endpoint,arity:38,arguments:d.names,domain:d.domain,result:d.result},source:pin(source),audit:pin(audit),parent:I.parent.source.pin,scope:I.scope};
 const delta={schema:"p196-fifteen-four-thirteen-extension-exact-delta-v1",parentSource:I.parent.source.pin,parentAudit:I.parent.audit.pin,source:pin(source),audit:pin(audit),sourceInsertion:insert,auditAppend:add,wholeSourceInverse:true,wholeAuditPrefixLiteral:true};
 return{source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",delta:JSON.stringify(delta,null,2)+"\n"};
}