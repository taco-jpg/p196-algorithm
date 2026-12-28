function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const oldEnd="end "+I.namespace+"\n",headerInsert="import P196.Direct196Nongrowth.UniformEvenResidualOutput\n";
 if(!I.parentSource.raw.endsWith(oldEnd))throw Error("old namespace end");
 const newEnd="\n/-! Actual corrected residual: first output row is nongrowing, with exact transport retained. SOURCE_ONLY_UNCOMPILED. -/\n\n"+I.pieces.definition+"\n"+I.pieces.header+" := "+I.pieces.proof+"\n\n#print axioms "+I.name+"\n\n"+oldEnd;
 const source=headerInsert+I.parentSource.raw.slice(0,-oldEnd.length)+newEnd;
 const auditSuffix="\n"+I.pieces.header.replace("theorem "+I.name,"example")+" := by\n  exact "+I.namespace+"."+I.name+" "+I.arguments.join(" ")+"\n\n#print axioms "+I.namespace+"."+I.name+"\n";
 const audit=I.parentAudit.raw+auditSuffix,d=P.decl(source,"theorem "+I.name);
 if(d.names.join(",")!==I.arguments.join(","))throw Error("original8");
 const metadata={schema:"uniform-even-residual-nongrowth-metadata-v1",status:I.qualification.status,module:I.module,endpoint:I.namespace+"."+I.name,arity:8,source:pin(source),audit:pin(audit),domain:d.domain,result:d.result,parentSource:I.parentSource.pin,parentAudit:I.parentAudit.pin,parentComplete:I.parentComplete.pin,adapter:I.adapter.pin,core:I.core.pin,qualification:I.qualification};
 const edits={schema:"uniform-even-residual-nongrowth-edits-v1",oldSource:I.parentSource.pin,newSource:pin(source),headerInsert,oldEnd,newEnd,oldAudit:I.parentAudit.pin,newAudit:pin(audit),auditSuffix};
 return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",edits:JSON.stringify(edits,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}