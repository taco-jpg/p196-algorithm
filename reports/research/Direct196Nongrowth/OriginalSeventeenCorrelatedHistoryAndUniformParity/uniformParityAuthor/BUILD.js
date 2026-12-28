function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const end="end "+I.namespace+"\n";
 if(!I.parentSource.raw.endsWith(end))throw Error("parent end");
 const suffix="\n/-! Uniform incoming phase parity at the same finite first exit. Both parity complements and all following reflected phases remain explicit. SOURCE_ONLY_UNCOMPILED. -/\n\n"+I.pieces.definition+"\n"+I.pieces.pointHeader+" := "+I.pieces.pointProof+"\n#print axioms "+I.pointName+"\n\n"+I.pieces.globalHeader+" := "+I.pieces.globalProof+"\n#print axioms "+I.globalName+"\n\n";
 const source=I.parentSource.raw.slice(0,-end.length)+suffix+end;
 const auditSuffix="\n"+I.pieces.pointHeader.replace("theorem "+I.pointName,"example")+" := by\n  exact "+I.namespace+"."+I.pointName+" "+I.pointArguments.join(" ")+"\n\n#print axioms "+I.namespace+"."+I.pointName+"\n\n"+I.pieces.globalHeader.replace("theorem "+I.globalName,"example")+" := by\n  exact "+I.namespace+"."+I.globalName+" "+I.globalArguments.join(" ")+"\n\n#print axioms "+I.namespace+"."+I.globalName+"\n";
 const audit=I.parentAudit.raw+auditSuffix;
 const pd=P.decl(source,"theorem "+I.pointName),gd=P.decl(source,"theorem "+I.globalName);
 if(pd.names.join(",")!==I.pointArguments.join(",")||gd.names.join(",")!==I.globalArguments.join(","))throw Error("full caller order");
 const metadata={schema:"uniform-exit-parity-metadata-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,source:pin(source),audit:pin(audit),publics:[{name:I.namespace+"."+I.pointName,arity:pd.names.length,domain:pd.domain,result:pd.result},{name:I.namespace+"."+I.globalName,arity:gd.names.length,domain:gd.domain,result:gd.result}],parentSource:I.parentSource.pin,parentAudit:I.parentAudit.pin,parentComplete:I.parentComplete.pin,qualification:I.qualification};
 const edits={schema:"uniform-exit-parity-exact-edits-v1",oldSource:I.parentSource.pin,newSource:pin(source),oldEnd:end,newEnd:suffix+end,oldAudit:I.parentAudit.pin,newAudit:pin(audit),auditSuffix};
 return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",edits:JSON.stringify(edits,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}