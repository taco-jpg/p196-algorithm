function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const pointSource="import P196.Foundations.LychrelDigitSums\n\n/-! SOURCE_ONLY_UNCOMPILED. Uniform two-step bound at a low-one incoming column. Following carries are not fixed. No classifier replay or original-history assertion is made by this scalar interface. -/\nnamespace "+I.pointNamespace+"\n\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+I.pieces.pointHeader+" := "+I.pieces.pointProof+"\n#print axioms "+I.pointName+"\n\nend "+I.pointNamespace+"\n";
 const pointAudit="import "+I.pointModule+"\n\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+I.pieces.pointHeader.replace("theorem "+I.pointName,"example")+" := by\n  exact "+I.pointNamespace+"."+I.pointName+" "+I.pointArguments.join(" ")+"\n\n#print axioms "+I.pointNamespace+"."+I.pointName+"\n";
 const header="import "+I.pointModule+"\n",end="end "+I.namespace+"\n";
 if(!I.parentSource.raw.endsWith(end))throw Error("parent end");
 const suffix="\n/-! Preserve the same finite first exit and append its uniform upper bound after the two initial boundary indices. -/\n\n"+I.pieces.globalHeader+" := "+I.pieces.globalProof+"\n#print axioms "+I.globalName+"\n\n";
 const source=header+I.parentSource.raw.slice(0,-end.length)+suffix+end;
 const auditSuffix="\n"+I.pieces.globalHeader.replace("theorem "+I.globalName,"example")+" := by\n  exact "+I.namespace+"."+I.globalName+" "+I.globalArguments.join(" ")+"\n\n#print axioms "+I.namespace+"."+I.globalName+"\n";
 const audit=I.parentAudit.raw+auditSuffix;
 const pd=P.decl(pointSource,"theorem "+I.pointName),gd=P.decl(source,"theorem "+I.globalName);
 if(pd.names.join(",")!==I.pointArguments.join(",")||gd.names.join(",")!==I.globalArguments.join(","))throw Error("full caller order");
 const metadata={schema:"uniform-exit-upper-metadata-v1",status:"SOURCE_ONLY_UNCOMPILED",pointModule:I.pointModule,actualModule:I.module,pointSource:pin(pointSource),pointAudit:pin(pointAudit),source:pin(source),audit:pin(audit),publics:[{name:I.pointNamespace+"."+I.pointName,arity:pd.names.length,domain:pd.domain,result:pd.result},{name:I.namespace+"."+I.globalName,arity:gd.names.length,domain:gd.domain,result:gd.result}],parentSource:I.parentSource.pin,parentAudit:I.parentAudit.pin,parentComplete:I.parentComplete.pin,qualification:I.qualification};
 const edits={schema:"uniform-exit-upper-exact-edits-v1",oldSource:I.parentSource.pin,newSource:pin(source),headerInsert:header,oldEnd:end,newEnd:suffix+end,oldAudit:I.parentAudit.pin,newAudit:pin(audit),auditSuffix};
 return Object.fromEntries(Object.entries({pointSource,pointAudit,source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",edits:JSON.stringify(edits,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}