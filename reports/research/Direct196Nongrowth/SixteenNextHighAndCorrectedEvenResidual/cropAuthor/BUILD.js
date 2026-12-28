function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const sourceBlocks=[["midpoint",I.midpointName],["residual",I.residualName]];
 let pointSource="import P196.Foundations.LychrelDigitSums\n\n/-! SOURCE_ONLY_UNCOMPILED. Uniform midpoint contraction and a boundary-corrected residual. The cropped output has outer value U_r+1; no original guard or orbit realization is transported implicitly. -/\nnamespace "+I.pointNamespace+"\n\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n"+I.pieces.definitions+"\n"+I.pieces.helpers+"\n";
 let pointAudit="import "+I.pointModule+"\n\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nopen "+I.pointNamespace+"\n\n";
 for(const[k,n]of sourceBlocks){pointSource+=I.pieces[k+"Header"]+" := "+I.pieces[k+"Proof"]+"\n\n#print axioms "+n+"\n\n";pointAudit+=I.pieces[k+"Header"].replace("theorem "+n,"example")+" := by\n  exact "+I.pointNamespace+"."+n+" "+I.arguments[k].join(" ")+"\n\n#print axioms "+I.pointNamespace+"."+n+"\n\n";}
 pointSource+="end "+I.pointNamespace+"\n";
 const end="end "+I.namespace+"\n",header="import "+I.pointModule+"\n";if(!I.parentSource.raw.endsWith(end))throw Error("parent end");
 const suffix="\n/-! Retain the same even-return witness and export its smaller boundary-corrected residual. -/\n\n"+I.pieces.actualHeader+" := "+I.pieces.actualProof+"\n#print axioms "+I.actualName+"\n\n";
 const source=header+I.parentSource.raw.slice(0,-end.length)+suffix+end;
 const auditSuffix="\n"+I.pieces.actualHeader.replace("theorem "+I.actualName,"example")+" := by\n  exact "+I.namespace+"."+I.actualName+" "+I.arguments.actual.join(" ")+"\n\n#print axioms "+I.namespace+"."+I.actualName+"\n";
 const audit=I.parentAudit.raw+auditSuffix;
 const ds=[P.decl(pointSource,"theorem "+I.midpointName),P.decl(pointSource,"theorem "+I.residualName),P.decl(source,"theorem "+I.actualName)];
 for(const[d,a]of ds.map((d,n)=>[d,[I.arguments.midpoint,I.arguments.residual,I.arguments.actual][n]]))if(d.names.join(",")!==a.join(","))throw Error("full arguments");
 const metadata={schema:"uniform-even-residual-metadata-v1",status:I.qualification.status,pointModule:I.pointModule,actualModule:I.module,pointSource:pin(pointSource),pointAudit:pin(pointAudit),source:pin(source),audit:pin(audit),publics:ds.map((d,n)=>({name:[I.pointNamespace+"."+I.midpointName,I.pointNamespace+"."+I.residualName,I.namespace+"."+I.actualName][n],arity:d.names.length,domain:d.domain,result:d.result})),parentSource:I.parentSource.pin,parentAudit:I.parentAudit.pin,parentComplete:I.parentComplete.pin,qualification:I.qualification};
 const edits={schema:"uniform-even-residual-exact-edits-v1",oldSource:I.parentSource.pin,newSource:pin(source),headerInsert:header,oldEnd:end,newEnd:suffix+end,oldAudit:I.parentAudit.pin,newAudit:pin(audit),auditSuffix};
 return Object.fromEntries(Object.entries({pointSource,pointAudit,source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",edits:JSON.stringify(edits,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}