function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const end="end "+I.namespace+"\n";if(!I.parentSource.raw.endsWith(end))throw Error("parent end");
 const app="\n/-! SAME-history uniform G/E restriction at the first exit. The initial j=4/5 boundaries and both incoming matched phases are retained. No branch contradiction or universal selected seed is claimed. -/\n\n"+I.pieces.definitions+"\n"+I.pieces.step+"\n"+I.endpoints.map(e=>I.pieces[e.key+"Header"]+" := "+I.pieces[e.key+"Proof"]+"\n").join("\n")+"\n"+I.endpoints.map(e=>"#print axioms "+e.name).join("\n")+"\n";
 const source=I.parentSource.raw.slice(0,-end.length)+app+end;let suffix="\n";const publics=[];
 for(const e of I.endpoints){const d=P.decl(source,"theorem "+e.name);if(d.names.join(",")!==e.arguments.join(","))throw Error("ordered arguments");publics.push({name:e.name,arguments:d.names,arity:d.names.length,domain:d.domain,result:d.result});suffix+=e.header.replace("theorem "+e.name,"example")+" := by\n  exact "+I.namespace+"."+e.name+" "+e.arguments.join(" ")+"\n\n#print axioms "+I.namespace+"."+e.name+"\n\n";}
 const audit=I.parentAudit.raw+suffix;
 const metadata={schema:"u15-guarded-uniform-exit-metadata-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,namespace:I.namespace,source:pin(source),audit:pin(audit),newPublics:publics,parentSource:I.parentSource.pin,parentAudit:I.parentAudit.pin,parentComplete:I.parentComplete.pin,parentReport:I.parentReport,qualification:I.qualification,retained:I.retained,sourceBuilds:I.sourceBuildsTotal,selectedBuilds:1,nativeInvocations:0};
 const edits={schema:"u15-guarded-uniform-exit-exact-edits-v1",before:I.parentSource.pin,after:pin(source),sourceFinalOld:end,sourceFinalNew:app+end,auditBefore:I.parentAudit.pin,auditAfter:pin(audit),auditSuffix:suffix};
 return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",edits:JSON.stringify(edits,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}