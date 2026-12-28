function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,compact};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}};
 for(const x of[I.parent.source,I.parent.audit,I.points.small.source,I.points.small.audit,I.points.exit.source,I.points.exit.audit,I.frame.source,I.all_guards.source,I.foundation,I.canonical_donor.source]){const p=pin(x.raw);for(const k of["git_blob","bytes","sha256"])if(p[k]!==x.pin[k])throw Error("Pin mismatch");}
 const old=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint);
 if(old.header.split(I.sourceOldPal).length!==2||I.parent.audit.raw.split(I.auditOldPal).length!==2)throw Error("Nonunique whole Pal");
 const header=old.header.replace("theorem "+I.parent.endpoint,"theorem "+I.endpoint).replace(I.sourceOldPal,I.sourceNewPal);
 const source=I.imports.map(x=>"import "+x).join("\n")+"\n\n/-! SOURCE_ONLY_UNCOMPILED. Preserve the whole actual24 parent and SAME stop. The existing one-five-two/eight branch excludes F19four/five and retains the complete K19two/three/four/nine frame, deriving all width room internally. -/\n"+I.settings+"\nnamespace "+I.module+"\n\n"+I.helpers+"\n\n"+header+" := "+I.proof+"\n\n#print axioms "+I.endpoint+"\nend "+I.module+"\n";
 const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
 const audit=I.parent.audit.raw.replace("import "+I.parent.module+"\n","import "+I.module+"\n").split(oldfq).join(newfq).replace(I.auditOldPal,I.auditNewPal);
 const d=P.decl(source,"theorem "+I.endpoint),a=P.decl(audit,"example");
 if(d.domain!==old.domain||d.names.length!==24)throw Error("Original24 domain changed");
 const op=P.prop(I.sourceOldPal),np=P.prop(I.sourceNewPal);if(P.compact(np.right.left.raw)!==P.compact(op.right.raw))throw Error("Whole parent not retained");
 const metadata={schema:"p196-following-exits-actual24-endpoints-v1",status:I.status,module:I.module,endpoints:[{name:I.endpoint,arity:24,arguments:d.names,domain:d.domain,complete_type:"∀ "+d.domain+", "+d.result,expanded_audit_type:a.result}],source:pin(source),audit:pin(audit),dependencies:{parent:I.parent.source.pin,small:I.points.small.source.pin,exit:I.points.exit.source.pin},native:0};
 const ledger={schema:"p196-following-exits-actual24-ledger-v1",status:I.status,original24_domain:d.domain,same_witnesses:["j","k","m","w","J","K","N","Q","matchedStop"],guards:I.guards,result:I.extra,paths:I.paths,applications:I.application,whole_parent_retained:true,literal_canonical_helpers:pin(I.helpers),literal_canonical_frame:pin(I.canonical_frame),authority:{parent:I.parent.authority,small:I.points.small.authority,exit:I.points.exit.authority},native:0};
 const inverse={schema:"p196-following-exits-actual24-inverse-v1",parent_source:I.parent.source.pin,parent_audit:I.parent.audit.pin,source:pin(source),audit:pin(audit),source_old_pal:I.sourceOldPal,source_new_pal:I.sourceNewPal,audit_old_pal:I.auditOldPal,audit_new_pal:I.auditNewPal,helper_block:pin(I.helpers),proof:pin(I.proof),new_original24_premises:[],native:0};
 return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",ledger:JSON.stringify(ledger,null,2)+"\n",inverse:JSON.stringify(inverse,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}