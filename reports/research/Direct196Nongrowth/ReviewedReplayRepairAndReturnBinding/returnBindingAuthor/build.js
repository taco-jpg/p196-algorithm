function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const prefix="import "+I.clock.module+"\n\n";
 const tail="\n/-! The original audit295 specification above is literal. The following additive theorem supplies only its conditional return binding. SOURCE_ONLY_UNCOMPILED. -/\n\nnamespace "+I.module+"\n\n"+I.sourceNamespaceOpen+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\n"+I.header+" := "+I.proof+"\n#print axioms "+I.endpoint+"\n\nend "+I.module+"\n";
 const source=prefix+I.specification.raw+tail;
 const d=P.decl(source,"theorem "+I.endpoint);
 if(d.names.join(",")!==I.arguments.join(","))throw Error("full10 order");
 const call=I.module+"."+I.endpoint+" "+I.arguments.join(" ");
 const audit="import "+I.module+"\n\n"+I.sourceNamespaceOpen+"\n\nset_option autoImplicit false\n\n"+I.header.replace("theorem "+I.endpoint,"example")+" := by\n  exact "+call+"\n\nexample : ReturnBindingObligation := by\n  intro "+I.arguments.join(" ")+"\n  exact "+call+"\n\n#print axioms "+I.module+"."+I.endpoint+"\n";
 const metadata={schema:"selected-seed-return-binding-metadata-v1",status:I.status,module:I.module,endpoint:I.endpoint,arity:d.names.length,arguments:d.names,domain:d.domain,result:d.result,source:pin(source),audit:pin(audit),clock:I.clock.source.pin,specification:I.specification.pin,exactSpecificationBlock:true,namespaceOfSpecification:"Audit295.Original24GlobalInterface",conditionalOnly:true,native:0};
 const ledger={schema:"selected-seed-return-binding-caller-ledger-v1",domainArguments:I.arguments,clockArguments:I.supplierArguments,clockArity:17,resultProjection:I.resultProjection,canonicalEProjection:I.canonicalEProjection,canonicalF:"q.hf : Canonical (orbit 196 ((T-6)-3)) q.f q.U",synchronization:"T=(T-6)+6 is obtained from existing full17 result field2, not assumed from two palindrome facts.",proof:I.proof,qualification:I.qualification,native:0};
 const inverse={schema:"selected-seed-return-binding-literal-specification-inverse-v1",source:pin(source),originalSpecification:I.specification.pin,prefix,tail,recipe:"Remove this exact prefix and suffix from the new source to recover the unchanged original295 specification body.",clockSourceUnchanged:I.clock.source.pin,actual34And36Unchanged:true};
 return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",ledger:JSON.stringify(ledger,null,2)+"\n",inverse:JSON.stringify(inverse,null,2)+"\n",inletReview:JSON.stringify(I.review,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}
