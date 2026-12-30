function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const opens="open Lychrel196 DecimalDigits FoldedDecimal\nopen Audit295.Original24GlobalInterface";
 const pre="import P196.Direct196Nongrowth.SelectedSeedReturnBinding\n\n/-! SOURCE_ONLY_UNCOMPILED. This reduces the selected seed domain to its literal earlier prefix. It does not supply that prefix from a global first hit. -/\nnamespace "+I.namespace+"\n\n"+opens+"\nset_option autoImplicit false\nset_option Elab.async false\n";
 const names=["seed_selected_iff_literal_prefix","universal_seed_supplier_iff_literal_prefix"],headers=[I.pieces.prefixHeader,I.pieces.supplierHeader],proofs=[I.pieces.prefixProof,I.pieces.supplierProof];
 let source=pre+I.pieces.definitions+"\n";
 for(let i=0;i<2;i++)source+=headers[i]+" := "+proofs[i]+"\n";
 for(const n of names)source+="#print axioms "+n+"\n";source+="end "+I.namespace+"\n";
 let audit="import "+I.module+"\n\n"+opens+"\nopen "+I.namespace+"\nset_option autoImplicit false\n\n";
 for(let i=0;i<2;i++)audit+=headers[i].replace("theorem "+names[i],"example")+" := by\n  exact "+I.namespace+"."+names[i]+(I.arguments[i].length?" "+I.arguments[i].join(" "):"")+"\n\n#print axioms "+I.namespace+"."+names[i]+"\n\n";
 const ds=names.map(n=>P.decl(source,"theorem "+n));
 for(let i=0;i<2;i++)if(ds[i].names.join(",")!==I.arguments[i].join(","))throw Error("public domain");
 const metadata={schema:I.schema,status:I.status,module:I.module,source:pin(source),audit:pin(audit),publics:ds.map((d,i)=>({name:names[i],arity:d.names.length,domain:d.domain,result:d.result})),dependency:I.dependency.pin,qualifications:I.qualifications};
 const ledger={schema:"selected-seed-literal-prefix-ledger-v1",exactRecordFields:I.recordFields,otherCanonicalRows:I.canonicalRows,existingCanonicalSource:"DecimalDigits.canonical_exists and DecimalDigits.orbit_positive",tau:"T-6 retained literally; no subtraction rewrite or extra positive-time assumption",missingMathematics:"CommonFrame and K3NotNine must still imply LiteralSelectedPrefix T, or the complement must be closed independently. Neither is proved.",newActualCaller:false,original24Mutation:false};
 return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",ledger:JSON.stringify(ledger,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}
