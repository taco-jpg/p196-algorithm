function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const pre=I.imports.map(x=>"import "+x).join("\n")+"\n\n"+I.statusComment+"\nnamespace "+I.namespace+"\n\n"+I.opens.join("\n")+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
 const source=pre+I.pieces.boundary+"\n"+I.endpoints.map(e=>I.pieces[e.key+"Header"]+" := "+I.pieces[e.key+"Proof"]+"\n").join("\n")+"\n"+I.endpoints.map(e=>"#print axioms "+e.name).join("\n")+"\nend "+I.namespace+"\n";
 let audit="import "+I.module+"\n\n"+I.opens.join("\n")+"\nopen "+I.namespace+"\n\nset_option autoImplicit false\n\n";
 const publics=[];
 for(const e of I.endpoints){const d=P.decl(source,"theorem "+e.name);if(d.names.join(",")!==e.arguments.join(","))throw Error("public ordered names");publics.push({name:e.name,arguments:d.names,arity:d.names.length,domain:d.domain,result:d.result});audit+=e.header.replace("theorem "+e.name,"example")+" := by\n  exact "+I.namespace+"."+e.name+" "+e.arguments.join(" ")+"\n\n#print axioms "+I.namespace+"."+e.name+"\n\n";}
 const metadata={schema:"u15-incoming-fourteen-metadata-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,namespace:I.namespace,source:pin(source),audit:pin(audit),publics,dependencies:I.dependencies.map(d=>({role:d.role,pin:d.artifact.pin,status:d.status})),qualification:I.qualification,sourceBuilds:1,native:0};
 const ledger={schema:"u15-incoming-fourteen-ledger-v1",physical:I.physicalCalls,canonical:I.canonicalCalls,global:I.globalCalls,index:I.indexLedger,retained:I.retained,conclusion:"Under original CommonFrame/K3NotNine and conclusion-side U15 inlet, U3=14 is impossible; U3=9/10/11 remain."};
 return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",ledger:JSON.stringify(ledger,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}