function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();
 const P=new Function(I.parser+";return{decl};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};};
 const opens=I.opens.join("\n");
 const pre=I.imports.map(m=>"import "+m).join("\n")+"\n\n"+I.statusComment+"\nnamespace "+I.namespace+"\n\n"+opens+"\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
 const p=I.pieces;
 const source=pre+p.definitions+p.scalars+p.privateFuture+"\n"+p.physicalHeader+" := "+p.physicalProof+"\n"+p.globalHeader+" := "+p.globalProof+"\n"+I.endpoints.map(e=>"#print axioms "+e.name).join("\n")+"\nend "+I.namespace+"\n";
 let audit="import "+I.module+"\n\n"+opens+"\nopen "+I.namespace+"\n\nset_option autoImplicit false\n\n";
 const publics=[];
 for(const e of I.endpoints){const d=P.decl(source,"theorem "+e.name);if(d.names.join(",")!==e.arguments.join(","))throw Error("ordered public arguments");publics.push({name:e.name,arguments:d.names,arity:d.names.length,domain:d.domain,result:d.result});audit+=e.header.replace("theorem "+e.name,"example")+" := by\n  exact "+I.namespace+"."+e.name+" "+e.arguments.join(" ")+"\n\n#print axioms "+I.namespace+"."+e.name+"\n\n";}
 const metadata={schema:"u15-fourth-fifth-metadata-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,namespace:I.namespace,source:pin(source),audit:pin(audit),publics,dependencies:I.dependencies.map(d=>({role:d.role,pin:d.artifact.pin,status:d.status})),qualifications:I.qualifications,sourceBuilds:1,native:0};
 const ledger={schema:"u15-fourth-fifth-ledger-v1",domain:"The same CommonFrame and K3NotNine only. Three earlier NG clocks, G0=11/G1=2 and U2=15 occur solely inside the conclusion.",physicalCalls:I.physicalCalls,globalCalls:I.globalCalls,frame:I.frame,retainedComplements:I.retainedComplements,newResult:"U3=9/10/11/14 with exact shared fourth-column carry relations; U3=14 implies U4<=1 in the global caller.",guard:"Uses the existing ThreeProfile literal E4 !=18, derived by the unchanged global hfull. No extra guard or later palindrome premise.",unresolved:["U3=9 and U3=10","incoming contradiction for U3=14","U3=11 fifth coefficient5..8","U2=16 and every other earlier outer history","global selected seed or P196"]};
 return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",ledger:JSON.stringify(ledger,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}