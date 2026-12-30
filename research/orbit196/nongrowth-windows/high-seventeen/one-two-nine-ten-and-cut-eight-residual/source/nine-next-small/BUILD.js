function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}};
 const ending="end "+I.module+"\n";
 if(!I.parent.source.raw.endsWith(ending))throw Error("Exact namespace ending");
 const declaration="\ntheorem "+I.endpoint+"\n    "+I.domain+" :\n    "+I.result+" := "+I.proof+"\n\n#print axioms "+I.endpoint+"\n";
 const source=I.parent.source.raw.slice(0,-ending.length)+declaration+ending;
 const audit=I.parent.audit.raw+"\nexample : ∀ "+I.domain+",\n    "+I.result+" := by\n  exact "+I.module+"."+I.endpoint+"\n\n#print axioms "+I.module+"."+I.endpoint+"\n";
 const old=JSON.parse(I.parent.metadata.raw),d=P.decl(source,"theorem "+I.endpoint);
 const metadata=JSON.stringify({schema:"p196-additive-endpoints-v1",status:I.status,module:I.module,source:pin(source),audit:pin(audit),parent:I.parent.source.pin,complete_parent_metadata:old,new_endpoint:{name:I.endpoint,arity:d.names.length,arguments:d.names,complete_type:"∀ "+d.domain+", "+d.result},native:0},null,2)+"\n";
 const delta=JSON.stringify({schema:"p196-four-small-next-delta-v1",parent_source:I.parent.source.pin,parent_audit:I.parent.audit.pin,source:pin(source),audit:pin(audit),whole_parent_source_retained:true,whole_parent_audit_prefix_retained:true,prelude_from:"three_growing_four_eighteen_next_nine",new_declaration:declaration,new_arity:20,math:"Fnext≤3 forces actual low/reflected bits00; A=Fnext+4, E=Fnext+11, D=Fnext+9≥9.",native:0},null,2)+"\n";
 return Object.fromEntries(Object.entries({source,audit,metadata,delta}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}