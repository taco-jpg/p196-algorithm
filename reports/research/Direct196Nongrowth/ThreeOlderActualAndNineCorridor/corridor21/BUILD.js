function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),pin=raw=>({git_blob:H.gitBlob(H.utf8(raw)),bytes:H.utf8(raw).length,sha256:H.sha256(H.utf8(raw))});
 const source=I.importLine+"\n\n/-! "+I.status+". "+I.comment+" -/\n"+I.settings+"\n\nnamespace "+I.namespace+"\n\n"+I.helpers+I.endpoints.map(e=>"theorem "+e.name+"\n"+e.domain+" :\n    "+e.result+" := by\n"+e.body).join("\n")+"\nend "+I.namespace+"\n";
 const audit="import "+I.module+"\n\n"+I.settings+"\n\nopen "+I.namespace+"\n\n"+I.endpoints.map(e=>"example\n"+e.domain+" :\n    "+e.result+" := by\n  exact "+e.name+" "+e.args+"\n\n#print axioms "+I.namespace+"."+e.name+"\n").join("\n");
 const metadata=JSON.stringify({schema:"direct196.d3-nine-corridor-metadata.v1",status:I.status,module:I.module,endpoints:I.endpoints.map(e=>({name:e.name,arity:e.arity})),source:pin(source),audit:pin(audit),scope:I.scope,donor:I.donor.authority,helpers:I.helperNames,native:0,old_suite_replay:0,new_enumeration:0},null,2)+"\n";
 return{source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},metadata:{raw:metadata,pin:pin(metadata)}};
}