function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();
 const pin=raw=>({git_blob:H.gitBlob(H.utf8(raw)),bytes:H.utf8(raw).length,sha256:H.sha256(H.utf8(raw))});
 const header=I.endpoint+"\n"+I.domain+" :\n    "+I.result;
 const source=I.importLine+"\n\n/-! SOURCE_ONLY_UNCOMPILED. Two nongrowing actual columns with lower carries one/one, reflected D zero, and a U/R reflected sum at most one exclude current D eight. All following reflected bits remain free. -/\n"+I.settings+"\n\nnamespace "+I.namespace+"\n\n"+I.helpers+"theorem "+header+" := by\n"+I.body+"\nend "+I.namespace+"\n";
 const args="d u r L i hd hu hr hi hDNG hUNG hDU hUR hDLow hULow hDBack hBackSum";
 const audit="import "+I.module+"\n\n"+I.settings+"\n\nopen "+I.namespace+"\n\nexample\n"+I.domain+" :\n    "+I.result+" := by\n  exact "+I.endpoint+" "+args+"\n\n#print axioms "+I.namespace+"."+I.endpoint+"\n";
 const metadata=JSON.stringify({schema:"direct196.generic17.metadata.v1",status:I.status,module:I.module,endpoint:I.endpoint,arity:I.arity,source:pin(source),audit:pin(audit),donor:I.donor.authority,scope:I.scope,helper_names:I.helperNames,native:0,host:0,old_suite_replay:0,new_enumeration:0},null,2)+"\n";
 return {source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},metadata:{raw:metadata,pin:pin(metadata)}};
}