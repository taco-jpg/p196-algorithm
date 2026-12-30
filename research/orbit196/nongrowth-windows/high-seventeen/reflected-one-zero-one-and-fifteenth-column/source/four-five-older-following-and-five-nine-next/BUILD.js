function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
const pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))}),out={};
function module(prefix,m,eps){
 const source=m.imports.map(x=>"import "+x).join("\n")+"\n\n/-! SOURCE_ONLY_UNCOMPILED. Nine-arm following-column restrictions with actual carry ports and unchanged widths. -/\n"+I.settings+"\nnamespace "+m.module+"\n\n"+m.helpers+"\n\n"+eps.map(e=>"theorem "+e.name+"\n    "+e.domain+" :\n    "+e.result+" := "+e.proof+"\n\n#print axioms "+e.name).join("\n\n")+"\nend "+m.module+"\n";
 const audit="import "+m.module+"\n\n"+I.settings+"\n\n"+eps.map(e=>"example : ∀ "+e.domain+",\n    "+e.result+" := by\n  exact "+m.module+"."+e.name+"\n\n#print axioms "+m.module+"."+e.name).join("\n\n")+"\n";
 const endpoints=eps.map(e=>{const d=P.decl(source,"theorem "+e.name);if(d.names.length!==e.arity)throw Error("arity "+e.name+" "+d.names.length);return{name:e.name,arity:e.arity,arguments:d.names,complete_type:"∀ "+d.domain+", "+d.result};});
 const metadata=JSON.stringify({schema:"p196-nine-arm-four-five-endpoints-v1",status:I.status,module:m.module,endpoints,source:pin(source),audit:pin(audit),imports:m.imports,native:0},null,2)+"\n";
 for(const[k,raw]of Object.entries({source,audit,metadata}))out[prefix+"_"+k]={raw,pin:pin(raw)};
}
module("older",I.older,[{name:I.older.endpoint,arity:I.older.arity,domain:I.older.domain,result:I.older.result,proof:I.older.proof}]);
module("future",I.future,I.future.endpoints);
const raw=JSON.stringify(I.plan,null,2)+"\n";out.plan={raw,pin:pin(raw)};return out;
}