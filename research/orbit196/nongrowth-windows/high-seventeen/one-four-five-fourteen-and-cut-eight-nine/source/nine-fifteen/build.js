function build(I){
const H=new Function(I.hash_helper+";return{utf8,gitBlob,sha256};")(),P=new Function(I.parser+";return{decl};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const out={};
for(const key of ["future","older"]){
 const x=I[key],src=x.imports.map(z=>"import "+z).join("\n")+"\n\n/-! SOURCE_ONLY_UNCOMPILED. Exact same-frame high17 fifteen-twelve continuation. -/\n"+I.settings+"\nnamespace "+x.module+"\n\n"+x.helpers+"\n\n"+"theorem "+x.endpoint+"\n    "+x.domain+" :\n    "+x.result+" := "+x.proof+"\n\n#print axioms "+x.endpoint+"\nend "+x.module+"\n";
 const fq=x.module+"."+x.endpoint,d=P.decl(src,"theorem "+x.endpoint);
 if(d.names.length!==x.arity)throw Error("arity "+key);
 const aud="import "+x.module+"\n\n"+I.settings+"\n\nexample\n    "+x.domain+" :\n    "+x.result+" := by\n  exact "+fq+" "+d.names.join(" ")+"\n\n#print axioms "+fq+"\n";
 const meta=JSON.stringify({schema:"p196-high17-fifteen-twelve-next-endpoints-v1",status:I.status,module:x.module,endpoints:[{name:x.endpoint,arity:d.names.length,arguments:d.names,complete_type:"∀ "+d.domain+", "+d.result}],source:pin(src),audit:pin(aud),native:0},null,2)+"\n";
 for(const[n,raw]of Object.entries({source:src,audit:aud,metadata:meta}))out[key+"_"+n]={raw,pin:pin(raw)};
}
out.plan={raw:JSON.stringify(I.plan,null,2)+"\n",pin:pin(JSON.stringify(I.plan,null,2)+"\n")};return out;
}