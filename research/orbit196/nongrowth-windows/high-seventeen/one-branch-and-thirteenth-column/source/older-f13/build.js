function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
 const p=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),domain=p.domain+"\n    (hRoomAfter : i+4<N)",result="("+p.result+") ∧\n    ("+I.extra+")";
 const setup=new Function(I.setup_builder+";return makeSetup;")()(),proof=I.proof_start+setup+I.proof_end;
 const source=["import "+I.parent.module,"","/-! SOURCE_ONLY_UNCOMPILED. Whole old32 retained. The older K11=11 branch is narrowed by the exact next-column future union; both M phases and the mixed reflected boundary remain explicit. -/",I.settings,"namespace "+I.module,"",I.helpers,"","theorem "+I.endpoint+"\n    "+domain+" :\n    "+result+" := "+proof,"","#print axioms "+I.endpoint,"end "+I.module,""].join("\n");
 const d=P.decl(source,"theorem "+I.endpoint);
 if(d.names.length!==33)throw Error("full33 arity");
 const audit=["import "+I.module,"",I.settings,"","example "+domain+" :\n    "+result+" := by","  exact "+I.module+"."+I.endpoint+" "+d.names.join(" "),"","#print axioms "+I.module+"."+I.endpoint,""].join("\n");
 const metadata=JSON.stringify({schema:"p196-high17-nine-thirteenth-matched-endpoints-v1",status:I.status,module:I.module,endpoints:[{name:I.endpoint,arity:33,arguments:d.names,complete_type:"∀ "+domain+", "+result}],source:pin(source),audit:pin(audit),parent:I.parent.source.pin,native:0},null,2)+"\n";
 return Object.fromEntries(Object.entries({source,audit,metadata,note:I.note}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}