function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
 const p=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),domain=p.domain+"\n    "+I.new_domain,result="("+p.result+") ∧\n    ("+I.extra+")";
 const source=["import "+I.parent.module,"import P196.Direct196Nongrowth.OlderHighAdjacentBounds","","/-! SOURCE_ONLY_UNCOMPILED. Complete parent retained. Existing growing and three-nongrowing bounds exclude the fourteen/two-three successor family; no new scalar census. -/",I.settings,"namespace "+I.module,"","theorem "+I.endpoint+"\n    "+domain+" :\n    "+result+" := "+I.proof,"","#print axioms "+I.endpoint,"end "+I.module,""].join("\n");
 const d=P.decl(source,"theorem "+I.endpoint);if(d.names.length!==34)throw Error("full34 arity");
 const audit=["import "+I.module,"",I.settings,"","example "+domain+" :\n    "+result+" := by","  exact "+I.module+"."+I.endpoint+" "+d.names.join(" "),"","#print axioms "+I.module+"."+I.endpoint,""].join("\n");
 const metadata=JSON.stringify({schema:"p196-high17-fourteen-small-thirteenth-endpoints-v1",status:I.status,module:I.module,endpoints:[{name:I.endpoint,arity:34,arguments:d.names,complete_type:"∀ "+domain+", "+result}],source:pin(source),audit:pin(audit),parent:I.parent.source.pin,bounds:I.bounds.pin,native:0},null,2)+"\n";
 return Object.fromEntries(Object.entries({source,audit,metadata,note:I.plan_raw}).map(([n,raw])=>[n,{raw,pin:pin(raw)}]));
}