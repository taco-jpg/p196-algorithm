function buildFifteenHigh(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,compact};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}};
 let source=I.original.source.raw;
 for(const [before,after]of I.changes){if(source.split(before).length!==2)throw Error("replacement multiplicity "+before);source=source.replace(before,after);}
 let inverse=source;for(const [before,after]of [...I.changes].reverse()){if(inverse.split(after).length!==2)throw Error("inverse multiplicity "+after);inverse=inverse.replace(after,before);}
 if(inverse!==I.original.source.raw)throw Error("whole-source inverse");
 const d=P.decl(source,"theorem "+I.endpoint),old=P.decl(I.original.source.raw,"theorem fifteen_nine_forces_preceding_three");
 if(d.names.length!==I.arity)throw Error("arity");
 if(P.compact(d.groups.slice(0,-1).map(g=>g.raw).join("\n"))!==P.compact(old.groups.slice(0,-1).map(g=>g.raw).join("\n")))throw Error("old37 domain");
 const audit="import "+I.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\nexample "+d.domain+" :\n    "+d.result+" := by\n  exact @"+I.module+"."+I.endpoint+" "+d.names.join(" ")+"\n\n#print axioms "+I.module+"."+I.endpoint+"\n";
 const metadata={schema:"p196-source-endpoint-v1",status:I.status,module:I.module,endpoint:I.endpoint,arity:I.arity,argument_names:d.names,domain:d.domain,result:d.result,source:pin(source),audit:pin(audit),imports:["P196.Foundations.LychrelDigitSums"],original:I.original.source.pin,scope:I.scope};
 const delta={schema:"p196-exact-nine-high-source-delta-v1",original:I.original.source.pin,current:pin(source),changes:I.changes,wholeSourceInverse:true,unchangedHelperCount:4,unchangedProofSuffix:"from have hDRange through the final constructor",scope:I.scope};
 return{source,audit,metadata:JSON.stringify(metadata,null,2)+"\n",delta:JSON.stringify(delta,null,2)+"\n"};
}