function build(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();
 const P=new Function(I.parser+";return{decl};")();
 const pin=raw=>{const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)}};
 if(I.helper_donor.source.raw.slice(I.helper_donor.start,I.helper_donor.end)!==I.helpers)throw Error("Literal helper provenance");
 const preamble="import P196.Foundations.LychrelDigitSums\n\n/-! SOURCE_ONLY_UNCOMPILED. Actual-column forced-zero and preceding-three implications for the high17 nine/eleven/fourteen branch. -/\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\nnamespace "+I.module+"\n\n";
 const declarations=I.endpoints.map(e=>"theorem "+e.name+"\n    "+e.domain+" :\n    "+e.result+" := "+e.proof+"\n\n#print axioms "+e.name+"\n").join("\n");
 const source=preamble+I.helpers+"\n"+declarations+"\nend "+I.module+"\n";
 const audit="import "+I.module+"\n\nset_option autoImplicit false\nset_option Elab.async false\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+I.endpoints.map(e=>"example : ∀ "+e.domain+",\n    "+e.result+" := by\n  exact "+I.module+"."+e.name+"\n\n#print axioms "+I.module+"."+e.name+"\n").join("\n");
 const endpoints=I.endpoints.map(e=>{const d=P.decl(source,"theorem "+e.name);if(d.names.length!==e.arity)throw Error("Arity "+e.name);return{name:e.name,arity:d.names.length,arguments:d.names,complete_type:"∀ "+d.domain+", "+d.result};});
 const metadata=JSON.stringify({schema:"p196-source-endpoints-v1",status:I.status,module:I.module,source:pin(source),audit:pin(audit),endpoints,imports:["P196.Foundations.LychrelDigitSums"],native:0},null,2)+"\n";
 const ledger=JSON.stringify({schema:"p196-nine-eleven-fourteen-obstruction-ledger-v1",source:pin(source),audit:pin(audit),helpers:{source:I.helper_donor.source.pin,start:I.helper_donor.start,end:I.helper_donor.end,literal:true},lookup:I.lookup,new_math:I.math,retained_free_ports:["Every reflected-after bit is bounded explicitly and fixed only by an actual column equation.","The previous8/17 alternatives are included in the public domain; the forced17 conclusion is proved.","No tail, extra guard, actual196 occurrence or complete-history construction claim."],native:0},null,2)+"\n";
 return Object.fromEntries(Object.entries({source,audit,metadata,ledger}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}