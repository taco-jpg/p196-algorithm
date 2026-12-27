function build(I){
const H=new Function(I.hash_helper+";return {utf8,sha256,gitBlob};")();
const pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
const ns="P196.Direct196Nongrowth."+I.module;
const options="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization Direct196Nongrowth\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
const helpers=I.helper_names.map(n=>block(I.donor.raw,"private theorem "+n));
const source="import P196.Direct196Nongrowth.GroupThreeSevenTenElevenFuture\n\n/-! SOURCE_ONLY_UNCOMPILED. Narrow actual-carry obstruction; old prefix helpers are literal copies. -/\n"+options+"\nnamespace "+ns+"\n\n"+helpers.join("\n\n")+"\n\ntheorem "+I.endpoint+"\n    "+I.domain+" :\n    "+I.result+" := "+I.proof+"\n#print axioms "+I.endpoint+"\n\nend "+ns+"\n";
const audit="import "+ns+"\n\n"+options+"\nnamespace P196.Audit."+I.module+"\n\ntheorem full_type\n    "+I.domain+" :\n    "+I.result+" := by\n  exact "+ns+"."+I.endpoint+" f L hf hRoom hPrefix hEight hNinth\n\n#print axioms full_type\n\nend P196.Audit."+I.module+"\n";
const metadata=JSON.stringify({schema:"p196-source-endpoints-v1",status:I.status,module:ns,endpoints:[{name:I.endpoint,arguments:7,source:pin(source),audit:pin(audit)}],helper_copies:I.helper_names.map((n,i)=>({name:n,pin:pin(helpers[i])})),source_authority:I.donor.pin,prior_peer:I.existing_peer,native:0},null,2)+"\n";
return {source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},metadata:{raw:metadata,pin:pin(metadata)}};
}