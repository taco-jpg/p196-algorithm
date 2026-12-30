function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function verify(x){if(x&&typeof x==="object"){if(typeof x.raw==="string"&&x.pin){const p=pin(x.raw);for(const k of["git_blob","bytes","sha256"])if(p[k]!==x.pin[k])throw Error("input identity "+x.pin.git_blob);}else for(const v of Object.values(x))verify(v);}}
verify({donor:I.donor,small:I.small,foundation:I.foundation});
const source="import "+I.small.module+"\n\n/-! SOURCE_ONLY_UNCOMPILED. Reuse the existing two-growing profile on previous F/A/E nine/thirteen/nine, lower zero/one/one and previous reflected zero/one/one. The exact E-to-D growth yields D+5=F and D at most four. Current D reflected and next lower zero follow from actual small-column constraints; later reflected ports remain free. -/\n"+I.settings+"\nnamespace "+I.module+"\n\n"+I.helpers+I.header+" := "+I.proof+"\n#print axioms "+I.endpoint+"\nend "+I.module+"\n";
const d=P.decl(source,"theorem "+I.endpoint),fq=I.module+"."+I.endpoint;
if(d.names.length!==21)throw Error("full21");
const audit="import "+I.module+"\n\nopen FoldedDecimal\n\nexample "+d.domain+" :\n    "+d.result+" := by\n  exact "+fq+" "+d.names.join(" ")+"\n\n#print axioms "+fq+"\n";
const metadata={schema:"p196-seven-four-upper-following-endpoints-v1",status:I.status,module:I.module,endpoints:[{name:I.endpoint,arity:21,arguments:d.names,domain:d.domain,complete_type:"∀ "+d.domain+", "+d.result}],source:pin(source),audit:pin(audit),supplier:I.small.source.pin,helperDonor:I.donor.source.pin,native:0};
return Object.fromEntries(Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n"}).map(([k,raw])=>[k,{raw,pin:pin(raw)}]));
}