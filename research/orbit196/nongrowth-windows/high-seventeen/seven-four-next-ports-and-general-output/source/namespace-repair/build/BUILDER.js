function build(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")();
function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
const outputs={},deltas=[];
for(const m of I.modules){
for(const k of["source","audit","metadata"]){const p=pin(m[k].raw);for(const a of["git_blob","bytes","sha256"])if(p[a]!==m[k].pin[a])throw Error("old input identity "+m.key+"/"+k+"/"+a);}
if(m.source.raw.split(I.oldLine).length!==2||m.audit.raw.split(I.oldLine).length!==2)throw Error("nonunique open line "+m.key);
const source=m.source.raw.replace(I.oldLine,I.newLine),audit=m.audit.raw.replace(I.oldLine,I.newLine);
if(source.replace(I.newLine,I.oldLine)!==m.source.raw||audit.replace(I.newLine,I.oldLine)!==m.audit.raw)throw Error("inverse "+m.key);
for(const e of m.endpoints){const old=P.decl(m.source.raw,"theorem "+e.name),now=P.decl(source,"theorem "+e.name);if(old.header!==now.header||old.body!==now.body||now.names.length!==e.arity)throw Error("public changed "+m.key);}
const metadata=JSON.parse(m.metadata.raw);metadata.source=pin(source);metadata.audit=pin(audit);metadata.namespace_repair={reason:I.reason,old_source:m.source.pin,old_audit:m.audit.pin,old_metadata:m.metadata.pin,original_reproduction:m.original_reproduction,oldLine:I.oldLine,newLine:I.newLine,public_types_and_proof_bodies_literal:true,native:0};
for(const[k,raw]of Object.entries({source,audit,metadata:JSON.stringify(metadata,null,2)+"\n"}))outputs[m.key+"_"+k]={raw,pin:pin(raw)};
deltas.push({key:m.key,module:m.module,oldSource:m.source.pin,newSource:pin(source),oldAudit:m.audit.pin,newAudit:pin(audit),operation:{find:I.oldLine,replace:I.newLine},scope:"one line in source and audit only; no header or proof-body change"});
}
const raw=JSON.stringify({schema:"p196-five-module-namespace-repair-delta-v1",reason:I.reason,deltas,native:0,math_change:false},null,2)+"\n";outputs.delta={raw,pin:pin(raw)};return outputs;
}