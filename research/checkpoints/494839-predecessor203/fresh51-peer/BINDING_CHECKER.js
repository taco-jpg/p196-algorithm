function auditFresh51Bindings(docs,api,H){
const rows=[],j=JSON.stringify;function ck(label,a,e){rows.push({label,pass:j(a)===j(e),actual:a,expected:e});}
const byPath=new Map(docs.map(d=>[d.path,d]));
ck("source-map count",api.source_map.length,33);ck("whole reference count",api.reference_texts.length,21);
for(const r of api.reference_texts){const d=byPath.get(r.path);if(!d)throw Error("missing reference path "+r.path);ck("embedded full reference:"+r.module,H.pin(r.text),d.pin);ck("reference descriptor:"+r.module,r.pin,d.pin);}
for(const m of api.source_map){const d=byPath.get(m.path);if(!d)throw Error("missing source-map path "+m.path);ck("module source pin:"+m.module,m.pin,d.pin);ck("module imports:"+m.module,[...d.text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),m.imports);ck("physical module basename:"+m.module,m.path.split("/").pop().replace(/\.lean(?:\.txt)?$/,""),m.module.split(".").pop());}
for(const r of api.own.concat(api.called)){const d=byPath.get(r.source_file);ck("exact declaration source path:"+r.qualified_name,d?.pin??null,r.source);}
return{schema:"p196-fresh51-complete-source-api-binding-supplement-v1",status:rows.every(r=>r.pass)?"PASS":"FAIL",counts:{checks:rows.length,failed:rows.filter(r=>!r.pass).length},rows,qualification:"Source/path/import metadata only; no temporal predicate, query, compiler or native action."};
}