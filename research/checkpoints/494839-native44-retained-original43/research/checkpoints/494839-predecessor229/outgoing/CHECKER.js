function check(api,sources,cone){
const H=eval("("+load("fresh18_integrity_typed_source")+")")(),cs=[];
const add=(id,x)=>cs.push({id,pass:!!x}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const r of [...api.own,...api.called]){
const w=sources[r.module],id=r.module+"."+r.name;
add(id+":source",eq(w.pin,r.source));add(id+":span",w.text.slice(r.span.char_start,r.span.char_end)===r.full);
add(id+":utf8-start",H.utf8(w.text.slice(0,r.span.char_start)).length===r.span.byte_start);
add(id+":utf8-end",H.utf8(w.text.slice(0,r.span.char_end)).length===r.span.byte_end);
add(id+":split",r.type+r.separator+r.body===r.full);
for(const k of ["full","type","body"])add(id+":"+k,eq(H.pin(r[k]),r[k+"_pin"]));}
for(const s of api.subjects){const w=sources[s.module];
add(s.module+":no-holes",!/(^|\s)(sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe|partial)\s/m.test(w.text));
add(s.module+":prints",eq([...w.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),api.prints.filter(x=>x.module===s.module).map(x=>x.name)));}
for(const m of cone.modules){const w=sources[m.module];
add(m.module+":whole",eq(H.pin(w.text),{git_blob:m.git_blob,bytes:m.bytes,sha256:m.sha256}));
add(m.module+":imports",eq([...w.text.matchAll(/^import ([^\s]+)/gm)].map(x=>x[1]),m.imports));
add(m.module+":order",m.imports.every(n=>n==="Std"||cone.order.indexOf(n)<cone.order.indexOf(m.module)));}
add("counts",api.own.length===20&&api.called.length===33&&api.whole_sources.length===7&&api.prints.length===3&&cone.modules.length===32&&cone.missing_imports.length===0);
return {schema:"p196-terminal73-whole-suffix-static-v1",status:cs.every(x=>x.pass)?"PASS":"FAIL",checks:cs,total:cs.length,failures:cs.filter(x=>!x.pass),operations:{native:0,physical:0,finite_state:0,original_endpoint:0}};}
