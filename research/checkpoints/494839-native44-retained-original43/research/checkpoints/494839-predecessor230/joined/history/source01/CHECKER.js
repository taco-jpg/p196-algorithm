function check(api,sources,cone){
 const H=eval("("+load("fresh18_integrity_typed_source")+")")(),checks=[];
 const add=(id,x)=>checks.push({id,pass:!!x}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const r of [...api.own,...api.called]){const w=sources[r.module],id=r.module+"."+r.name;
 const cs=r.span.char_start??w.text.indexOf(r.full),ce=r.span.char_end??(cs+r.full.length);
 const bs=r.span.byte_start??r.span.start_byte,be=r.span.byte_end??r.span.end_byte;
 add(id+":source",eq(w.pin,r.source));add(id+":span",cs>=0&&w.text.slice(cs,ce)===r.full&&w.text.lastIndexOf(r.full)===cs);
 add(id+":utf8start",H.utf8(w.text.slice(0,cs)).length===bs);
 add(id+":utf8end",H.utf8(w.text.slice(0,ce)).length===be);
 add(id+":split",r.type+r.separator+r.body===r.full);
 for(const k of ["full","type","body"])add(id+":"+k,eq(H.pin(r[k]),r[k+"_pin"]));}
 for(const m of cone.modules){const w=sources[m.module];
 add(m.module+":whole",eq(H.pin(w.text),{git_blob:m.git_blob,bytes:m.bytes,sha256:m.sha256}));
 add(m.module+":imports",eq([...w.text.matchAll(/^import ([^\s]+)/gm)].map(x=>x[1]),m.imports));
 add(m.module+":order",m.imports.every(x=>x==="Std"||cone.order.indexOf(x)<cone.order.indexOf(m.module)));}
 const w=sources[api.subjects[0].module],t=w.text;
 add("counts",api.own.length===12&&api.called.length===36&&api.whole_sources.length===8&&api.prints.length===6&&cone.modules.length===37&&cone.counts.inherited_originals===25);
 add("prints",eq([...t.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.prints.map(x=>x.name)));
 add("no-holes",!/(^|\s)(sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe|partial)\s/m.test(t));
 add("shared-fields",t.includes("incoming.loC = outgoing.loA ∧ incoming.hiC = outgoing.hiA"));
 add("same-full-word",t.includes("Terminal73WholeIncoming.Run base width A B C incoming")&&t.includes("Terminal73WholeSuffix.Run base width C D E F outgoing"));
 add("first-no-emission",t.includes("SharedCuts (incoming 0) (outgoing 0) ∧")&&t.includes("SharedCuts (incoming 1) (outgoing 0) ∧"));
 add("ordinary-both-cuts",t.includes("SharedCuts (incoming i) (outgoing (i-1)) ∧")&&t.includes("SharedCuts (incoming (i+1)) (outgoing i)"));
 add("final-cuts",t.includes("SharedCuts (incoming width) (outgoing (width-1))"));
 add("final-forward",t.includes("(C.getD (width-1) 0 + (incoming width).loC)/10"));
 add("final-reverse",t.includes("(C.getD (width-1) 0 + (outgoing width).hiA)/10"));
 add("final-letter-consumed",t.includes("Terminal73WholeSuffix.endB base (outgoing (width-1)) (outgoing width)"));
 add("explicit-canonical-runs",t.includes("Terminal73WholeIncoming.caps_run width rows hc base hb hw")&&t.includes("Terminal73WholeSuffix.caps_run width rows hc base hb hw"));
 add("conditional-only",t.includes("(certificate : EmptyCertificate base) : False")&&!api.own.some(r=>r.kind==="instance"));
 add("no-missing-imports",cone.missing_imports.length===0);
 return {schema:"p196-terminal73-whole-join-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,total:checks.length,failures:checks.filter(x=>!x.pass),operations:{native:0,query:0,physical:0,original_endpoint:0}};
}
