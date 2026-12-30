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
 add("counts",api.own.length===15&&api.called.length===37&&api.whole_sources.length===8&&api.prints.length===8&&cone.modules.length===37&&cone.counts.inherited_originals===25);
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
 const prev=load("suffix7376_join_api01");
 for(const r of prev.own)add("preserved:"+r.name,api.own.some(n=>n.name===r.name&&n.full===r.full));
 const inverse=load("suffix7376_join_width_inverse"),old=load("suffix7376_join_source01");
 let forward=old.text;for(const op of [...inverse.operations].reverse())forward=forward.slice(0,op.before_char_start)+op.after+forward.slice(op.before_char_end);
 let backward=t;for(const op of [...inverse.operations].reverse())backward=backward.slice(0,op.after_char_start)+op.before+backward.slice(op.after_char_end);
 add("whole-forward-inverse",forward===t);add("whole-backward-inverse",backward===old.text);
 add("imports-byte-exact",eq([...old.text.matchAll(/^import .+$/gm)].map(x=>x[0]),[...t.matchAll(/^import .+$/gm)].map(x=>x[0])));
 add("old-print-order",eq(api.prints.slice(0,6),prev.prints));
 add("minimum-explicit",t.includes("minimum ≤ width → Accepts base width C → False"));
 add("construction-exact",api.called.some(r=>r.name==="Construction"&&r.full==="def Construction : Prop :=\n  ∃ width rows, 23 ≤ width ∧ capsB width rows = true"));
 add("construction-premise",t.includes("(certificate : EmptyAbove 23 base) : ¬ Construction"));
 add("construction-same-witness",t.includes("caps_excluded_of_empty_above 23 width rows hcaps base hb\n    (by omega) hwidth certificate"));
 add("no-missing-imports",cone.missing_imports.length===0);
 return {schema:"p196-terminal73-whole-join-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,total:checks.length,failures:checks.filter(x=>!x.pass),operations:{native:0,query:0,physical:0,original_endpoint:0}};
}
