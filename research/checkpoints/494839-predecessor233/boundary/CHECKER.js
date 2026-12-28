function checkBoundary(A,inv,H){
 const base=(function checkSourceApi(A,H){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("own-count",A.own.length===A.counts.own);ck("called-count",A.called.length===A.counts.called);ck("whole-count",A.whole_sources.length===A.counts.whole_sources);ck("print-count",A.prints.length===A.counts.prints);
 ck("own-names-unique",new Set(A.own.map(r=>r.qualified_name)).size===A.own.length);
 for(const s of A.whole_sources){ck("source:"+s.module,eq(H.pin(s.source_text),s.pin));}
 for(const r of [...A.own,...A.called]){
  const s=A.whole_sources.find(s=>s.pin.git_blob===r.source.git_blob),a=r.span.byte_start??r.span.start_byte,b=r.span.byte_end??r.span.end_byte;
  ck("source-found:"+r.qualified_name,!!s);if(!s)continue;
  ck("full-span:"+r.qualified_name,H.sha256Bytes(H.utf8(s.source_text).slice(a,b))===r.full_pin.sha256);
  ck("full-identity:"+r.qualified_name,eq(H.pin(r.full),r.full_pin));
  ck("type-identity:"+r.qualified_name,eq(H.pin(r.type),r.type_pin));
  ck("body-identity:"+r.qualified_name,eq(H.pin(r.body),r.body_pin));
  ck("whole-decomposition:"+r.qualified_name,r.type+r.separator+r.body===r.full);
 }
 for(const p of A.prints){ck("print-own:"+p.name,A.own.some(r=>r.qualified_name===p.name&&r.module===p.module));ck("print-exact:"+p.name,A.whole_sources.find(s=>s.module===p.module).source_text.includes(p.command+"\n"));}
 for(const mod of new Set(A.own.map(r=>r.module))){
  const s=A.whole_sources.find(s=>s.module===mod);
  ck("no-holes:"+mod,!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(s.source_text));
  ck("autoImplicit:"+mod,s.source_text.includes("set_option autoImplicit false"));
  ck("async:"+mod,s.source_text.includes("set_option Elab.async false"));
 }
 return{schema:"p196-terminal73-incoming-trap-source-api-comparison-v1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks};
})(A,H);
 const checks=[...base.checks],ck=(id,pass)=>checks.push({id,pass:!!pass});
 ck("additive-whole-forward",inv.checks.forward);ck("additive-whole-reverse",inv.checks.reverse);ck("additive-exact-three-insertions",inv.edits.length===3);ck("additive-old-prints",inv.checks.old_prints_retained);
 for(const r of inv.checks.old_declarations)ck("old-declaration-exact:"+r.name,r.exact);
 const joins=A.whole_sources.filter(s=>A.own.some(r=>r.module===s.module)).flatMap(s=>[...s.source_text.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>({from:s.module,to:m[1],source:A.whole_sources.find(x=>x.module===m[1])?.pin??null})));
 for(const j of joins)ck("new-import:"+j.from+"=>"+j.to,!!j.source);
 const con=A.own.find(r=>r.name==="caps_third18_excluded"),seventeen=A.own.find(r=>r.name==="caps_third17_boundary_profile");
 ck("18-exact-width-four",con.type.includes("(hw : 4 ≤ width)"));ck("18-exact-third-premise",con.type.includes("getD 2 0 = 18"));ck("18-actual-incoming-trap-used",con.body.includes("caps_eighteen_hiC3_zero"));ck("18-exact-low-selector",con.body.includes("low.2.2.2.2.1"));ck("18-actual-boundary-exclusion-used",con.body.includes("caps_third76_nine_ten_excluded"));
 ck("17-exact-width-four",seventeen.type.includes("(hw : 4 ≤ width)"));ck("17-actual-caps-run-used",seventeen.body.includes("caps_run width rows hc b hb"));ck("17-both-distinct-cuts",seventeen.type.includes("scalarCarry (b+73)")&&seventeen.type.includes("scalarCarry (b+75)"));ck("17-exact-actual-nextbase",seventeen.type.includes("rows.getD ((b+80)%240) []"));
 const tr=A.own.find(r=>r.name==="caps_transport");
 for(const [phase,depth]of [[76,3],[77,2],[78,2],[79,2]])ck("actual-inlet:"+phase+":"+depth,tr.full.includes("actualInlet rows b "+phase+" "+depth));
 ck("exact79-bridge",tr.body.includes("LatePrefixBoundary.caps_phase79_partial_edge"));ck("exact-normalized-zero-pullback",tr.body.includes("caps_next_base_second"));
 return{schema:"p196-terminal76-boundary-source-api-comparison-v1",status:"STATIC_SOURCE_ONLY",count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks};
}
