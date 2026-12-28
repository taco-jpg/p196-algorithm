function checkEarlyFourteen(X,H){
 const A=X.api,P=X.projection,O=X.previousProjection;
 const C=(function checkSourceApi(A,H){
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
})(A,H),ck=(id,pass)=>C.checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("fixed-counts",eq(A.counts,{own:20,called:19,whole_sources:12,prints:18}));
 ck("fixed-cone",eq(P.counts,{new:2,preceding_pending:2,accepted_imports:30,total_modules:34,own_prints:18}));
 ck("thirty-originals-preserved",eq(P.accepted_rows,O.accepted_rows));ck("preceding-pair-preserved",eq(P.prior_pending_subjects,O.subjects));
 const pos=new Map(P.dependency_order.map((m,i)=>[m,i]));ck("thirty-four-unique",pos.size===34);
 for(const m of P.dependency_order)for(const d of P.complete_import_map[m])ck("order:"+m+"<-"+d,d==="Std"||pos.has(d)&&pos.get(d)<pos.get(m));
 for(const s of A.whole_sources.filter(s=>A.own.some(r=>r.module===s.module))){
  ck("imports:"+s.module,eq(Array.from(s.source_text.matchAll(/^import (\S+)$/gm),m=>m[1]),P.complete_import_map[s.module]));
  ck("all-declarations:"+s.module,eq(Array.from(s.source_text.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_']+)/gm),m=>m[1]),A.own.filter(r=>r.module===s.module).map(r=>r.name)));
  ck("all-audits:"+s.module,eq(Array.from(s.source_text.matchAll(/^#print axioms ([^\n]+)$/gm),m=>m[0]),A.prints.filter(p=>p.module===s.module).map(p=>p.command)));
  ck("no-by-contra:"+s.module,!/\bby_contra\b/.test(s.source_text));
  ck("fixed-limits:"+s.module,s.source_text.includes("maxHeartbeats 8000000")&&s.source_text.includes("maxRecDepth 10000"));
 }
 const caps=A.own.filter(r=>r.name.startsWith("caps_"));ck("six-caps-endpoints",caps.length===6);
 for(const r of caps){ck("same-caps:"+r.name,r.type.includes("(width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)"));ck("same-base:"+r.name,r.type.includes("(base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)"));}
 const get=n=>A.own.find(r=>r.name===n);
 ck("head10-eleven",get("caps_phase5_71414_excluded").body.includes("headDomain (base+10)=[11]"));
 ck("depth2-depth3-carry",get("caps_phase5_71414_excluded").body.includes("rw [value6,cut6,cuts.2.1] at rec6"));
 ck("depth4-depth5-carry",get("caps_base_17361114_sixth_cover").body.includes("rw [value1,cut1,forced] at rec1"));
 ck("modulo-base",get("caps_next_base_17361114_sixth_cover").body.includes("(nextBase_allowed base hb)"));
 ck("intervals",get("caps_base_17361114_sixth_cover").type.endsWith("(4≤u ∧ u≤8) ∨ (13≤u ∧ u≤18)"));
 ck("low-or-nine",get("caps_next_base_17361114_low_sixth_excluded").type.includes("(hu : u≤3 ∨ u=9)"));
 ck("no-held-manager",!P.dependency_order.some(m=>/Terminal73TwoCell|Terminal73ThreeCell|Terminal73Whole/.test(m)));
 return{schema:"p196-early-fourteen-sixth-static-comparison-v1",count:C.checks.length,passed:C.checks.filter(c=>c.pass).length,failed:C.checks.filter(c=>!c.pass),checks:C.checks};
}
