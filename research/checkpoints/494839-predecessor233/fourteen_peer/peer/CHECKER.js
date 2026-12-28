function checkFourteen(A,S,I,prior,H){
 const N={...A,whole_sources:S,prints:A.prints.map(p=>{const r=A.own.find(r=>r.module===p.module&&(r.name===p.name||r.qualified_name===p.name));if(!r)throw Error("print");return{...p,name:r.qualified_name,command:"#print axioms "+r.name};})};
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
})(N,H),checks=[...base.checks],ck=(id,p)=>checks.push({id,pass:!!p});
 for(const s of A.subjects){const full=S.find(x=>x.pin.git_blob===s.pin.git_blob);for(const m of full.source_text.matchAll(/^import (.+)$/gm))ck("subject-import:"+s.module+"=>"+m[1],S.some(x=>x.module===m[1]));}
 for(const r of A.own){const x=I.artifacts.find(x=>x.path===r.source_file);ck("own-index-path:"+r.qualified_name,x?.pin.git_blob===r.source.git_blob);}
 let matched=0;for(const r of A.called){const p=[...prior.own,...prior.called].find(x=>x.qualified_name===r.qualified_name&&x.source.git_blob===r.source.git_blob);if(p){matched++;ck("exact-prior-reference:"+r.qualified_name,r.full===p.full);}}
 const byName=n=>A.own.find(r=>r.name===n);
 ck("literal-bad76",byName("bad76").body.includes("[[1,2,12,17],[1,2,12,18],[1,2,13,9],[1,2,14,0]]"));
 ck("literal-bad77",byName("bad77").body.includes("[[3,5,11],[3,5,12],[3,6,3],[3,6,4],[3,7,5]]"));
 ck("literal-bad78",byName("bad78").body.includes("[[7,11],[7,12],[7,14]]"));
 ck("core-four-whole-columns",["columns 0","columns 1","columns 2","columns 3"].every(x=>byName("outgoing_run_fourteen_nine").body.includes(x)));
 ck("core-exact-inlet4",byName("outgoing_run_fourteen_nine").type.includes("(hin : (s 4).hiA = 0)"));
 ck("actual-canonical-run",byName("caps_fourteen_nine_phase76").body.includes("Terminal73WholeSuffix.actualState")&&byName("caps_fourteen_nine_phase76").body.includes("Terminal73WholeSuffix.caps_run"));
 ck("actual-inlet-from-same-third14-supplier",byName("caps_fourteen_nine_phase76").body.includes("Terminal73MiddleThird.caps_third14_fourth"));
 ck("both-76-bits",byName("fourteen_step76").body.includes("c = 0 ∨ c = 1"));
 ck("both-77-bits",byName("fourteen_step77").body.includes("c = 0 ∨ c = 1"));
 ck("76-depth4-carry",byName("caps_bad76_excluded").body.includes("(b+76) []).drop 4"));
 ck("77-depth3-carry",byName("caps_bad76_excluded").body.includes("(b+77) []).drop 3"));
 ck("same-row-take-bridge",byName("caps_bad76_excluded").body.includes("List.take_take"));
 ck("exact-uniform-third-conjunct",byName("caps_bad76_excluded").body.includes("width rows hc b hb (by omega)).2.2.1"));
 ck("frozen-uniform-pin",A.reused_uniform_supplier?.git_blob==="f9599b89f426647ce7176db134379d0930c36382"||JSON.stringify(A.reused_uniform_supplier).includes("f9599b89f426647ce7176db134379d0930c36382"));
 ck("exact-final-width5",byName("caps_third14_fourth_sharp").type.includes("(hw : 5 ≤ width)"));
 ck("exact-final-same-third14",byName("caps_third14_fourth_sharp").type.includes("getD 2 0 = 14"));
 return{schema:"p196-terminal73-fourteen-nine-independent-source-api-comparison-v1",status:"SOURCE_ONLY_STATIC_NO_NATIVE",count:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),checks,exact_prior_reference_count:matched};
}
