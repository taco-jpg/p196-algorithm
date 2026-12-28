function review(A,I,V,baseline,prior,H){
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
 base.schema="p196-third-return-independent-complete-api-inverse-comparison-v1";
 const ck=(id,pass)=>base.checks.push({id,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const current=A.whole_sources.find(s=>s.pin.git_blob===V.current.git_blob).source_text;
 let forward=baseline;
 for(const op of V.operations){ck("before-span:"+op.offset,forward.slice(op.offset,op.offset+op.before.length)===op.before);forward=forward.slice(0,op.offset)+op.after+forward.slice(op.offset+op.before.length);}
 ck("whole-forward",forward===current);
 let reverse=current;
 for(const op of [...V.operations].reverse()){ck("after-span:"+op.offset,reverse.slice(op.offset,op.offset+op.after.length)===op.after);reverse=reverse.slice(0,op.offset)+op.before+reverse.slice(op.offset+op.after.length);}
 ck("whole-reverse",reverse===baseline);ck("baseline-identity",eq(H.pin(baseline),V.baseline));ck("current-identity",eq(H.pin(current),V.current));
 const ds=(function declarations(s,H){
 const text=s.source_text, starts=[...text.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z_][A-Za-z0-9_']*)\b/gm)];
 return starts.map(m=>{
  const from=m.index;let end=text.length;
  const rest=text.slice(from+m[0].length),stop=rest.search(/^(?:(?:private )?(?:def|theorem)\b|\/--|#print axioms|end W20ScalarT240)/m);
  if(stop>=0)end=from+m[0].length+stop;
  const full=text.slice(from,end).trimEnd();end=from+full.length;
  const p=m[2]==="theorem"?full.indexOf(" := by"):full.indexOf(" :=");
  if(p<0)throw Error("declaration separator "+m[3]);
  const type=full.slice(0,p),separator=" :=",body=full.slice(p+separator.length);
  return{name:m[3],qualified_name:s.namespace+"."+m[3],kind:m[2],visibility:m[1]?"private":"public",module:s.module,source_file:s.path,source:s.pin,span:{char_start:from,char_end:end,byte_start:H.utf8(text.slice(0,from)).length,byte_end:H.utf8(text.slice(0,end)).length},full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
 });
})({source_text:baseline,module:"P196.W20ScalarT240.Terminal73ThirdReturnEquations",namespace:"W20ScalarT240.Terminal73ThirdReturn",path:"history/Terminal73ThirdReturnEquations.lean.txt",pin:V.baseline},H);
 ck("three-old-declarations",ds.length===3);
 for(const d of ds){const n=A.own.find(x=>x.module===d.module&&x.name===d.name);ck("old-full:"+d.name,n?.full===d.full);ck("old-complete-header:"+d.name,n?.type+n?.separator===d.type+d.separator);ck("old-body:"+d.name,n?.body===d.body);}
 for(const s of I.subjects){const w=A.whole_sources.find(x=>x.module===s.module);ck("index-pin:"+s.module,eq(s.source,w.pin));ck("index-imports:"+s.module,eq([...w.source_text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),s.imports));ck("index-audits:"+s.module,eq(A.prints.filter(p=>p.module===s.module).map(p=>p.name),s.axiom_commands));ck("index-native:"+s.module,s.status==="NOT_INVOKED");}
 for(const r of A.called){const p=prior.find(x=>x.qualified_name===r.qualified_name&&x.source.git_blob===r.source.git_blob);ck("prior-full:"+r.qualified_name,p?.full===r.full);ck("prior-complete-header:"+r.qualified_name,p?.type+p?.separator===r.type+r.separator);ck("prior-body:"+r.qualified_name,p?.body===r.body);}
 ck("standalone-algebra",eq(I.minimal_algebra_scope.imports,["Std"])&&I.minimal_algebra_scope.new_modules===1&&I.minimal_algebra_scope.prints===1);
 ck("no-transitive-cone-claim",I.scope.includes("Full transitive native import cone is not newly invoked or claimed"));
 base.count=base.checks.length;base.passed=base.checks.filter(x=>x.pass).length;base.failed=base.checks.filter(x=>!x.pass);
 return base;
}
