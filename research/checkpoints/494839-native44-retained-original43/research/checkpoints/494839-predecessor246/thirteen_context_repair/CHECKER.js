function(api,inv,projection,H){
 const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(id,pass)=>checks.push({id,pass:!!pass});
 const sources=new Map(api.whole_sources.map(s=>[s.module,s])),cur=inv.whole_current,old=inv.whole_old;
 add("counts",eq(api.counts,{own:10,original_own:5,called:19,whole_sources:12,prints:3}));
 add("current.pin",eq(H.pin(cur),inv.current));add("original.pin",eq(H.pin(old),inv.old));
 add("original.failed.source",inv.old.git_blob==="8d8896a9e7c82790d5cf47d7dfa2e9448ee0a703");
 for(const s of api.whole_sources)add(s.module+".whole.pin",eq(H.pin(s.source_text),s.pin));
 for(const r of [...api.own,...api.called]){
  const s=sources.get(r.module),n=r.qualified_name;
  add(n+".source",!!s&&eq(r.source,s.pin));
  add(n+".path",!!s&&r.source_file===s.path);
  add(n+".full",eq(H.pin(r.full),r.full_pin));
  add(n+".type",eq(H.pin(r.type),r.type_pin));
  add(n+".body",eq(H.pin(r.body),r.body_pin));
  add(n+".joined",r.type+r.separator+r.body===r.full);
  add(n+".chars",!!s&&s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);
  add(n+".bytes",!!s&&H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
 }
 for(const r of api.original_own){
  const c=api.own.find(x=>x.name===r.name);
  add(r.name+".preserved.type",!!c&&c.type===r.type);
  add(r.name+".original.interval",old.slice(r.span.char_start,r.span.char_end)===r.full);
 }
 for(const name of ["take_getD","take_succ_getD","caps_phase76_120413_sixth_literal"]){
  add(name+".preserved.full",api.own.find(r=>r.name===name).full===api.original_own.find(r=>r.name===name).full);
 }
 const directives=t=>Array.from(t.matchAll(/^import .+$|^set_option .+$/gm),m=>m[0]);
 add("imports.options.unchanged",eq(directives(cur),directives(old)));
 const audits=t=>Array.from(t.matchAll(/^#print axioms (.+)$/gm),m=>m[1]);
 add("audit.names.order.unchanged",eq(audits(cur),audits(old)));
 for(const name of audits(cur)){
  const r=api.own.find(x=>x.name===name),tail=cur.slice(r.span.char_end);
  add(name+".audit.inline",tail.startsWith("\n\n#print axioms "+name));
 }
 add("all.old.public.types",api.original_own.filter(x=>x.visibility==="public").length===3);
 add("all.new.helpers.private",api.own.filter(r=>!api.original_own.some(x=>x.name===r.name)).every(r=>r.visibility==="private"));
 add("no.public.omega",api.own.filter(r=>r.visibility==="public").every(r=>!/\bomega\b/.test(r.body)));
 add("no.holes.or.axioms",!/\b(?:sorry|admit|sorryAx)\b|^\s*(?:axiom|opaque|unsafe)\b/m.test(cur));
 let fwd=old;for(const [i,e]of inv.sequential_unique_replacements.entries()){const at=fwd.indexOf(e.old_text);add("forward.unique."+i,at>=0&&fwd.indexOf(e.old_text,at+1)<0);if(at>=0)fwd=fwd.slice(0,at)+e.new_text+fwd.slice(at+e.old_text.length);}
 add("forward.whole.exact",fwd===cur);
 let back=cur;for(const [i,e]of [...inv.sequential_unique_replacements].reverse().entries()){const at=e.char_start;add("inverse.interval."+i,Number.isInteger(at)&&back.slice(at,at+e.new_text.length)===e.new_text);if(Number.isInteger(at))back=back.slice(0,at)+e.old_text+back.slice(at+e.new_text.length);}
 add("inverse.whole.exact",back===old);
 add("direct.imports.exact",eq(projection.direct_imports.map(r=>r.module),Array.from(cur.matchAll(/^import (.+)$/gm),m=>m[1])));
 add("native.scope.one",projection.scope.new_sources===1&&projection.scope.expected_prints===3);
 add("limits.unchanged",eq(projection.limits,{wall_seconds:1200,address_space_bytes:6442450944,heartbeats:8000000,max_rec_depth:10000}));
 const fail=projection.original_failure;
 add("failure.original.bound",fail.source_git_blob===inv.old.git_blob&&fail.source_sha256===inv.old.sha256&&fail.source_bytes===inv.old.bytes);
 add("failure.timeout.exact",fail.status==="FAIL_OR_TIMEOUT"&&fail.exit_code===null&&fail.elapsed_seconds===1200.121665);
 add("failure.zero.audit.object",fail.axiom_prints===0&&fail.object_bytes===null&&fail.object_sha256===null);
 add("failure.empty.outputs",fail.stdout_sha256===H.pin("").sha256&&fail.stderr_sha256===H.pin("").sha256);
 return {schema:"p196-thirteen-direct-context-author-comparison-v1",status:checks.every(c=>c.pass)?"CLOSED":"FAILED",checks,counts:{passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,total:checks.length}};
}
