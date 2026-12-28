function checkClosed(d,H){
 const checks=[]; const ck=(name,ok)=>checks.push({name,ok:!!ok});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("whole source forward",d.before.text.replace(d.inverse.operation.before,d.inverse.operation.after)===d.after.text);
 ck("whole source reverse",d.after.text.replace(d.inverse.operation.after,d.inverse.operation.before)===d.before.text);
 ck("old helper occurs once",d.before.text.split(d.inverse.operation.before).length===2);
 ck("accepted helper exact",d.inverse.operation.after===d.acceptedHelper.full);
 ck("original source pin",same(H.pin(d.before.text),d.before.pin));
 ck("current source pin",same(H.pin(d.after.text),d.after.pin));
 ck("22 old and current own blocks",d.oldAPI.own.length===22&&d.api.own.length===22);
 for(let i=0;i<d.api.own.length;i++){
  const n=d.api.own[i],o=d.oldAPI.own[i];ck("own type "+n.name,n.type===o.type);
  ck("own other body "+n.name,n.name==="six_last_data"||n.full===o.full);
 }
 for(let i=0;i<d.api.called.length;i++)ck("called type "+d.api.called[i].name,d.api.called[i].type===d.oldAPI.called[i].type);
 for(const s of d.api.whole_sources)ck("whole pin "+s.module,same(H.pin(s.source_text),s.pin));
 for(const r of [...d.api.own,...d.api.called]){
  const s=d.api.whole_sources.find(x=>x.module===r.module);
  ck("record source "+r.qualified_name,!!s&&same(s.pin,r.source));
  ck("record path "+r.qualified_name,s&&r.source_file===s.path);
  ck("record full "+r.qualified_name,s&&s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);
  ck("record byte start "+r.qualified_name,s&&H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start);
  ck("record byte end "+r.qualified_name,s&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
  ck("record full pin "+r.qualified_name,same(H.pin(r.full),r.full_pin));
  ck("record type pin "+r.qualified_name,same(H.pin(r.type),r.type_pin));
  ck("record body pin "+r.qualified_name,same(H.pin(r.body),r.body_pin));
  ck("record split "+r.qualified_name,r.type+r.separator+r.body===r.full);
 }
 const lines=(t,re)=>t.split("\n").filter(x=>re.test(x));
 for(const [n,re]of [["imports",/^import /],["options",/^set_option /],["prints",/^#print axioms /]])
  ck(n+" unchanged",same(lines(d.before.text,re),lines(d.after.text,re)));
 ck("three audits",lines(d.after.text,/^#print axioms /).length===3);
 ck("no proof escape",!/(^|\n)\s*(?:axiom|unsafe|opaque)\s|\bsorry\b|\badmit\b|native_decide/.test(d.after.text));
 ck("90 retained identities",d.imports.installed.length===90&&new Set(d.imports.installed.map(x=>x.module)).size===90);
 ck("original83 exact",same(d.imports.installed.slice(0,83),d.priorImports.installed));
 ck("new accepted Actual row exact",same(d.imports.installed[83],d.accepted[0]));
 for(const r of d.root){
  const q=JSON.parse(r.receipt_text),row=d.imports.installed.find(x=>x.module===r.module);
  ck("root PASS "+r.module,q.status==="PASS"&&q.exit_code===0);
  ck("root source "+r.module,q.source_git_blob===r.source.git_blob&&q.source_sha256===r.source.sha256&&q.source_bytes===r.source.bytes);
  ck("root object "+r.module,q.object_sha256===r.object.sha256&&q.object_bytes===r.object.bytes);
  ck("root row "+r.module,same(row.object,r.object)&&same(row.source,r.source));
  ck("root closure "+r.module,r.imports.every(x=>x==="Std"||d.imports.installed.some(y=>y.module===x)));
 }
 for(const r of d.rawRows)ck("actual raw mode "+r.module,d.imports.installed.find(x=>x.module===r.module).read_only===r.read_only);
 return {schema:"six-closed-current-static-comparison-v1",pass:checks.filter(x=>x.ok).length,fail:checks.filter(x=>!x.ok).length,checks,no_native_or_query_invocation:true};
}
