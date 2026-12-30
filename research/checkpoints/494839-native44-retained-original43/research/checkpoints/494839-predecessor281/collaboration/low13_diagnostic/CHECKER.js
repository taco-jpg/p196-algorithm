function checkDiagnostic(baseApi,api,inverse,protocol,H){
 const c=[];const add=(id,p)=>c.push({id,pass:!!p});
 const same=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const oldMod="P196.W20ScalarT240.Terminal13LowTwoSixSixthActual";
 const newMod=protocol.subject.module,oldDs=baseApi.own.filter(d=>d.module===oldMod),newDs=api.own.filter(d=>d.module===newMod);
 add("same-declaration-count",oldDs.length===27&&newDs.length===27);
 for(let i=0;i<oldDs.length;i++){
  add("name-order:"+oldDs[i].name,oldDs[i].name===newDs[i].name);
  add("whole-math-block:"+oldDs[i].name,oldDs[i].full===newDs[i].full);
  add("exact-type:"+oldDs[i].name,oldDs[i].type===newDs[i].type);
 }
 let stripped=inverse.current_source_text;
 for(const e of inverse.insertions){add("insertion-hash:"+e.ordinal,same(H.pin(e.text),e.pin));stripped=stripped.replace(e.text,"");}
 add("whole-inverse",stripped===inverse.old_source_text);
 let rebuilt=inverse.old_source_text;for(const e of [...inverse.insertions].sort((a,b)=>b.offset-a.offset))rebuilt=rebuilt.slice(0,e.offset)+e.text+rebuilt.slice(e.offset);
 add("whole-forward",rebuilt===inverse.current_source_text);
 for(const re of [/^import .*$/gm,/^set_option .*$/gm,/^#print axioms .*$/gm])
  add("unchanged-control:"+re,JSON.stringify(inverse.old_source_text.match(re))===JSON.stringify(inverse.current_source_text.match(re)));
 for(const m of api.diagnostic_markers){
  add("marker-span:"+m.ordinal,inverse.current_source_text.slice(m.source_span.char_start,m.source_span.char_end)===m.source_text);
  add("marker-flush:"+m.ordinal,m.source_text.includes("out.flush"));
  add("marker-only-io:"+m.ordinal,m.source_text.includes("#eval (show IO Unit from do")&&!/\bstep\b|capsB|decide|norm|row1[4-7]/.test(m.source_text));
  add("marker-fixed-journal:"+m.ordinal,m.source_text.includes(JSON.stringify(protocol.journal)));
  add("marker-mode:"+m.ordinal,m.source_text.includes(m.ordinal===0?"IO.FS.Mode.writeNew":"IO.FS.Mode.append"));
  add("marker-line:"+m.ordinal,m.source_text.includes(JSON.stringify(m.expected_journal_line)));
 }
 add("marker-order",api.diagnostic_markers.every((x,i)=>x.ordinal===i));
 add("29-markers",api.diagnostic_markers.length===29);
 for(const s of api.whole_sources)add("whole-source:"+s.module,same(H.pin(s.source_text),s.pin));
 for(const d of [...api.own,...api.called]){
  const s=api.whole_sources.find(x=>x.module===d.module);
  add("path:"+d.qualified_name,s.path===d.source_file);
  add("span:"+d.qualified_name,s.source_text.slice(d.span.char_start,d.span.char_end)===d.full);
  add("full-pin:"+d.qualified_name,same(H.pin(d.full),d.full_pin));
  add("type-pin:"+d.qualified_name,same(H.pin(d.type),d.type_pin));
  add("body-pin:"+d.qualified_name,same(H.pin(d.body),d.body_pin));
  add("assembly:"+d.qualified_name,d.type+d.separator+d.body===d.full);
 }
 add("one-owner",protocol.root_owner==="/root"&&protocol.author_invocations===0);
 add("limits",protocol.limits.wall_seconds===1200&&protocol.limits.address_space_bytes===6442450944&&protocol.limits.threads===1);
 add("fresh-journal-required",protocol.preflight.includes("journal is absent"));
 add("partial-journal-retained",protocol.collection.includes("every terminal outcome"));
 add("no-canonical-adoption",protocol.native_adoption==="DIAGNOSTIC_ONLY_NO_CANONICAL_ACTUAL_ADOPTION");
 return{schema:"frontier.declaration-diagnostic-comparison.v1",checks:c,pass:c.filter(x=>x.pass).length,fail:c.filter(x=>!x.pass).length,qualification:"Exact source/marker/API checks only; no Lean invocation, predicate evaluation or numerical diagnostic was performed by the author."};
}
