function reviewPure(api,H){
 const checks=[];const add=(id,p)=>checks.push({id,pass:!!p});
 for(const s of api.whole_sources){
  add("whole:"+s.module,JSON.stringify(H.pin(s.source_text))===JSON.stringify(s.pin));
  add("namespace:"+s.module,/^namespace /m.test(s.source_text));
 }
 for(const d of [...api.own,...api.called]){
  const s=api.whole_sources.find(s=>s.module===d.module);
  add("source:"+d.qualified_name,JSON.stringify(s.pin)===JSON.stringify(d.source));
  add("path:"+d.qualified_name,s.path===d.source_file);
  add("span:"+d.qualified_name,s.source_text.slice(d.span.char_start,d.span.char_end)===d.full);
  add("bytes:"+d.qualified_name,H.utf8(s.source_text.slice(0,d.span.char_start)).length===d.span.byte_start&&H.utf8(s.source_text.slice(0,d.span.char_end)).length===d.span.byte_end);
  add("full:"+d.qualified_name,JSON.stringify(H.pin(d.full))===JSON.stringify(d.full_pin));
  add("type:"+d.qualified_name,JSON.stringify(H.pin(d.type))===JSON.stringify(d.type_pin));
  add("body:"+d.qualified_name,JSON.stringify(H.pin(d.body))===JSON.stringify(d.body_pin));
  add("assembly:"+d.qualified_name,d.type+d.separator+d.body===d.full);
 }
 const text=api.whole_sources[0].source_text;
 for(const x of api.instances){add("instance-span:"+x.name,text.slice(x.span.char_start,x.span.char_end)===x.full);add("instance-pin:"+x.name,JSON.stringify(H.pin(x.full))===JSON.stringify(x.full_pin));}
 for(let x=0;x<=18;x++){
  const d=api.own.find(d=>d.name==="eleven_cell_"+x);
  add("closed-cell:"+x,!!d&&d.type.includes("ElevenGate "+x+" a b c d h"));
  add("kernel-cell:"+x,!!d&&d.body.trim()==="by\n  decide +kernel");
  add("exhaustive-call:"+x,text.includes("exact eleven_cell_"+x+" a b c d h"));
 }
 add("no-holes",!/\b(sorry|admit|axiom|unsafe)\b/.test(text));
 add("no-native-oracle",!/native_decide|#eval|run_tac|extern/.test(text));
 add("imports",text.startsWith("import P196.W20ScalarT240.Terminal25TripleFutureAlgebra\n\n"));
 add("limits",text.includes("maxHeartbeats 8000000")&&text.includes("maxRecDepth 100000"));
 add("ten-input-bounded",api.own.find(d=>d.name==="ten_small_certificate").type.includes("∀ x a b c d h : Fin 2"));
 add("eleven-input-bounded",api.own.find(d=>d.name==="eleven_certificate").type.includes("∀ x : Fin 19, ∀ a b c d h : Fin 2"));
 add("audit-order",JSON.stringify(api.prints)===JSON.stringify(["ten_small_certificate","eleven_certificate"]));
 for(const [name,phase,depth] of [["row26",25,4],["row27",26,4],["row28",27,4],["row29",28,3]]){
  const d=api.own.find(d=>d.name===name);add("phase:"+name,d.body.includes("step "+phase+" "));add("crop:"+name,d.body.includes(".take "+depth));
 }
 add("relative-five-offsets",api.own.find(d=>d.name==="RelativeThird").body.includes("r=10*h+2 ∨ r=10*h+3 ∨ r=10*h+6 ∨ r=10*h+7 ∨ r=10*h+8"));
 return {schema:"frontier.independent-static-comparison.v1",scope:"Complete source/API and finite proof assembly only; no finite predicate, diagnostic, Lean or original replay.",checks,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length};
}
