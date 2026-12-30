function check(api,H){
 const checks=[];const ck=(name,ok)=>checks.push({name,pass:!!ok});
 const texts=new Map([...api.whole_sources,...api.context_sources].map(s=>[s.path,s]));
 for(const s of texts.values())ck("whole:"+s.module,JSON.stringify(H.pin(s.source_text))===JSON.stringify(s.pin));
 for(const r of [...api.own,...api.called,...api.inherited_helpers.map(x=>x.from)]){
  const s=texts.get(r.source_file);ck("present:"+r.qualified_name,!!s);if(!s)continue;
  ck("source:"+r.qualified_name,s.pin.git_blob===r.source.git_blob);
  ck("span:"+r.qualified_name,s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);
  ck("byte_span:"+r.qualified_name,H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
  ck("reassembly:"+r.qualified_name,r.type+r.separator+r.body===r.full);
  for(const field of ["full","type","body"])ck(field+"_pin:"+r.qualified_name,JSON.stringify(H.pin(r[field]))===JSON.stringify(r[field+"_pin"]));
 }
 for(const r of api.inherited_helpers)ck("reused:"+r.name,r.from.full===r.to.full);
 const src=api.whole_sources.find(x=>x.status==="NEW_NOT_INVOKED").source_text;
 ck("prints",JSON.stringify(src.match(/^#print axioms .+$/gm))===JSON.stringify(api.prints));
 ck("own16",api.own.length===16);ck("called24",api.called.length===24);ck("prints3",api.prints.length===3);
 ck("no_shortcut",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)(\s|$)/m.test(src));
 ck("all_actual_width6",api.own.filter(x=>x.visibility==="public"&&x.kind==="theorem").every(x=>x.type.includes("(hw : 6≤width)")));
 const cover=api.own.find(x=>x.name==="LowFifthCover");
 ck("seven_pairs",cover.body.replace(/\s/g,"")==="(v=1∧a=1)∨(v=2∧a=0)∨(v=3∧a=0)∨(v=4∧a=0)∨(v=6∧a=1)∨(v=7∧a=1)∨(v=8∧a=1)");
 ck("reuses_six_bound",src.includes("exact Terminal5EightLowFourth.next_fifth_le_six v a hv ha h15"));
 ck("actual_ports",src.includes("(rec15.symm.trans cut15) c15 c16 (rec17.symm.trans cut17)"));
 return {schema:"phase13-low-six-zero-static-comparison-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,author_invocations:{compiler:0,finite_diagnostic:0,physical_predicate:0,accepted_replay:0}};
}
