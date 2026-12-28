function check(api,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const map=new Map(api.whole_sources.map(s=>[s.path,s]));
 for(const s of map.values())ck("whole:"+s.module,eq(H.pin(s.source_text),s.pin));
 for(const r of [...api.own,...api.called]){
  const s=map.get(r.source_file);ck("source:"+r.qualified_name,!!s&&eq(r.source,s.pin));
  ck("span:"+r.qualified_name,s.source_text.slice(r.span.char_start,r.span.char_end)===r.full);
  ck("bytes:"+r.qualified_name,H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
  ck("reassembly:"+r.qualified_name,r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])ck(k+"_pin:"+r.qualified_name,eq(H.pin(r[k]),r[k+"_pin"]));
 }
 ck("own5",api.own.length===5);ck("called8",api.called.length===8);ck("whole7",api.whole_sources.length===7);ck("prints3",api.prints.length===3);
 const s=api.whole_sources.find(s=>s.status==="NEW_NOT_INVOKED").source_text;
 ck("exact_source",H.pin(s).git_blob==="309a7fa301b21f226ff9254b53e4663a602feeff");
 for(const n of ["Terminal11LowWidthBoundary.caps_low11_width_six","Terminal13LowFifthEight.caps_low11_phase13_eight_cover","Terminal13LowOne.caps_phase13_low_one_excluded"])ck("supplier:"+n,s.includes(n));
 for(const v of [2,3,4,6,7,8])ck("low_pair:"+v,s.includes("(v="+v+" ∧ a="+(v<=4?0:1)+")"));
 ck("high12",s.includes("(k=1 ∧ v=12 ∧ a=1)"));
 for(const r of api.own.filter(r=>r.kind==="theorem"))ck("no_width_premise:"+r.name,!r.type.includes("≤width")&&!r.type.includes("<width"));
 ck("no_new_finite_certificate",!s.includes("decide +kernel"));
 ck("no_unsafe",!/(^|\s)(sorry|admit|axiom|native_decide|unsafe)(\s|$)/m.test(s));
 return {schema:"low13-seven-static-comparison-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"Static source/type/body/byte checks only; no compiler, diagnostic, or graph evaluation."};
}
