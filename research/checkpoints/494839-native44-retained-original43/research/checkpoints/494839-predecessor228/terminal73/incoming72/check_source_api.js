function checkSourceApi(subject, original, api, correction, references, H) {
  const declRecord = function declRecord(source,module,name){
 const esc=name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&"),m=new RegExp("^(private )?(theorem|def|abbrev|structure) "+esc+"\\b","m").exec(source.text);
 if(!m)throw Error("missing "+name);const start=m.index,tail=source.text.slice(start+m[0].length);
 const n=/\n(?:(?:private )?(?:theorem|def|abbrev|structure) |\/--|\/-!|#print |end )/.exec(tail);
 const full=source.text.slice(start,n?start+m[0].length+n.index:source.text.length).trimEnd();
 let at;
 if(m[2]==="theorem"){const ms=[...full.matchAll(/ :=(?: by)?\n/g)];if(ms.length)at=ms[0].index;else at=full.indexOf(" := ");}
 else at=full.indexOf(" :=");
 if(at<0)throw Error("separator "+name);
 const type=full.slice(0,at),separator=" :=",body=full.slice(at+3);
 const ns=module.replace(/^P196\./,"");
 return {name,qualified_name:ns+"."+name,kind:m[2],visibility:m[1]?"private":"public",module,source_file:"source/"+module.replaceAll(".","/")+".lean.txt",source:source.pin,span:{char_start:start,char_end:start+full.length,byte_start:H.utf8(source.text.slice(0,start)).length,byte_end:H.utf8(source.text.slice(0,start+full.length)).length},full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
};
  const checks = [];
  const check = (name, ok) => checks.push({ name, pass: !!ok });
  for (const r of [...api.own, ...api.called]) {
    const w = r.module === api.module ? subject : references[r.module];
    check(r.qualified_name + ":complete-source-pin", JSON.stringify(H.pin(w.text)) === JSON.stringify(r.source));
    check(r.qualified_name + ":char-span", w.text.slice(r.span.char_start, r.span.char_end) === r.full);
    check(r.qualified_name + ":utf8-span", r.span.byte_start === H.utf8(w.text.slice(0,r.span.char_start)).length && r.span.byte_end === r.span.byte_start + H.utf8(r.full).length);
    check(r.qualified_name + ":complete-split", r.type + r.separator + r.body === r.full);
    for (const k of ["full","type","body"]) check(r.qualified_name + ":" + k + "-pin", JSON.stringify(H.pin(r[k])) === JSON.stringify(r[k+"_pin"]));
  }
  check("nine-own", api.own.length === 9);
  check("nineteen-called", api.called.length === 19);
  check("six-prints", api.prints.length === 6);
  check("source-only-no-hole", !/\b(?:sorry|admit|axiom)\s/.test(subject.text.replace(/^#print axioms.*$/gm,"")));
  check("limits-unchanged", subject.text.includes("maxHeartbeats 8000000") && subject.text.includes("maxRecDepth 10000"));
  check("722-symbolic-scope", 19*19*2 === api.finite_scope.total_assignments);
  const reg = correction.regions[0];
  check("whole-source-correction-forward", original.text.replace(reg.before, reg.after) === subject.text);
  check("whole-source-correction-reverse", subject.text.replace(reg.after, reg.before) === original.text);
  for (const r of api.own) {
    const o = declRecord(original, api.module, r.name);
    check(r.name + ":type-unchanged", r.type === o.type);
    if (r.name !== "caps_eight73_cover") check(r.name + ":complete-unchanged", r.full === o.full);
  }
  return { schema:"p196-terminal73-incoming-pair-static-comparison-v1", status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL", counts:{checks:checks.length,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,own:api.own.length,called:api.called.length,whole_sources:api.whole_sources.length,prints:api.prints.length}, checks, no_finite_evaluation:true };
}
