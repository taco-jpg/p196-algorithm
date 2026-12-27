function checkSourceApi(api, subjects, references, H) {
  const checks = [];
  const check = (name, pass) => checks.push({name, pass: !!pass});
  for (const r of [...api.own, ...api.called]) {
    const w = subjects[r.module] || references[r.module];
    check(r.qualified_name + ":source", JSON.stringify(H.pin(w.text)) === JSON.stringify(r.source));
    check(r.qualified_name + ":span", w.text.slice(r.span.char_start, r.span.char_end) === r.full);
    check(r.qualified_name + ":utf8", r.span.byte_start === H.utf8(w.text.slice(0, r.span.char_start)).length && r.span.byte_end === r.span.byte_start + H.utf8(r.full).length);
    check(r.qualified_name + ":split", r.type + r.separator + r.body === r.full);
    for (const k of ["full", "type", "body"]) check(r.qualified_name + ":" + k, JSON.stringify(H.pin(r[k])) === JSON.stringify(r[k + "_pin"]));
  }
  for (const [module, w] of Object.entries(subjects)) {
    check(module + ":namespace", w.text.includes("namespace " + module.replace(/^P196\./, "")));
    check(module + ":no-holes", !/\b(?:sorry|admit|axiom)\s/.test(w.text.replace(/^#print axioms.*$/gm, "")));
    check(module + ":bounded-options", w.text.includes("maxHeartbeats 8000000") && w.text.includes("maxRecDepth 10000"));
    for (const m of w.text.matchAll(/^import (\S+)$/gm)) check(module + ":import:" + m[1], !!(subjects[m[1]] || references[m[1]]));
  }
  check("own-count33", api.own.length === 33);
  check("called-count16", api.called.length === 16);
  check("print-count17", api.prints.length === 17);
  check("unchanged-pair-source", references["P196.W20ScalarT240.Terminal73IncomingPair"].pin.git_blob === "b894f73133e588a19e0c53093faf6f70d490b3f3");
  return {schema:"p196-terminal73-incoming-history-static-v1", status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL", counts:{checks:checks.length,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,own:api.own.length,called:api.called.length,whole_sources:api.whole_sources.length,prints:api.prints.length}, checks, finite_propositions_uninvoked:true};
}
