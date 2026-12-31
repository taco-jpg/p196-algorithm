return function verify(P, H, extract, parse) {
  const checks=[];
  const test=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
  test("proof-hole detector positive control",/\b(?:sorry|admit|unsafe)\b/.test("sorry"));
  test("proof-hole detector negative control",!/\b(?:sorry|admit|unsafe)\b/.test("unsorry"));
  for(const [name,s] of Object.entries(P.sources)) {
    test("source identity "+name,H.ident(s).git_blob===P.identities[name].git_blob);
    test("no proof holes "+name,!/\b(?:sorry|admit|unsafe)\b/.test(s));
    test("no runtime evaluator "+name,!/native_decide|run_tac|#eval/.test(s));
    test("explicit status "+name,s.includes("SOURCE_ONLY_UNCOMPILED"));
  }

  const compact = s => s.replace(/\s+/g, " ").trim();
  const fullAssertion = (audit,row) => {
    const marker = "#print axioms " + row.name + "\n";
    const at = audit.indexOf(marker);
    if(at < 0 || audit.indexOf(marker,at+marker.length) >= 0) return false;
    const prefix = audit.slice(0,at),start = prefix.lastIndexOf("\nexample ");
    if(start < 0) return false;
    const observed = prefix.slice(start+1).trim();
    const call = row.name + (row.args.length ? " " + row.args.join(" ") : "");
    const head = "example" + (row.binders ? " " + row.binders : "") + " : ";
    const expected = row.kind === "def"
      ? head + call + (row.type === "Prop" ? " ↔ ( " : " = ( ") + row.body
        + " ) := " + (row.type === "Prop" ? "Iff.rfl" : "rfl")
      : head + row.type + " := " + call;
    return compact(observed) === compact(expected);
  };
  for(const row of P.publicRows) {
    const s=P.byPin[row.source],actual=parse(extract(s,row.kind,row.short));
    test("ordered arguments "+row.name,JSON.stringify(actual.args)===JSON.stringify(row.args));
    test("full public type "+row.name,actual.type===row.type);
    test("full binders "+row.name,actual.binders===row.binders);
    test("full public audit assertion "+row.name,fullAssertion(P.publicAudit,row));
    test("exact public query "+row.name,P.publicAudit.split("#print axioms "+row.name+"\n").length===2);
    test("definition body "+row.name,row.kind!=="def"||actual.body===row.body);
  }
  for(const row of P.additionalRows){
    const actual=parse(extract(P.byPin[row.source],row.kind,row.short));
    test("imported binders "+row.name,actual.binders===row.binders);
    test("imported full type "+row.name,actual.type===row.type);
    test("full imported audit assertion "+row.name,fullAssertion(P.additionalAudit,row));
    test("imported body "+row.name,row.kind!=="def"||actual.body===row.body);
    test("imported query "+row.name,P.additionalAudit.includes("#print axioms "+row.name+"\n"));
  }
  test("new full24 queries",P.publicRows.length===24);
  test("new91 named arguments",P.publicRows.reduce((s,r)=>s+r.arity,0)===91);
  test("new6 full definition bodies",P.publicRows.filter(r=>r.kind==="def").length===6);
  test("combined169 queries",(P.combinedAudit.match(/#print axioms /g)||[]).length===169);
  test("retained138 queries",(P.parentAudit.match(/#print axioms /g)||[]).length===138);
  test("retained audit exact body",P.combinedAudit.includes(P.parentAudit.replace(/^import [^\n]+\n/gm,"").replace(/^\n+/,"")));
  test("full lookup unapplied type",P.additionalAudit.includes("example : Agent124.CodeCert.CodeTree → Nat → Option Nat :="));
  test("full lookup empty equation",P.additionalAudit.includes("lookupC .empty c = none := rfl"));
  test("full lookup node equation",P.additionalAudit.includes("cond (Nat.blt k c) (Agent124.CodeCert.lookupC rt c) (some r)) := rfl"));
  for(const span of P.owners.spans){
    test("literal owner "+span.module+"."+span.name,
      extract(P.byPin[span.source],span.kind,span.name)===span.declaration);
  }
  for(const copy of P.owners.copied_private_helpers){
    test("literal private reuse "+copy.name,
      extract(P.sources.family,"theorem",copy.name)===copy.literal &&
      extract(P.byPin[copy.donor],"theorem",copy.name)===copy.literal);
  }
  for(const label of ["raw","family","compat"]){
    const actual=P.sources[label].split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7));
    test("exact imports "+label,JSON.stringify(actual)===JSON.stringify(P.owners.selected_imports[label]));
    test("no historical mask dependency "+label,actual.every(x=>!/OddFlat|OddNine|FullFlat/.test(x)));
  }
  for(const j of P.owners.joins)test("whole owner identity "+j.module,H.ident(P.byPin[j.source.git_blob]).git_blob===j.source.git_blob);
  for(const [i,lookup] of P.lookup.lookups.entries()){
    test("original lookup present "+i,lookup.result?.some===0);
    test("exact requested triple "+i,JSON.stringify(lookup.word)===JSON.stringify(i===0?[10,18,0]:[5,9,0]));
    test("exact code "+i,lookup.code===(i===0?10811:8835));
    test("terminal original node "+i,lookup.path.at(-1)?.comparison==="equal"&&lookup.path.at(-1)?.key===lookup.code);
  }
  test("no lookup widening",P.lookup.expanded===false&&P.lookup.table_modified===false&&P.lookup.new_words_generated===0);
  const change=P.inverse.necessary_to_selected.ordered_spans[0];
  test("exact partial span",P.partial.slice(change.index)===change.before);
  test("forward necessary-to-final",P.partial.slice(0,change.index)+change.after===P.sources.family);
  test("reverse final-to-necessary",P.sources.family.slice(0,change.index)+change.before===P.partial);
  test("stock1 zero gate retained",P.sources.raw.includes("(z = 0 → a ≤ b)"));
  test("local reset sites separate",P.sources.family.includes("trace (incomingReset x (L k) (24 * t + 6))\n          (incomingReset x (L k) (24 * t + 14))"));
  test("interior true zero gate",P.sources.family.includes("have gate := cell.2.2.2.1 zero"));
  test("final truncated terminal case",P.sources.family.includes("by_cases last : 24 * t + 21 = L k"));
  test("reverse carry not assumed",P.publicRows.find(x=>x.short==="block_parent_carries")?.arity===2);
  test("complete all-word iff",P.publicRows.find(x=>x.short==="complete_incoming_iff")?.arity===3);
  test("true centers explicit",P.publicRows.find(x=>x.short==="every_parent_true_center")?.type.includes("132 * k + 130"));
  test("original Fwd tree unchanged",H.ident(P.byPin["46db660016cf59b08212b170d08a1fcf6f1dd273"]).git_blob==="46db660016cf59b08212b170d08a1fcf6f1dd273");
  test("parent9-map source unchanged",H.ident(P.byPin["a161cf9d18d1c461b0d4ce29e6f8c4766cf61cdf"]).git_blob==="a161cf9d18d1c461b0d4ce29e6f8c4766cf61cdf");
  return {status:checks.every(x=>x.pass)?"PASS_EXECUTED_TEXT_DATA_CHECKS":"FAIL",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),native:0,host:0,provider_runs:0,scope:"No Lean parsing, elaboration, compilation or proof replay."};
};