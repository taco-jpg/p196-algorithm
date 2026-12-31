function runTileChecks(input, hash) {
  const results = [];
  const check = (name, ok, detail = null) => results.push({name, pass:!!ok, detail});
  const qnames = s => [...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
  const squash = s => s.replace(/\s+/g," ").trim();
  check("selected source exact identity", JSON.stringify(hash(input.source)) === JSON.stringify(input.sourceIdentity));
  check("single frozen direct import", (input.source.match(/^import .+$/gm)||[]).join("\n") === "import P196.Direct196Nongrowth.TwoEntryBinaryFluxWholeWordControl");
  check("no proof placeholders or alternate evaluator", !/\b(?:sorry|admit|native_decide|implemented_by|unsafe)\b/.test(input.source));
  check("no new axioms", !/^\s*axiom\s/m.test(input.source));
  check("only original harmless source options", (input.source.match(/^set_option .+$/gm)||[]).join("\n") === "set_option autoImplicit false\nset_option Elab.async false");
  check("public query order exact", JSON.stringify(qnames(input.publicAudit)) === JSON.stringify(input.publicRows.map(r=>r.name)));
  check("source public query order exact", JSON.stringify(qnames(input.source)) === JSON.stringify(input.publicRows.map(r=>r.short)));
  check("imported query order exact", JSON.stringify(qnames(input.importedAudit)) === JSON.stringify(input.importedRows.map(r=>r.name)));
  check("combined public/imported query order exact", JSON.stringify(qnames(input.combinedAudit)) === JSON.stringify([...input.publicRows,...input.importedRows].map(r=>r.name)));
  check("combined contains full public audit literally", input.combinedAudit.startsWith(input.publicAudit));
  check("combined contains full imported audit apart from duplicate import", input.combinedAudit.endsWith(input.importedAudit.replace(/^import [^\n]+\n\n/,"")));
  check("one combined import before every declaration", (input.combinedAudit.match(/^import .+$/gm)||[]).length === 1 && input.combinedAudit.startsWith("import "));
  check("public queries unique", new Set(qnames(input.publicAudit)).size === input.publicRows.length);
  check("imported queries unique", new Set(qnames(input.importedAudit)).size === input.importedRows.length);
  for (const r of input.publicRows) {
    check("source declaration: "+r.name, input.source.includes(r.declaration));
    const applied = r.name + (r.args.length ? " " + r.args.join(" ") : "");
    check("ordered public application: "+r.name, input.publicAudit.includes(applied));
    check("complete public header/type: "+r.name, squash(input.publicAudit).includes(squash("example"+(r.binders?" "+r.binders:"")+" :")) &&
      (r.kind === "def" || squash(input.publicAudit).includes(squash(r.type))));
    if (r.kind === "def") {
      check("complete public definition body: "+r.name, squash(input.publicAudit).includes(squash(r.body)));
    }
  }
  for (const r of input.importedRows) {
    const owner = input.owners[r.source];
    check("literal owner span: "+r.name, typeof owner === "string" && owner.includes(r.declaration));
    if (r.kind !== "recursive_def") {
      const applied = r.name + (r.args.length ? " " + r.args.join(" ") : "");
      check("ordered imported application: "+r.name, input.importedAudit.includes(applied));
      check("complete imported header/type: "+r.name, squash(input.importedAudit).includes(squash("example"+(r.binders?" "+r.binders:"")+" :")) &&
        (r.kind === "def" || squash(input.importedAudit).includes(squash(r.type))));
      if (r.kind === "def") {
        const rendered = input.layout.find(x=>x.name===r.name)?.audit_body ?? r.body;
        check("complete imported definition body: "+r.name, squash(input.importedAudit).includes(squash(rendered)));
      }
    } else {
      const short = r.short;
      const exact = short === "carry" ? "example (q : Nat → Nat) : Nat → Nat := DecimalDigits.carry q" :
        short === "value" ? "example (d : Nat → Nat) : Nat → Nat := DecimalDigits.value d" :
        "example (n : Nat) : Nat → Nat := Lychrel196.orbit n";
      check("exact recursive function type: "+r.name, input.importedAudit.includes(exact));
      check("both complete recursive equations: "+r.name,
        input.importedExamples.find(x=>x.name===r.name).definition_body_checks === 2);
    }
  }
  for (const [pin, body] of Object.entries(input.owners)) {
    check("whole imported owner identity: "+pin, hash(body).git_blob === pin);
  }
  for (const p of input.layout) {
    check("let-layout equality: "+p.name, p.audit_body.replace(/;(?=\n)/g,"") === p.original_body);
    check("explicit let separators: "+p.name, p.audit_body.split("\n").filter(l=>/^\s*let /.test(l)).every(l=>l.endsWith(";")));
  }
  const definitions = Object.fromEntries(input.publicRows.filter(r=>r.kind==="def").map(r=>[r.short,r]));
  check("uniform coefficient function is exact residue tiling", definitions.tiled.body === "f (i % 24)");
  check("uniform width is exact repeated length", definitions.tiledWidth.body === "24 * t + L");
  check("eleven-copy residue count exact", definitions.extraBlocks.body === "11 * k + 10");
  const stages = [["baseA","oldest",21],["baserho","rho",22],["baseu","u",22],["basev","v",22],["baseq","q",22],["baseh","h",23],["basep","p",23],["baseg","g",23],["baseR","R",24],["baseS","S",24]];
  for (const [base, name, width] of stages) {
    check("literal frozen base profile: "+base, input.fixedSource.replace(/\s+/g,"").includes(definitions[base].body.replace(/\s+/g,"")));
    check("same tiled row: "+name, definitions[name].body === "tiled "+base);
    check("derived period reset present: "+name, input.source.includes("private theorem "+base+"_cycle : carry "+base+" 24 = 0"));
  }
  const contract = definitions.CompleteResidueTiledHistory.body;
  check("no added endpoint hypothesis", input.publicRows.find(r=>r.short==="complete_residue_tiled_history").binders === "(k : Nat)");
  check("all nine full maps in endpoint", (contract.match(/nextColumns /g)||[]).length === 9);
  check("all ten admissible rows in endpoint", (contract.match(/Admissible /g)||[]).length === 10);
  check("all ten terminal equalities in endpoint", (contract.match(/carry \([^\n]+?\) \([^\n]+?\) = [01]/g)||[]).length === 10);
  check("full source guard in endpoint", contract.includes("SourceGuard (g k) (P k)"));
  check("same NG and growing contexts retained", contract.includes("ThreeNongrowingHistory (W k) (rho k) (u k) (v k) (q k)") && contract.includes("SameGrowingCoupledContext (W k) (P k) (q k) (h k) (p k) (g k)"));
  check("all named ancestry ports retained", ["Growing1018Ports","Forced11922Ports","ThreeZeroNinePorts","SixZeroEighteenPorts"].every(x=>contract.includes(x)));
  check("least exit5 and first return6 retained", contract.includes("GrowingCoupledLowExit (W k) (P k) (q k) (h k) (p k) (g k) 5") && contract.includes("FirstGReturn (P k) (g k) 5 6"));
  check("before-band interval remains 3<=i<5", contract.includes("∀ i, 3 ≤ i → i < 5 →"));
  check("odd actual width and true centers explicit", contract.includes("L k % 2 = 1") && contract.includes("132 * k + 130") && contract.includes("if k % 2 = 0 then 18 else 0"));
  check("oldest coefficient residue zero explicit", contract.includes("value (oldest k) (L k) % 11 = 0"));
  check("same canonical decimal seed and all history", contract.includes("∃ n, 0 < n ∧ n % 11 = 0") && contract.includes("Canonical (orbit n s) d (stageWidth k s)"));
  check("first relative palindrome10 explicit", contract.includes("∀ s, s < 10 → ¬ Palindrome (orbit n s)") && contract.includes("Palindrome (orbit n 10)"));
  check("actual196 membership not asserted", !/orbit\s+196/.test(contract));
  check("FwdW3 membership not inserted", !/FwdW3/.test(contract));
  check("full-width final low retained", contract.includes("∀ i, i < X k → S k i ≤ 9"));
  check("all public proof bodies present", input.publicRows.every(r=>r.body!==null && r.body.trim().length>0));
  check("source classification explicit", input.source.includes("SOURCE_ONLY_UNCOMPILED"));
  return {classification:"EXECUTED_JS_TEXT_IDENTITY_API_ONLY", checks:results.length, passed:results.filter(r=>r.pass).length, failed:results.filter(r=>!r.pass), results,
    executions:{lean:0,native:0,host:0,provider:0,parameter_instances:0,word_searches:0}, audit_counts:input.counts};
}