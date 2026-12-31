return function generateHighEighteenAudits(source, parentFull, donorFull, helperSource, parserSource) {
  const { P: api } = Function(helperSource)();
  const { P, A } = Function(parserSource + ";return {P,A};")();
  const own = [...api.scanLean(source).matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)/gm)]
    .map(m => api.apiDecl(source, m[1]));
  const pub = own.filter(d => !d.header.startsWith("private "));
  const moduleName = "P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit";
  const namespace = "Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit";
  const opens = [...new Set([...source.matchAll(/^open .+$/gm)].map(m => m[0]).concat("open " + namespace))];
  const section = opens.join("\n") + "\n\n" + pub.map(d =>
    api.publicExample(d) + "\n\n#print axioms " + d.qualified).join("\n\n") + "\n";
  const publicAudit = "import " + moduleName + "\n\nset_option autoImplicit false\nset_option Elab.async false\n\n" + section;
  const base = A(parentFull, P), donor = A(donorFull, P);
  const known = new Map(base.map(d => [d.query, d]));
  const compact = s => s.replace(/\s/g, "");
  const shared = [], missing = [];
  for (const d of donor) {
    const old = known.get(d.query);
    if (!old) missing.push(d);
    else {
      if (compact(old.binders) !== compact(d.binders) || compact(old.type) !== compact(d.type))
        throw Error("Conflicting inherited assertion: " + d.query);
      shared.push(d.query);
    }
  }
  if (missing.length !== 14 || donor.slice(-14).some((d, i) => d.query !== missing[i].query))
    throw Error("Unexpected noncontiguous donor tail");
  if (!donorFull.slice(missing[0].offset).startsWith("example "))
    throw Error("Audit boundary does not start at example");
  const donorTail = [...new Set([...donorFull.slice(0, missing[0].offset).matchAll(/^open .+$/gm)].map(m => m[0]))].join("\n") + "\n\n" +
    donorFull.slice(missing[0].offset);
  const fullAudit = parentFull.replace(/^import [^\n]+/, "import " + moduleName) +
    "\n\n/- Exact missing Q9/Q18 donor contracts. -/\n" + donorTail +
    "\n\n/- Current complete public contracts. -/\n" + section;
  const count = ds => ({declarations: ds.length, arguments: ds.reduce((n,d) => n+d.args.length,0),
    bodies: ds.filter(d => /exact (?:Iff\.rfl|rfl)\s*$/.test(d.proof)).length});
  return {public: publicAudit, full: fullAudit, counts: {public:count(A(publicAudit,P)),full:count(A(fullAudit,P))},
    inherited_parent:base.length, inherited_shared:shared, inherited_missing:missing.map(d=>d.query)};
};