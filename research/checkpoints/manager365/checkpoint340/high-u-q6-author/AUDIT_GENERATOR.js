return function (I) {
  const H = Function(I.HASH)();
  const S = Function(I.SCANNER)();
  const P = Function(I.PARSER)();
  const clean = s => s.slice(0, P.mask(s).trimEnd().length).trimEnd();
  const norm = s => P.mask(s).replace(/\s+/g, "");
  const decls = S.scan(I.SOURCE).map(d => ({...d, body:clean(d.body), declaration:clean(d.declaration)}));
  const own = decls.filter(d => !d.private);
  const example = d => d.kind === "theorem"
    ? d.header.replace(new RegExp("^theorem\\s+" + d.name + "\\b"), "example") +
      " := by\n  exact " + d.qualified + " " + d.args.join(" ")
    : "example " + d.binders + " :\n    " + d.qualified + " " +
      d.args.join(" ") + " ↔\n    (" + d.body + ") := by\n  exact Iff.rfl";
  const ownBlocks = own.map(d => ({query:d.qualified,block:example(d)}));
  const render = b => b.block + "\n\n#print axioms " + b.query;
  const sourceOpens = I.SOURCE.split("\n").filter(x => x.startsWith("open "));
  const ownNS = decls.find(d=>!d.private).namespace;
  const publicHeader = "import P196." + ownNS + "\n\n" +
    "set_option autoImplicit false\nset_option Elab.async false\n\n" +
    "open " + ownNS + "\n" + sourceOpens.join("\n") + "\n\n";
  const publicBody = publicHeader + ownBlocks.map(render).join("\n\n") + "\n";
  const roles = ["PARENT_FULL","CLUSTER_FULL","Q6_FULL"];
  const selected = [], seen = new Map(), overlaps = [];
  for (const role of roles) {
    for (const b of P.blocks(I[role])) {
      const old = seen.get(b.query);
      if (old) {
        if (norm(old.binders)!==norm(b.binders) || norm(old.type)!==norm(b.type) ||
            norm(old.proof)!==norm(b.proof)) throw Error("conflicting inherited assertion "+b.query);
        overlaps.push({role,query:b.query});
      } else {seen.set(b.query,b);selected.push({role,...b});}
    }
  }
  const imports = [...new Set(["import P196."+ownNS,
    ...roles.flatMap(role=>I[role].split("\n").filter(x=>x.startsWith("import ")))])];
  const opens = [...new Set([
    ...roles.flatMap(role=>I[role].split("\n").filter(x=>x.startsWith("open "))),
    ...sourceOpens, "open "+ownNS])];
  const fullHeader = imports.join("\n")+"\n\n"+
    "set_option autoImplicit false\nset_option Elab.async false\n\n"+
    opens.join("\n")+"\n\n";
  const fullBody = fullHeader + selected.map(render).join("\n\n") + "\n\n" +
    ownBlocks.map(render).join("\n\n") + "\n";
  const counts = body => {
    const bs=P.blocks(body);
    const bodyCheck=b=>!/^(?:exact\s+)@?[A-Za-z_][A-Za-z0-9_.']*(?:\s|$)/.test(b.proof) ||
      /\brfl\b/.test(b.proof);
    return {assertions:bs.length,ordered_arguments:bs.reduce((n,b)=>n+b.args.length,0),
      full_body_checks:bs.filter(bodyCheck).length};
  };
  return {
    PUBLIC:publicBody,FULL:fullBody,
    manifest:{source:H.ident(I.SOURCE),public:H.ident(publicBody),full:H.ident(fullBody),
      counts:{public:counts(publicBody),full:counts(fullBody)},
      retained_inherited:selected.map(b=>({role:b.role,query:b.query,identity:H.ident(b.block)})),
      consistent_overlaps:overlaps,
      own_queries:own.map(d=>d.qualified),
      header_policy:"All exact supplier imports and namespace opens precede the first assertion; every inherited assertion/proof and axiom query is retained."}
  };
};