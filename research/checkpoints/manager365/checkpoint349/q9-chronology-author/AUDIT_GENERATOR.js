function generate(input) {
  const {H,P}=Function(input.helper)();
  const prefix=input.parser_carrier.slice(0,input.parser_carrier.indexOf("\nfunction "))+"\n";
  const {P:AP,A}=Function(prefix+";return {P,A};")();
  function section(source,names) {
    const identity=H.ident(source);
    const declarations=names.map(n=>P.apiDecl(source,n,identity.git_blob));
    const namespace=declarations[0].namespace;
    const opens=[...new Set(source.match(/^open .+$/gm)||[])].concat("open "+namespace);
    const body=opens.join("\n")+"\n\n"+declarations.map(d=>
      P.publicExample(d)+"\n\n#print axioms "+d.qualified).join("\n\n")+"\n";
    return {body,declarations,module:"P196."+namespace};
  }
  const residue=section(input.residue_source,
    ["HighNineRegularAncestorCompatibility","HighNineRegularAncestorData",
      "high_nine_regular_ancestors_from_older_history"]);
  const selected=section(input.source,
    ["HighNineZeroRExcludedData","high_nine_zero_r_from_older_history"]);
  const publicPrelude=m=>"import "+m+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\n";
  const residuePublic=publicPrelude(residue.module)+residue.body;
  const residueFull="import "+residue.module+"\n\n"+input.parent_full+
    "\n/- Additive SAME-row residue contracts; no exclusion is asserted here. -/\n"+residue.body;
  const publicBody=publicPrelude(selected.module)+selected.body;
  const fullBody="import "+selected.module+"\n\n"+residueFull+
    "\n/- Additive original-last-walk consumer; all preceding assertions stay literal. -/\n"+selected.body;
  function counts(body) {
    const xs=A(body,AP);
    const direct=xs.filter(x=>new RegExp("^exact @?"+x.query.replace(/[.*+?^\$\{\}()|[\]\\]/g,"\\$&")+"(?:\\s|$)").test(x.proof)).length;
    return {assertions:xs.length,arguments:xs.reduce((n,x)=>n+x.args.length,0),
      complete_body_assertions:xs.length-direct,
      terminal_exact_rfl_subset:xs.filter(x=>/exact (?:Iff\.)?rfl\s*$/.test(x.proof)).length};
  }
  return {residuePublic,residueFull,publicBody,fullBody,
    residueSection:residue.body,selectedSection:selected.body,
    residueDeclarations:residue.declarations,selectedDeclarations:selected.declarations,
    counts:{residue_public:counts(residuePublic),residue_full:counts(residueFull),
      public:counts(publicBody),full:counts(fullBody)}};
}