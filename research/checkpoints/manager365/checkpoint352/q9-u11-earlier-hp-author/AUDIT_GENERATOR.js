function generate(input) {
  const {H,P}=Function(input.helper)();
  const prefix=input.parser_carrier.slice(0,input.parser_carrier.indexOf("\nfunction "))+"\n";
  const {P:AP,A}=Function(prefix+";return {P,A};")();
  const names=["HighNineU11EarlierQOneAt","HighNineU11EarlierQOneData","high_nine_u11_earlier_q_one_from_older_history"];
  const own=names.map(n=>P.apiDecl(input.source,n,H.ident(input.source).git_blob));
  const namespace=own[0].namespace;
  const opens=[...new Set(input.source.match(/^open .+$/gm)||[])].concat("open "+namespace);
  const section=opens.join("\n")+"\n\n"+own.map(d=>P.publicExample(d)+"\n\n#print axioms "+d.qualified).join("\n\n")+"\n";
  const publicBody="import P196."+namespace+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\n"+section;
  const fullBody="import P196."+namespace+"\n\n"+input.parent_full+
    "\n/- Additive SAME earlier-Q1/H-P consumer; the original entry bound precedes before-history and every parent assertion remains literal. -/\n"+section;
  function counts(body){
    const xs=A(body,AP);
    const direct=xs.filter(x=>new RegExp("^exact @?"+x.query.replace(/[.*+?^\$\{\}()|[\]\\]/g,"\\$&")+"(?:\\s|$)").test(x.proof)).length;
    return{assertions:xs.length,arguments:xs.reduce((n,x)=>n+x.args.length,0),complete_body_assertions:xs.length-direct,
      terminal_exact_rfl_subset:xs.filter(x=>/exact (?:Iff\.)?rfl\s*$/.test(x.proof)).length};
  }
  return{publicBody,fullBody,section,own,public_counts:counts(publicBody),full_counts:counts(fullBody)};
}