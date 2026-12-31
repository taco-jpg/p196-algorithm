function generate(input) {
  const {P}=Function(input.helper)();
  const {P:AP,A}=Function(input.parser+";return {P,A};")();
  const names=["HighNineRhoZeroBProfile","HighNineRhoZeroBData","high_nine_rho_zero_b_from_older_history"];
  const own=names.map(name=>P.apiDecl(input.source,name,input.source_identity.git_blob));
  const module="P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineRhoZeroBIncoming";
  const namespace="Direct196Nongrowth.TwoEntryDirectFlatHighNineRhoZeroBIncoming";
  const commands=[...new Set(input.source.match(/^open .+$/gm)||[])].concat("open "+namespace);
  const section=commands.join("\n")+"\n\n"+
    own.map(d=>P.publicExample(d)+"\n\n#print axioms "+d.qualified).join("\n\n")+"\n";
  const donorOffset=input.donor_public.indexOf("open ");
  if(donorOffset<0)throw Error("donor namespace prelude absent");
  const donorSection=input.donor_public.slice(donorOffset);
  const publicBody="import "+module+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\n"+section;
  const fullBody="import "+module+"\n\n"+input.parent_full+
    "\n/- Literal complete d301 public supplier family, including its A9 exceptional mode. -/\n"+donorSection+
    "\n/- Additive current contracts; the complete prior audit remains literal. -/\n"+section;
  function counts(body) {
    const xs=A(body,AP);
    const direct=xs.filter(x=>new RegExp("^exact @?"+x.query.replace(/[.*+?^\$\{\}()|[\]\\]/g,"\\$&")+"(?:\\s|$)").test(x.proof)).length;
    return {assertions:xs.length,arguments:xs.reduce((n,x)=>n+x.args.length,0),
      complete_body_assertions:xs.length-direct,
      terminal_exact_rfl_subset:xs.filter(x=>/exact (?:Iff\.)?rfl\s*$/.test(x.proof)).length};
  }
  return {publicBody,fullBody,section,donorSection,own,public_counts:counts(publicBody),full_counts:counts(fullBody)};
}