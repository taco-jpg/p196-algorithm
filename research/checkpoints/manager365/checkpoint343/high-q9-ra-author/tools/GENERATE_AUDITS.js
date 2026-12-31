function generate(input) {
  const {P}=Function(input.helper)();
  const {P:AP,A}=Function(input.parser+";return {P,A};")();
  const names=["HighNineRProfiles","HighNineZeroRAProfile","HighNineRAData","high_nine_ra_from_older_history","high_nine_prior_digit"];
  const own=names.map(name=>P.apiDecl(input.source,name,input.source_identity.git_blob));
  const module="P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineRACompatibility";
  const namespace="Direct196Nongrowth.TwoEntryDirectFlatHighNineRACompatibility";
  const commands=[...new Set(input.source.match(/^open .+$/gm)||[])].concat("open "+namespace);
  const section=commands.join("\n")+"\n\n"+own.map(d=>P.publicExample(d)+"\n\n#print axioms "+d.qualified).join("\n\n")+"\n";
  const publicBody="import "+module+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\n"+section;
  const high=A(input.high_full,AP),oldA=A(input.old_a_full,AP);
  const seen=new Map(high.map(x=>[x.query,x]));
  const norm=s=>s.replace(/\s+/g," ").trim();
  const duplicates=oldA.filter(x=>seen.has(x.query));
  for(const x of duplicates)for(const key of ["binders","type","proof"])
    if(norm(x[key])!==norm(seen.get(x.query)[key]))throw Error("Conflicting inherited assertion: "+x.query+" / "+key);
  const missing=oldA.filter(x=>!seen.has(x.query));
  const oldCommands=[...new Set(input.old_a_full.match(/^open .+$/gm)||[])];
  const oldAppend="\n/- Additional exact imported contracts from the A-window owner. -/\n"+
    oldCommands.join("\n")+"\n\n"+
    missing.map(x=>"example "+x.block+"\n\n#print axioms "+x.query).join("\n\n")+"\n";
  const fullBody="import "+module+"\n\n"+input.high_full+
    oldAppend+"\n/- Current complete public contracts. -/\n"+section;
  function counts(body){
    const xs=A(body,AP);
    const terminal=xs.filter(x=>/exact (?:Iff\.)?rfl\s*$/.test(x.proof)).length;
    const direct=xs.filter(x=>new RegExp("^exact @?"+x.query.replace(/[.*+?^\$\{\}()|[\]\\]/g,"\\$&")+"(?:\\s|$)").test(x.proof)).length;
    return {assertions:xs.length,arguments:xs.reduce((n,x)=>n+x.args.length,0),
      complete_body_assertions:xs.length-direct,terminal_exact_rfl_subset:terminal};
  }
  return {publicBody,fullBody,section,oldAppend,own,
    matched:duplicates.map(x=>x.query),added:missing.map(x=>x.query),
    public_counts:counts(publicBody),full_counts:counts(fullBody)};
}