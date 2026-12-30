function checkSource294(I,R) {
 const out=[],J=JSON.stringify; const check=(name,pass,detail)=>out.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const source=I.expandLists(R.strip(I.source)),audit=R.strip(I.audit);
 const norm=R.normalizer(I.defs),eq=(a,b)=>J(norm(a))===J(norm(b));
 const names=["actual_fourteen_five_ten_entry_outside_598","actual_five_to_ten_does_not_imply_598_prefix"];
 const ds=names.map(n=>R.declaration(source,n));
 check("public arities 0 and1",J(ds.map(d=>d.groups.length))==="[0,1]");
 for(const d of ds){
  const a=R.declaration(audit,d.name+"_literal");
  check("complete input count "+d.name,d.groups.length===a.groups.length);
  for(let k=0;k<d.groups.length;k++)check("complete input "+d.name+" "+k,eq(d.groups[k].ast,a.groups[k].ast));
  check("complete result "+d.name,eq(d.resultAst,a.resultAst));
  check("literal proof is exact endpoint application "+d.name,a.body==="by\n  exact "+d.name+(d.groups.length?" "+d.groups.map(g=>g.name).join(" "):""));
 }
 check("Canonical template from exact Foundation",J(I.defs.Canonical)===J(R.defFrom(I.foundation,"Canonical")));
 check("source sole original admitted-provider import",J(I.source.match(/^import .*$/gm))===J(["import P196.Agent124ForwardInvariant.Agent124Forward"]));
 check("audit sole current import",J(I.audit.match(/^import .*$/gm))===J(["import Actual196OuterTenNon598EntryCore"]));
 check("source two axiom queries",(I.source.match(/^#print axioms /gm)||[]).length===2&&(I.source.match(/^#check /gm)||[]).length===0);
 check("audit two axiom queries",(I.audit.match(/^#print axioms /gm)||[]).length===2&&(I.audit.match(/^#check /gm)||[]).length===0);
 check("existing actual100 theorem reused exactly once",(I.source.match(/Agent124\.Forward\.orbit196_100/g)||[]).length===1);
 check("existing orbit_add theorem reused exactly once",(I.source.match(/LychrelCertificates\.orbit_add 196 100 8/g)||[]).length===1);
 check("old actual100 calculation not copied",!I.source.includes("orbit 196 100 =")&&!I.source.includes("no_palindrome_through_100"));
 check("closed proof source has no oracle or admission",!/(?:^|\s)(?:sorry|admit|native_decide|axiom|unsafe)(?:\s|$)/m.test(R.strip(I.source)));
 check("both actual successor identities use explicit equality transport",I.source.includes("exact (congrArg step actual108).trans edge108")&&I.source.includes("exact (congrArg step actual109).trans edge109"));
 check("full598 guard remains in compared expression",I.source.includes("[5,9,8,9+5*a,14-a,10*a+5*z]")&&I.source598.includes("[5,9,8,9+5*a,14-a,10*a+5*z]"));
 check("outside result covers all Nat a,z without dropping any bit case",I.source.includes("private theorem outside598 (a z : Nat)")&&I.source.includes("∀ a z : Nat, wordPrefix"));
 check("fixed contradiction uses only actual second coefficient",I.source.includes("have mismatch : (8 : Nat) = 9 :=")&&I.source.includes("xs.getD 1 0"));
 const body=R.declaration(source,names[1]).body;
 check("false universal bridge is instantiated at same actual109/110",body.includes("bridge 109 51 D109 D110")&&body.includes("canonical109 canonical110"));
 check("source labels narrow high-eleven route separately",I.source.includes("not the narrower high-eleven route"));
 check("no palindrome test or claim is added",!R.strip(I.source).includes("Palindrome"));
 return out;
}