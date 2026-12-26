function authorCheckEighteenEighteen(input,U) {
  const checks=[], check=(name,pass)=>checks.push({name,pass:pass===true});
  const source=input.source, audit=input.audit, names=input.types.endpoints, module=input.module;
  check("exact Foundation-only import",source.match(/^import .+$/mg).join("\n")==="import P196.Foundations.LychrelDigitSums");
  check("exact module",source.includes("namespace "+module+"\n")&&source.endsWith("end "+module+"\n"));
  check("exact two public theorems",(source.match(/^theorem /mg)||[]).length===2);
  check("no untrusted proof forms",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(source+"\n"+audit));
  check("strict source options",["autoImplicit false","Elab.async false","maxHeartbeats 4000000"].every(x=>source.includes("set_option "+x)));
  check("exact audit import",audit.startsWith("import "+module+"\n"));
  check("two full audit examples",(audit.match(/^example /mg)||[]).length===2);
  for(let i=0;i<2;i++) {
    const type=i===0?input.types.local:input.types.actual;
    check("literal source type "+names[i],source.includes("theorem "+names[i]+"\n    "+type+" := by\n"));
    check("literal audit type "+names[i],audit.includes("example "+type+" := by\n"));
    check("source axiom command "+names[i],source.includes("#print axioms "+module+"."+names[i]+"\n"));
    check("audit axiom command "+names[i],audit.includes("#print axioms "+module+"."+names[i]+"\n"));
  }
  for(const helper of input.copied) check("exact copied helper "+helper.name,source.includes(helper.source)&&input.donor.includes(helper.source));
  check("same actual time retained",input.types.actual.includes("Canonical (orbit 196 (k-1)) a L"));
  check("complete column join retained",input.types.actual.includes("(∀ i : Nat, i < W →\n        nextColumns (columnSum a L) L i = columnSum d W i)"));
  check("nongrowing width retained",input.types.actual.includes("carry (columnSum a L) L = 0 ∧ L = W"));
  check("low cut retained",input.types.actual.includes("carry (columnSum a L) 2,carry (columnSum a L) 3] = [0,0,0,0]"));
  check("high cut retained",input.types.actual.includes("carry (columnSum a L) (L-2),carry (columnSum a L) (L-3)] = [0,0,0,z]"));
  check("correlated bit relation retained",input.types.local.includes("z+2*f*v = f+v")&&input.types.actual.includes("z+2*f*v = f+v"));
  check("actual four-width caller retained",input.types.actual.includes("(hW : 4 ≤ W)"));
  check("four-width reflection derived",source.includes("columnSum_symmetric d W 1")&&source.includes("have hW5 : 5 ≤ W"));
  check("two uses of accepted eighteen scalar",(source.match(/:= ng_eighteen _ _ _/g)||[]).length===2);
  check("saved new scalar result only",input.scalarResult.tested===304&&input.scalarResult.satisfying===4&&input.scalarResult.failures.length===0);
  check("one new scalar only",(source.match(/^private theorem ng_eighteen_affine_third/mg)||[]).length===1);
  check("failed old growing helper absent",!source.includes("growing_outer_at_most_ten"));
  check("public source does not assert False",!input.types.local.includes("False")&&!input.types.actual.includes("False"));
  return {schema:"p196-author-source-check-v1",status:checks.every(x=>x.pass)?"SOURCE_AUTHOR_PASS_NATIVE_PENDING":"BLOCKED",
    checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,
    source_bytes:U.utf8encode(source).length,source_sha256:U.sha256(U.utf8encode(source)),
    audit_bytes:U.utf8encode(audit).length,audit_sha256:U.sha256(U.utf8encode(audit)),
    native_actions:0,original196_status:"UNDECIDED"};
}
