function verifyFourth(I,P,H){
 const checks=[],add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})}),get=s=>{if(typeof I.raws[s]!=="string")throw Error("missing input "+s);return I.raws[s];},norm=s=>s.replace(/\s+/g," ").trim();
 const A=JSON.parse(get(I.api)),C=JSON.parse(get(I.complete)),V=JSON.parse(get(I.inverse)),s=get(I.source),parent=get(I.parent);
 for(const r of C.members){const h=H.ident(r.body);add("member:"+r.path,["bytes","sha256","git_blob"].every(k=>h[k]===r.identity[k]));}
 const all=[...A.complete_source_declarations,...A.ordered_audit_contracts];
 for(const d of all){
  const p=P.apiDecl(get(d.owner.git_blob),d.name,d.owner);
  if(d.recursive_equations){p.header=p.declaration.split("\n")[0];p.type=p.header.slice(P.topColon(p.header)+1).trim();p.body=d.name==="carry"?"fun n => match n with\n      | 0 => 0\n      | i + 1 => (q i + DecimalDigits.carry q i) / 10":"fun n => match n with\n      | 0 => []\n      | n + 1 => q start :: SevenColumnProjection.segment q (start + 1) n";}
  if(d.name==="FiveTwelveGrowingPorts"){const tail=p.declaration.slice(d.declaration.length);add("ports:trailing-text-only-comments",P.scanLean(tail).trim()==="");p.declaration=p.declaration.split("\n\n-- Existing declaration:")[0];p.body=p.body.split("\n\n-- Existing declaration:")[0];}
  for(const k of ["header","binders","args","arity","type","body","declaration"])add("declaration:"+d.qualified+":"+k,JSON.stringify(p[k])===JSON.stringify(d[k]));
  add("owner-bytes:"+d.qualified,["bytes","sha256","git_blob"].every(k=>H.ident(get(d.owner.git_blob))[k]===d.owner[k]));
 }
 const full=get(I.full),pub=get(I.public),ports=get(I.ports),imported=get(I.imported),old=get(I.parent_audit),fb=P.assertionBlocks(full),queries=[...full.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 add("inventory:23-full-assertions",fb.length===23);add("inventory:23-full-queries",queries.length===23);add("inventory:151-arguments",A.ordered_audit_contracts.reduce((n,d)=>n+d.arity,0)===151);
 add("inventory:15-full-definitions",A.ordered_audit_contracts.filter(d=>d.kind==="def").length===15);
 add("inventory:one-public28",A.public_theorems.length===1&&A.public_theorems[0].arity===28);
 for(let i=0;i<A.ordered_audit_contracts.length;i++){
  const d=A.ordered_audit_contracts[i],a=d.audit;
  add("audit-order:"+d.qualified,fb[i]===a.assertion&&a.ordinal===i+1);
  add("query-order:"+d.qualified,queries[i]===d.qualified&&d.query===d.qualified);
  add("audit-binders:"+d.qualified,a.binders===d.binders&&JSON.stringify(a.args)===JSON.stringify(d.args));
  let expected=P.publicExample(d);
  if(d.recursive_equations)expected="example "+d.binders+" :\n    "+d.qualified+" "+d.args.join(" ")+" = ("+d.body+") := by\n  funext n\n  cases n <;> rfl";
  add("literal-contract:"+d.qualified,a.assertion===expected);
 }
 add("public-assembly",P.assertionBlocks(pub).length===1&&P.assertionBlocks(pub)[0]===fb[0]);
 add("ports-assembly",P.assertionBlocks(ports).length===1&&P.assertionBlocks(ports)[0]===fb[1]);
 add("all-parent-assertions-literal",JSON.stringify(fb.slice(2))===JSON.stringify(P.assertionBlocks(old)));
 add("full-combination",P.combine([pub,ports,old])===full);add("imported-combination",P.combine([ports,old])===imported);
 const nd=A.public_theorems[0],od=P.apiDecl(parent,"seven_step_six_columns_refinement",A.exact_parent.source);
 add("same28-original-binders",nd.binders===od.binders&&JSON.stringify(nd.args)===JSON.stringify(od.args));
 add("whole-parent-first",norm(nd.type).startsWith("("+norm(od.type)+") ∧ "));
 add("same-one-parent-application",(nd.body.match(/\bseven_step_six_columns_refinement\b/g)||[]).length===1);
 add("all-seven-existing-witnesses",nd.args.slice(2,10).join(",")==="d,e1,e2,e3,e4,e5,e6,e7");
 add("no-new-public-input",nd.args.length===28&&nd.args.at(-2)==="history"&&nd.args.at(-1)==="rowPrefix");
 add("one-direct-import",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Actual196TwoFourteenSuppliedSixColumns"]));
 add("explicit-options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
 add("no-proof-hole",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(P.scanLean(s)));
 add("no-new-actual-history-constructor",!/\b(?:seven_step_history|retain_same_two_seven_frame)\b/.test(nd.body));
 add("two-true-growing-cells",/\bactual_growing_cell J4 Q 4 aq endQ\b/.test(nd.body)&&/\bactual_growing_cell J4 Q 5 aq endQ\b/.test(nd.body));
 add("reflected-inlet-from-recurrence",nd.body.includes("(folded_carry_transition Q J4 3")&&nd.body.includes("have betaThree : carry Q (J4 - 3) = r := by omega"));
 add("ports-used-only-to-bound-r",JSON.stringify(nd.body.match(/ports4(?:\.[12])+\.?1?/g))===JSON.stringify(["ports4.2.2.1"]));
 add("retained-final-cut-only-bound",nd.type.includes("carry (columnSum e4 J4) (J4 - 6) ≤ 1"));
 add("carry-full-owner",full.includes("DecimalDigits.carry q = (fun n => match n with")&&!/\bFoldedDecimal\.carry\b/.test(full));
 for(const x of V.additions){add("inverse-empty-before:"+x.path,x.before==="");add("inverse-selected:"+x.path,x.after===get(x.after_identity.git_blob)&&H.ident(x.after).git_blob===x.after_identity.git_blob);}
 add("inverse-parent-source",V.unchanged_parent.full_source===parent);add("inverse-parent-audit",V.unchanged_parent.full_audit===old);
 for(const d of V.helper_donors){const n=P.apiDecl(s,d.name,A.selected_source),o=P.apiDecl(parent,d.name,A.exact_parent.source);add("literal-helper-reuse:"+d.name,n.declaration===o.declaration&&d.exact_declaration===o.declaration);}
 return {schema:"p196.manager365.fourth-row.independent-source-checks.v1",status:"SOURCE_DATA_ONLY_NOT_LEAN",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}