return function independent(I,M){
const H=Function(I.REVIEW_HASH)(),Z=JSON.parse(I.REVIEW_HELPERS),E=Function(Z.E+";return {apiDecl};")(),R=Function(Z.R+";return {maskLeanPreservingLength};")(),P=Function(I.REVIEW_PARSER)();
const checks=[],eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b)}),ok=(name,v)=>checks.push({name,pass:!!v}),norm=s=>R.maskLeanPreservingLength(s).replace(/\s+/g," ").trim(),count=(s,t)=>s.split(t).length-1;
const A=JSON.parse(I.api),V=JSON.parse(I.inverse),C=JSON.parse(I.AUTHOR_COMPLETE),receipt=JSON.parse(I.AUTHOR_RECEIPT),byPin={};
for(const row of M.inputs){const id=H.ident(I[row.role]);for(const k of ["bytes","sha256","git_blob"])eq("input."+row.role+"."+k,id[k],row.identity[k]);byPin[id.git_blob]=I[row.role];}
eq("selected.source-pin",H.ident(I.source).git_blob,"328de4f057b486878265e52e2b69e47be16951fa");eq("carrier.record-count",C.records.length,19);eq("receipt.complete",receipt.complete,H.ident(I.AUTHOR_COMPLETE));
for(const r of C.records){eq("carrier.member."+r.name,H.ident(r.body),r.identity);const rr=receipt.members.find(x=>x.name===r.name);eq("receipt.member."+r.name,rr.identity,r.identity);ok("receipt.match."+r.name,rr.match);}
for(const [key,role] of [["source","source"],["public_audit","public"],["full_audit","full"]]){eq("api.selected."+key,A.selected[key],H.ident(I[role]));eq("carrier.selected."+key,C.selected[key],H.ident(I[role]));}
const ownNames=[...R.maskLeanPreservingLength(I.source).matchAll(/^(?:private )?(?:def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
eq("own.inventory",ownNames,A.own_declarations.map(x=>x.name));eq("own.count",ownNames.length,14);
for(const a of A.own_declarations){const d=E.apiDecl(I.source,a.name,H.ident(I.source).git_blob);for(const k of ["qualified","kind","header","binders","type","args","arity","body","declaration","owner"])eq("own."+a.name+"."+k,d[k],a[k]);}
for(const a of A.supplied_and_used_contracts){const b=byPin[a.owner];ok("supplier.present."+a.name,typeof b==="string");const d=E.apiDecl(b,a.name,a.owner);for(const k of ["qualified","header","binders","type","args","body","declaration","owner"])eq("supplier."+a.name+"."+k,d[k],a[k]);}
eq("suppliers.count",A.supplied_and_used_contracts.length,29);
for(const c of A.literal_private_copies){const d=E.apiDecl(I.source,c.name,H.ident(I.source).git_blob),old=E.apiDecl(byPin[c.owner.git_blob],c.name,c.owner.git_blob);eq("copy."+c.name,d.declaration,old.declaration);eq("copy.record."+c.name,c.declaration,old.declaration);eq("copy.hash."+c.name,H.ident(old.declaration),c.identity);}
eq("copies.count",A.literal_private_copies.length,7);
let forward=V.source.template;for(const c of V.source.copies){eq("inverse.placeholder."+c.name,count(forward,c.placeholder),1);forward=forward.replace(c.placeholder,c.declaration);}eq("inverse.forward",forward,I.source);
let reverse=I.source;for(const c of V.source.copies){eq("inverse.body."+c.name,count(reverse,c.declaration),1);reverse=reverse.replace(c.declaration,c.placeholder);}eq("inverse.reverse",reverse,V.source.template);
const pub=P.blocks(I.public),full=P.blocks(I.full),parent=P.blocks(I.parent_full);
const totals=xs=>{const direct=xs.filter(x=>new RegExp("^exact @?"+x.query.replace(/\./g,"\\.")+"(?:\\s|$)").test(x.proof)).length;return{assertions:xs.length,arguments:xs.reduce((a,b)=>a+b.args.length,0),complete_body_assertions:xs.length-direct,terminal_exact_rfl_subset:xs.filter(x=>/exact (?:Iff\.)?rfl\s*$/.test(x.proof)).length};};
eq("audit.public.counts",totals(pub),{assertions:3,arguments:49,complete_body_assertions:2,terminal_exact_rfl_subset:2});eq("audit.full.counts",totals(full),{assertions:406,arguments:3857,complete_body_assertions:232,terminal_exact_rfl_subset:226});
eq("audit.parent.count",parent.length,403);eq("audit.parent.raw-literal",I.full.slice(I.full.indexOf(I.parent_full),I.full.indexOf(I.parent_full)+I.parent_full.length),I.parent_full);eq("audit.parent.raw-occurrence",count(I.full,I.parent_full),1);
for(let n=0;n<parent.length;n++)for(const k of ["query","block","binders","type","proof","args"])eq("audit.inherited."+n+"."+k,full[n][k],parent[n][k]);
for(let n=0;n<pub.length;n++)for(const k of ["query","block","binders","type","proof","args"])eq("audit.appended."+n+"."+k,full[parent.length+n][k],pub[n][k]);
const fmap=new Map(full.map(b=>[b.query,b]));eq("audit.unique",fmap.size,406);
for(const a of [...A.own_declarations.filter(x=>!x.header.startsWith("private ")),...A.supplied_and_used_contracts]){
 const b=fmap.get(a.qualified);ok("audit.covered."+a.qualified,!!b);if(!b)continue;
 eq("audit.binders."+a.qualified,b.binders,a.binders);
 const expected=a.kind==="def"?a.qualified+" "+a.args.join(" ")+" ↔ ("+a.body+")":a.type;
 eq("audit.type."+a.qualified,norm(b.type),norm(expected));
 eq("audit.proof."+a.qualified,b.proof,a.kind==="def"?"exact Iff.rfl":"exact "+a.qualified+" "+a.args.join(" "));
 eq("audit.axiom-query."+a.qualified,count(I.full,"#print axioms "+a.qualified+"\n"),1);
}
const namespace="Direct196Nongrowth.TwoEntryDirectFlatHighNineAncestorCompatibility";
for(const role of ["public","full"]){const blocks=role==="public"?pub:full;for(const b of blocks.filter(x=>x.query.startsWith(namespace+".")))ok("visibility."+role+"."+b.query,b.opens.includes(namespace));ok("module.import."+role,I[role].startsWith("import P196."+namespace+"\n"));ok("audit.no-import-after-example."+role,!/^import /m.test(I[role].slice(I[role].indexOf("example"))));}
const endpoint=E.apiDecl(I.source,"high_nine_ancestor_from_older_history",H.ident(I.source).git_blob),old=E.apiDecl(I.parent_source,"high_nine_ra_from_older_history",H.ident(I.parent_source).git_blob);
eq("raw17.literal-binders",endpoint.binders,old.binders);eq("raw17.literal-args",endpoint.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]);ok("raw17.whole-parent-first",endpoint.type.startsWith("("+old.type+") ∧"));
const earlier=E.apiDecl(I.source,"HighNineRhoOneEarlierData",H.ident(I.source).git_blob),ancestor=E.apiDecl(I.source,"HighNineAncestorData",H.ident(I.source).git_blob);
ok("retained.complete-RA",ancestor.body.startsWith("HighNineRAData L W P a r u v q h p g s ∧"));
const prior=E.apiDecl(I.parent_source,"high_nine_prior_digit",H.ident(I.parent_source).git_blob);
ok("retained.entire-prior-digit",norm(ancestor.body).startsWith(norm(prior.type)+" ∧"));
const six="carry b (s - 2) = 0 ∧ carry b (L - (s - 2)) = 0 ∧ carry c (s - 2) = 0 ∧ carry c (L - (s - 2)) = 0 ∧ carry e (s - 2) = 0 ∧ carry e (L - (s - 2)) = 0";
ok("guard.six-explicit",norm(earlier.body).includes("¬ ("+six+")"));ok("guard.rho1-U1-R0",norm(ancestor.body).includes("u s = 1 → r s = 0 → carry r s = 1 →"));
eq("guard.supply",norm(JSON.parse(I.supply).explicit_guard),six);eq("guard.api",norm(A.scope.guard),six);
const snippets=[
["same-parent","have retained := high_nine_ra_from_older_history L W P J a r u v q h p g b c e f old"],
["same-count","(retained.2 k positiveK before i highExit).2 count positive bounded walk nine"],
["actual-start","have hStart : h i = 9 := highExit.1.1.1"],["actual-head","have hZero : h 0 = 3 := ports.1"],
["positive-s","have three : 3 ≤ i + 2 * count := by omega"],
["original-center","supplied_exit_center_bound W P q h p g k ctx.1 (by omega) before"],
["same-J-width","have ancestorWidth : J + 1 = L := old.2.2.1.1"],
["strict-F-room","have fRoom : i + 2 * count + 1 < J := by omega"],
["last-count","have last := walk (count - 1) (by omega)"],
["last-index","i + 2 * (count - 1) = i + 2 * count - 2"],
["last-supplied","old three fRoom ra last.1 one zero rho"],
["prior-thm","(high_nine_prior_digit L W P a r u v q h p g s data).2 one zero"],
["uPrevious","have uPrevious : carry u (s - 1) = 0"],
["vPrevious","have vPrevious : carry v (s - 1) = 0 := gate.2.2.2.1"],
["same-R-cell","actual_ng_cell W r (s - 2) ar endR (by omega)"],
["R-10","r (s - 2) = 10 ∧ carry r (s - 2) = 0 ∧"],
["actual-A-cell","actual_growing_cell L a (s - 2) aa endA (by omega) (by omega)"],
["earlier-true-recurrence","folded_carry_transition a L (s - 3) (by omega) aa.2.2.2.1"],
["earlier-A","a (s - 3) = 2 + 9 * carry a (s - 2)"],
["earlier-A-back","carry a (L - (s - 3)) = carry a (s - 2)"],
["retained-BCE","old.1.1.2.2.1 old.2.1 old.2.2.1"],
["true-F-window","actual_a_window J L f e (s - 1) (by omega) af endF mapF"],
["true-final-F","actual_growing_cell J f (s + 1) af endF (by omega) room"],
["shifted-final-outer","GCell z y last nextOut inner finalOut nextInner finalInner"],
["first-remainder","have firstSmall : x + l ≤ 1 + 10 * out := by omega"],
["first-shared","have sameFirst : out = back := by omega"],
["second-positive","have secondPositive : 1 + 10 * nextOut ≤ y + out := by omega"],
["second-small","have secondSmall : y + out ≤ 3 + 10 * nextOut := by omega"],
["second-shared","have sameSecond : nextOut = inner := by omega"],
["last-remainder","have reflectedFollowing : y + nextInner ≤ 4 + 10 * inner := by omega"]];
for(const [n,s]of snippets)ok("inspected.body."+n,norm(I.source).includes(norm(s)));
const z=E.apiDecl(I.source,"zero_ancestor_chain",H.ident(I.source).git_blob);
for(const row of ["b","c","e"])for(let j=0;j<4;j++){const index=j?"(t + "+j+")":"t";ok("chain.physical."+row+j,z.body.includes("actual_ng_cell L "+row+" "+index+" "));ok("chain.complete."+row+j,z.body.includes("have "+row+j+"Ports :"));}
const consumer=E.apiDecl(I.source,"actual_zero_ancestor_inlets_impossible",H.ident(I.source).git_blob),rho=E.apiDecl(I.source,"actual_rho_one_earlier",H.ident(I.source).git_blob);
ok("room.consumer-before-F",consumer.binders.includes("(room : s + 1 < J)"));
ok("room.main-before-consumer",endpoint.body.indexOf("have fRoom")<endpoint.body.indexOf("exact actual_rho_one_earlier"));
ok("room.positive-before-A-map",rho.binders.includes("(positive : 3 ≤ s)"));
eq("query.own",I.source.match(/^#print axioms .+$/gm),["#print axioms HighNineRhoOneEarlierData","#print axioms HighNineAncestorData","#print axioms high_nine_ancestor_from_older_history"]);
eq("source.direct-imports",I.source.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineRACompatibility","import P196.Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts","import P196.Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor","import P196.Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor"]);
for(const rx of [/\bsorry\b/,/\badmit\b/,/\bby_contra\b/,/^axiom /m,/^import Mathlib/m,/\bnative_decide\b/,/\bunsafe\b/,/\bpartial\b/])ok("no-new-admission."+rx.toString(),!rx.test(R.maskLeanPreservingLength(I.source)));
const corr=JSON.parse(I.OBSERVER_CORRECTION),initial=JSON.parse(I.ORIGINAL_REPORT);
eq("observer.forward",I.ORIGINAL_CHECKER.replace(corr.span.before,corr.span.after),I.AUTHOR_CHECKER);
eq("observer.reverse",I.AUTHOR_CHECKER.replace(corr.span.after,corr.span.before),I.ORIGINAL_CHECKER);
eq("observer.original-counts",[initial.total,initial.passed,initial.failed],[6132,6126,6]);
eq("observer.original-pin",H.ident(I.ORIGINAL_REPORT),corr.original_report);
const generated=Function("return "+I.generator)()({helper:I.helper,parser:I.parser_carrier.slice(0,I.parser_carrier.indexOf("\nfunction "))+"\n",source:I.source,source_identity:H.ident(I.source),parent_full:I.parent_full});
eq("regenerated.public",generated.publicBody,I.public);eq("regenerated.full",generated.fullBody,I.full);
const reproduced=Function("return "+I.AUTHOR_CHECKER)()(I,JSON.parse(I.AUTHOR_MANIFEST));
eq("author.reproduction",JSON.stringify(reproduced,null,2)+"\n",I.AUTHOR_REPORT);eq("author.counts",[reproduced.total,reproduced.passed,reproduced.failed],[6132,6132,0]);
const failed=checks.filter(x=>!x.pass);
return{schema:"p196.agent295.high_nine_ancestor.independent_checks.v1",status:failed.length?"CHANGES_REQUESTED_SOURCE_DATA":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",selected_source:H.ident(I.source),total:checks.length,passed:checks.length-failed.length,failed:failed.length,checks,author_reproduction:{total:6132,byte_exact:JSON.stringify(reproduced,null,2)+"\n"===I.AUTHOR_REPORT},native:0,host:0,provider:0,ref:0,enumeration:0,qualification:"Independent text/identity/interface checks plus separately recorded mathematical source review. No Lean elaboration or native acceptance."};
};