function verifyMixed(I,P,H){
 const checks=[],add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})}),get=sha=>{if(typeof I.raws[sha]!=="string")throw Error("missing "+sha);return I.raws[sha];},A=JSON.parse(get(I.api)),V=JSON.parse(get(I.inverse)),C=JSON.parse(get(I.complete));
 for(const r of C.records??C.members){const h=H.ident(r.body);add("member:"+r.path,h.git_blob===r.identity.git_blob&&h.sha256===r.identity.sha256&&h.bytes===r.identity.bytes);}
 for(const d of [...A.public,...A.imported_full_bodies]){const p=P.apiDecl(get(d.owner.git_blob),d.name,d.owner);for(const k of["header","binders","args","arity","type","body","declaration"])add("declaration:"+d.name+":"+k,JSON.stringify(p[k])===JSON.stringify(d[k]));}
 const pub=get(A.audit_selection.public.git_blob),full=get(I.selected_full??A.audit_selection.full.git_blob),pb=P.assertionBlocks(pub),fb=P.assertionBlocks(full);
 for(const d of A.public){const target=P.publicExample(P.apiDecl(get(d.owner.git_blob),d.name,d.owner));for(const[k,body,bs]of[["public",pub,pb],["full",full,fb]]){add(k+":"+d.name+":full-contract",bs.filter(b=>b===target).length===1);add(k+":"+d.name+":namespace-before-use",body.slice(0,body.indexOf(target)).includes("open "+d.namespace+"\n"));add(k+":"+d.name+":axiom-query",body.split("#print axioms "+d.qualified+"\n").length===2);}}
 for(const[role,body,bs,count,args,defs]of[["public",pub,pb,12,93,8],["full",full,fb,213,1593,117]]){
  let ar=0;for(const b of bs){const head=b.slice(0,P.topAssign(b)).replace(/^example\b/,"").trim();ar+=P.binderArgs(head.slice(0,P.topColon(head))).length;}
  const nd=bs.filter(b=>/:= by\s+(?:exact\s+)?(?:Iff\.rfl|rfl)\s*$/.test(b)||/:= by\s+funext[^]*\s+cases[^]*<;> rfl\s*$/.test(b)||(/KFourUnitFourPreviousImageCore\.SameIncomingDigits w z K R ↔/.test(b)&&/:= by\s+constructor\s/.test(b))).length;
  add(role+":counts",bs.length===count&&ar===args&&nd===defs,{queries:bs.length,arguments:ar,bodies:nd});
  add(role+":query-count",(body.match(/^#print axioms /gm)||[]).length===count);
 }
 const oldAt=P.apiDecl(get(I.parent_actual),"TenOneThreeAt",I.parent_actual),oldHistory=P.apiDecl(get(I.parent_actual),"ActualTenOneThreeHistory",I.parent_actual),newAt=P.apiDecl(get(I.actual),"TenOneMixedAt",I.actual),newHistory=P.apiDecl(get(I.actual),"ActualTenOneMixedHistory",I.actual),pc=V.parent_constructions;
 add("parent:old-at-literal",oldAt.declaration===pc.old_at);add("parent:old-history-literal",oldHistory.declaration===pc.old_history);
 add("parent:new-at-exact",newAt.body===pc.at_prefix+oldAt.body+"\n"+pc.at_tail);
 add("parent:new-history-exact",newHistory.body===pc.history_prefix+oldHistory.body+"\n"+pc.history_tail);
 const ep=P.apiDecl(get(I.actual),"retain_same_one_mixed",I.actual),old=P.apiDecl(get(I.parent_actual),"retain_same_one_three",I.parent_actual);
 add("original-nine:literal",ep.binders===A.original_nine&&ep.binders===old.binders&&ep.arity===9);add("parent:full-endpoint",A.full_parent_statement===old.declaration);
 for(const f of V.new_files)add("additive:"+f.path,get(f.identity.git_blob)===f.body&&H.ident(f.body).git_blob===f.identity.git_blob);
 for(const h of A.private_helper_copies){const s=P.apiDecl(get(I.raw),h.selected.name,I.raw),d=P.apiDecl(get(h.donor_identity.git_blob),h.donor.name,h.donor_identity);add("helper:"+h.selected.name+":selected",s.declaration===h.selected.declaration);add("helper:"+h.donor.name+":donor",d.declaration===h.donor.declaration);add("helper:"+h.selected.name+":literal",s.declaration===d.declaration);}
 for(const correction of V.audit_namespace_changes){let s=get(correction.before.git_blob);for(const p of correction.spans){add("namespace-correction:unique:"+p.before.slice(-70),s.split(p.before).length===2);s=s.replace(p.before,p.after);}add("namespace-correction:forward:"+correction.after.git_blob,s===get(correction.after.git_blob));for(const p of[...correction.spans].reverse())s=s.replace(p.after,p.before);add("namespace-correction:reverse:"+correction.before.git_blob,s===get(correction.before.git_blob));}
 const inherited=get(I.selected_parent_full??A.audit_selection.inherited.git_blob);
 const split=pub.indexOf("\n\n"),newImports=pub.slice(0,split+1),newSections=pub.slice(split+2); const expected=newImports+inherited+"\n\n"+newSections;add("full:exact-parent-plus-public",full===expected);
 const carryBlocks=fb.filter(b=>/^\s*example \(q : Nat → Nat\) :\s*(?:DecimalDigits|FoldedDecimal)\.carry q =/.test(b));add("carry:one-full-body",carryBlocks.length===1);add("carry:canonical-owner",carryBlocks.length===1&&!/\bFoldedDecimal\.carry\b/.test(carryBlocks[0])&&(carryBlocks[0].match(/\bDecimalDigits\.carry\b/g)||[]).length===2);
 for(const[name,sha]of[["raw",I.raw],["actual",I.actual]]){const s=P.scanLean(get(sha));add("source:"+name+":no-bypass",!/\b(?:sorry|admit|axiom|native_decide|sorryAx)\b/.test(s));add("source:"+name+":autoImplicit",s.includes("set_option autoImplicit false"));add("source:"+name+":async",s.includes("set_option Elab.async false"));}
 return {schema:"p196.root.uniform-mixed.independent-checks.v1",passed:checks.filter(c=>c.pass).length,total:checks.length,failed:checks.filter(c=>!c.pass),checks,qualification:"Text/source/API only; no native verification or branch exclusion."};
}
