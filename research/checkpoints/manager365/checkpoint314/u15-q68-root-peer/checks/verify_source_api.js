function verifyQ6(I,P,H){
 const checks=[];const add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
 const get=sha=>{if(!(sha in I.raws))throw Error("missing raw "+sha);return I.raws[sha];};
 const A=JSON.parse(get(I.api)),V=JSON.parse(get(I.inverse)),C=JSON.parse(get(I.complete));
 for(const r of C.records){const h=H.ident(r.body);add("member:"+r.path,h.git_blob===r.identity.git_blob&&h.sha256===r.identity.sha256&&h.bytes===r.identity.bytes);}
 for(const d of [...A.public,...A.private_helpers]){
  const p=P.apiDecl(get(d.owner.git_blob),d.name,d.owner);
  for(const k of ["qualified","kind","header","binders","args","arity","type","body","declaration","opens","offset"])add("declaration:"+d.name+":"+k,JSON.stringify(p[k])===JSON.stringify(d[k]));
 }
 const allPublic=A.public,rawPublic=allPublic.filter(d=>d.owner.git_blob===I.raw),actualPublic=allPublic.filter(d=>d.owner.git_blob===I.actual);
 add("new-public-counts",allPublic.length===6&&allPublic.reduce((n,d)=>n+d.arity,0)===57&&allPublic.filter(d=>d.kind==="def").length===3);
 for(const [role,expected]of[["raw",rawPublic],["actual",actualPublic],["public",allPublic]]){
  const body=get(A.selected_audits[role].git_blob),blocks=P.assertionBlocks(body);
  add("audit:"+role+":count",blocks.length===expected.length);
  for(const d of expected){const target=P.publicExample(P.apiDecl(get(d.owner.git_blob),d.name,d.owner));add("audit:"+role+":"+d.name+":full-contract",blocks.filter(b=>b===target).length===1);const use=body.indexOf(target);add("audit:"+role+":"+d.name+":namespace-before-use",use>=0&&body.slice(0,use).includes("open "+d.namespace+"\n"));add("audit:"+role+":"+d.name+":axiom-request",body.split("#print axioms "+d.qualified+"\n").length===2);}
 }
 const full=get(A.selected_audits.full.git_blob),blocks=P.assertionBlocks(full);
 let argumentCount=0;for(const b of blocks){const head=b.slice(0,P.topAssign(b)).replace(/^example\b/,"").trim();argumentCount+=P.binderArgs(head.slice(0,P.topColon(head))).length;}
 add("full-audit:211-queries",blocks.length===211);
 add("full-audit:1626-arguments",argumentCount===1626,{observed:argumentCount});
 add("full-audit:211-axiom-requests",(full.match(/^#print axioms /gm)||[]).length===211);
 const bodyBlocks=blocks.filter(b=>/:= by\s+(?:exact\s+)?(?:Iff\.rfl|rfl)\s*$/.test(b)||/:= by\s+funext[^]*\s+cases[^]*<;> rfl\s*$/.test(b)||(/Direct196Nongrowth\.KFourUnitFourPreviousImageCore\.SameIncomingDigits w z K R ↔/.test(b)&&/:= by\s+constructor\s/.test(b))); const bodies=bodyBlocks.length;
 add("full-audit:114-definition-bodies",bodies===114,{observed:bodies});
 for(const d of allPublic){const target=P.publicExample(P.apiDecl(get(d.owner.git_blob),d.name,d.owner));add("full-audit:"+d.name+":literal-contract",blocks.filter(b=>b===target).length===1);}
 for(const f of V.added_files){add("additive:"+f.role+":empty-before",f.before===""&&H.ident(f.before).git_blob===f.before_identity.git_blob);add("additive:"+f.role+":exact-after",get(f.after_identity.git_blob)===f.after&&H.ident(f.after).git_blob===f.after_identity.git_blob);}
 add("inverse:no-replacements",V.replacement_files.length===0);
 let rebuilt=get(V.audit.before.git_blob);
 for(const s of [...V.audit.spans].sort((a,b)=>b.at-a.at)){add("inverse:audit-old-span:"+s.at,rebuilt.slice(s.at,s.at+s.before.length)===s.before);rebuilt=rebuilt.slice(0,s.at)+s.after+rebuilt.slice(s.at+s.before.length);}
 add("inverse:audit-forward",rebuilt===get(V.audit.after.git_blob));
 let restored=rebuilt;const asc=[...V.audit.spans].sort((a,b)=>a.at-b.at);let delta=0;const reverse=asc.map(s=>{const x={...s,selectedAt:s.at+delta};delta+=s.after.length-s.before.length;return x;}).reverse();
 for(const s of reverse){add("inverse:audit-new-span:"+s.at,restored.slice(s.selectedAt,s.selectedAt+s.after.length)===s.after);restored=restored.slice(0,s.selectedAt)+s.before+restored.slice(s.selectedAt+s.after.length);}
 add("inverse:audit-reverse",restored===get(V.audit.before.git_blob));
 for(const d of V.parent_definitions){const old=P.apiDecl(get(I.parentActual),d.parent,I.parentActual),now=P.apiDecl(get(I.actual),d.selected,I.actual);add("parent:"+d.parent+":body",old.body===d.old);add("parent:"+d.selected+":body",now.body===d.new);add("parent:"+d.selected+":literal-inclusion",d.new.slice(d.offset,d.offset+d.old.length)===d.old);add("parent:"+d.selected+":identity",H.ident(d.old).git_blob===d.old_identity.git_blob&&H.ident(d.new).git_blob===d.new_identity.git_blob);}
 for(const h of V.literal_helpers){add("helper:"+h.name+":before",P.apiDecl(get(h.owner),h.name,h.owner).declaration===h.before);add("helper:"+h.name+":after",P.apiDecl(get(I.raw),h.name,I.raw).declaration===h.after);add("helper:"+h.name+":literal",h.before===h.after);}
 const endpoint=P.apiDecl(get(I.actual),"retain_same_ten_eight_residual",I.actual),parent=P.apiDecl(get(I.parentActual),"retain_same_ten_eight_seventeen",I.parentActual);
 add("original-nine:literal-binders",endpoint.binders===parent.binders&&endpoint.arity===9&&A.original_nine.old===parent.binders&&A.original_nine.new===endpoint.binders);
 for(const [name,sha]of[["raw",I.raw],["actual",I.actual]]){const s=P.scanLean(get(sha));add("policy:"+name+":no-proof-bypass",!/\b(?:sorry|admit|axiom|native_decide|sorryAx)\b/.test(s));add("policy:"+name+":autoImplicit-false",s.includes("set_option autoImplicit false"));add("policy:"+name+":async-false",s.includes("set_option Elab.async false"));}
 return {schema:"p196.root.q68.source-api-checks.v1",passed:checks.filter(c=>c.pass).length,total:checks.length,failed:checks.filter(c=>!c.pass),checks,qualification:"Text/API custody only; no Lean invocation, native acceptance, new admission, full-word realization or branch exclusion."};
}
