function review(I,H,A,assertionBlocks){
 const checks=[];const add=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const member of I.authorMembers)add("author_member_"+member.path,eq(H.ident(member.body),member.identity),member.identity.git_blob);
 add("selected_raw",eq(H.ident(I.raw),I.selectedRaw),I.selectedRaw);
 add("actual_unchanged",eq(H.ident(I.actual),I.actualIdentity),I.actualIdentity);
 add("parent_peer_exact",I.parentPeer.decision==="80c124b1e99dc4ab11e7b45c66965550d6a6fd6d"&&I.parentPeer.complete==="a0c8bc3db27d7e86c70238ef84ee32d0913924b9",I.parentPeer);
 const originalAPI=I.originalAPI,api=I.API;
 for(const e of api.public){
  const source=e.owner.git_blob===I.selectedRaw.git_blob?I.raw:I.actual;
  const d=A.apiDecl(source,e.name,e.owner,e.kind);
  add("public_literal_type_"+e.name,d.header===e.header&&d.type===e.type&&d.binders===e.binders&&eq(d.args,e.args),e.arity);
  add("public_literal_body_"+e.name,d.body===e.body&&d.declaration===e.declaration,e.kind);
 }
 for(const e of api.private_helpers){
  const d=A.apiDecl(I.raw,e.name,e.owner,e.kind);
  add("private_literal_type_"+e.name,d.header===e.header&&d.type===e.type&&eq(d.args,e.args),e.arity);
  add("private_literal_body_"+e.name,d.body===e.body,e.kind);
 }
 const donor=I.references["d693"];
 for(const e of I.originalInverse.literal_helpers){
  const name=e.name;
  const d=A.apiDecl(donor,name,"d693",name==="Cell"||name==="GCell"?"def":"theorem");
  add("original_donor_"+name,d.declaration===e.old&&e.old===e.new,"d69310daf476c952e87fba3d1a15b2b35293538a");
  if(name!=="initial_hp_ports")add("selected_donor_"+name,A.apiDecl(I.raw,name,I.selectedRaw,name==="Cell"||name==="GCell"?"def":"theorem").declaration===e.old,null);
 }
 const auditNames={raw:[2,28,1],actual:[4,29,2],public:[6,57,3],full:[205,1569,111]};
 const inventory={};
 for(const [label,expected]of Object.entries(auditNames)){
  const body=I.audits[label],blocks=assertionBlocks(body);let args=0;let bodies=0;
  for(const x of blocks){
   const p=A.topAssign(x),s=x.slice(0,p).replace(/^example\b/,"").trim(),c=A.topColon(s);
   if(p<0||c<0)throw Error("audit statement parse "+label);
   args+=A.binderArgs(s.slice(0,c).trim()).length;
   if(/\b(?:Iff\.)?rfl\b/.test(x)||/exact ⟨h\.width, h\.columns, h\.carry_bounds, h\.digits⟩/.test(x))bodies++;
  }
  const queries=[...body.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  inventory[label]={queries:queries.length,assertions:blocks.length,arguments:args,bodies};
  add("full_inventory_"+label,eq([blocks.length,args,bodies],expected)&&queries.length===blocks.length,inventory[label]);
  add("audit_identity_"+label,eq(H.ident(body),api.selected_audits[label]),api.selected_audits[label]);
 }
 const newBlocks=assertionBlocks(I.audits.public);
 for(let i=0;i<api.public.length;i++)add("full_public_application_"+api.public[i].name,newBlocks[i]===A.publicExample(api.public[i]),api.public[i].args);
 const oldBlocks=assertionBlocks(I.parentAudit),allBlocks=assertionBlocks(I.audits.full);
 add("parent_audit_count",oldBlocks.length===199,199);
 for(let i=0;i<oldBlocks.length;i++)add("inherited_complete_assertion_"+i,oldBlocks[i]===allBlocks[i],null);
 add("new_public_suffix",eq(allBlocks.slice(oldBlocks.length),newBlocks),6);
 const oldQueries=[...I.parentAudit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 const allQueries=[...I.audits.full.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 add("complete_axiom_query_order",eq(allQueries,[...oldQueries,...api.public.map(x=>x.qualified)]),205);
 let f=I.parentAudit;
 for(const e of I.originalInverse.audit.spans){
  if(e.offset<0||e.offset>f.length||f.slice(e.offset,e.offset+e.before.length)!==e.before)throw Error("audit forward offset");
  f=f.slice(0,e.offset)+e.after+f.slice(e.offset+e.before.length);
 }
 add("parent_audit_forward",f===I.audits.full,null);
 let r=f;for(const e of [...I.originalInverse.audit.spans].reverse()){
  if(e.offset>r.length||r.slice(e.offset,e.offset+e.after.length)!==e.after)throw Error("audit reverse offset");
  r=r.slice(0,e.offset)+e.before+r.slice(e.offset+e.after.length);
 }
 add("parent_audit_reverse",r===I.parentAudit,null);
 for(const e of I.originalInverse.parent_definitions){
  const p=A.apiDecl(I.references.actualParent,e.parent.split(".").at(-1),"d75c","def");
  const c=A.apiDecl(I.actual,e.child.split(".").at(-1),I.actualIdentity,"def");
  add("parent_definition_"+p.name,p.body===e.old&&c.body===e.new&&c.body.slice(e.offset,e.offset+e.old.length)===e.old,e.offset);
 }
 const oldMain=A.apiDecl(I.references.actualParent,"retain_same_ten_eight_accepted","d75c","theorem");
 const newMain=A.apiDecl(I.actual,"retain_same_ten_eight_seventeen",I.actualIdentity,"theorem");
 add("original_nine_binders_literal",oldMain.binders===newMain.binders&&eq(oldMain.args,newMain.args)&&newMain.arity===9,newMain.args);
 add("one_parent_call",(newMain.body.match(/retain_same_ten_eight_accepted t P d p g ht old fourth start/g)||[]).length===1,null);
 add("same_returned_w_W",newMain.body.includes("w, W, hw, stepw, map, surviving, membership, digits, coupled")&&newMain.body.includes("enrich_same_ten_eight_seventeen t W P w d p g (accepted q10)"),null);
 const enrich=A.apiDecl(I.actual,"enrich_same_ten_eight_seventeen",I.actualIdentity,"theorem");
 add("same_raw_words",enrich.body.includes("(columnSum a L) (columnSum r M) (columnSum u U)")&&enrich.body.includes("(columnSum v V) (columnSum w W) (columnSum d P) p g")&&enrich.body.includes("(columnSum b K) system joinedZero incoming u15 q617"),null);
 add("explicit_q4_u5_q6_guards",enrich.body.includes("intro q8 u15 q617"),null);
 add("all_existing_records_returned",enrich.body.includes("beforeB, c, H, beforeC, accepted, refined⟩"),null);
 add("source_imports_raw",eq([...I.raw.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts"]),null);
 add("source_imports_actual",eq([...I.actual.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryTenEightFifteenSeventeenPorts","P196.Direct196Nongrowth.TwoEntryActualTenEightAcceptedAncestors"]),null);
 add("no_admission_bypass",!/\b(?:sorry|admit|axiom)\b/.test(I.raw.replace(/^#print axioms.*$/gm,""))&&!/\b(?:sorry|admit|axiom)\b/.test(I.actual.replace(/^#print axioms.*$/gm,"")),null);
 return {schema:"u15-q6-17-independent-checks-v1",status:"EXECUTED_JAVASCRIPT_TEXT_DATA_ONLY",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),inventory,checks,native_runs:0};
}
return review;