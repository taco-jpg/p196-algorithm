
function runChecks(I,H,A,B,blocks){
 const C=[];const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const ck=(name,pass)=>C.push({name,pass:!!pass});
 for(const [n,r]of Object.entries(I))ck("whole identity "+n,eq(H.ident(r.body),r.identity));
 const api=JSON.parse(I.api.body),inv=JSON.parse(I.inverse.body),fix=JSON.parse(I.ownerCorrection.body);
 const S=I.source.body,O=I.parent.body;
 const owners=Object.fromEntries(["source","parent","ports","structure","frameOwner","frameCore","foundation","prefixOwner"].map(n=>[I[n].identity.git_blob,I[n].body]));
 for(const d of api.source_declarations){
  ck("source literal "+d.name,S.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
  ck("source full header "+d.name,d.declaration.slice(0,B.topBoundary(d.declaration,"assign")).trim()===d.header);
  ck("source full body "+d.name,d.declaration.slice(B.topBoundary(d.declaration,"assign")+2).trim()===d.body);
  ck("source args "+d.name,eq(A.binderArgs(d.binders),d.args)&&d.arity===d.args.length);
 }
 for(const d of api.imported){
  const owner=owners[d.owner.git_blob];
  ck("import owner literal "+d.qualified,owner&&owner.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
  ck("import full header "+d.qualified,d.recursive_equations?d.declaration.startsWith(d.header+"\n"):d.declaration.slice(0,B.topBoundary(d.declaration,"assign")).trim()===d.header);
  ck("import full body "+d.qualified,d.recursive_equations?d.assertion.includes("cases n <;> rfl"):d.declaration.slice(B.topBoundary(d.declaration,"assign")+2).trim()===d.body);
  ck("import args "+d.qualified,eq(A.binderArgs(d.binders),d.args)&&d.arity===d.args.length);
 }
 const pub=api.public,im=api.imported;
 for(const [name,ds,expectedArgs]of [["publicAudit",pub,32],["importedAudit",im,115],["focusedAudit",pub.concat(im),147]]){
  const body=I[name].body,bs=blocks(body);
  ck(name+" count",bs.length===ds.length);
  ck(name+" argument total",bs.reduce((n,b)=>n+A.binderArgs(b.slice(7,B.topBoundary(b,"colon"))).length,0)===expectedArgs);
  ck(name+" exact queries",eq([...body.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),ds.map(d=>d.qualified)));
  ds.forEach((d,i)=>ck(name+" full assertion "+d.qualified,bs[i]===(d.assertion||A.publicExample(d))));
 }
 const fullBlocks=blocks(I.fullAudit.body),oldBlocks=blocks(I.inheritedAudit.body),focus=blocks(I.focusedAudit.body);
 const oldCorrected=oldBlocks.map(x=>x.replaceAll("FoldedDecimal.carry","DecimalDigits.carry"));
 ck("full210 retained complete assertions",eq(fullBlocks,oldCorrected.concat(focus)));
 ck("only two inherited qualifiers",I.inheritedAudit.body.split("FoldedDecimal.carry").length-1===2&&fix.edits.length===2);
 ck("full1556 explicit arguments",fullBlocks.reduce((n,b)=>n+A.binderArgs(b.slice(7,B.topBoundary(b,"colon"))).length,0)===1556);
 ck("full210 axiom queries",([...I.fullAudit.body.matchAll(/^#print axioms /gm)]).length===210);
 const bodyCount=fullBlocks.filter(x=>/\b(?:Iff\.)?rfl\s*$/.test(x)).length+
  fullBlocks.filter(x=>x.includes("SameIncomingDigits")&&x.includes("exact ⟨h.width, h.columns, h.carry_bounds, h.digits⟩")).length;
 ck("full117 body checks",bodyCount===117);
 ck("metadata210 assertions",api.full_assertions.length===210);
 api.full_assertions.forEach((r,i)=>{
  const block=fullBlocks[i],a=B.topBoundary(block,"assign"),c=B.topBoundary(block,"colon");
  ck("full metadata "+(i+1),r.assertion===block&&r.header===block.slice(0,a).trim()&&r.type===block.slice(c+1,a).trim()&&r.proof===block.slice(a+2).trim()&&eq(r.args,A.binderArgs(block.slice(7,c))));
 });
 const endpoint=pub.find(d=>d.name==="retain_same_two_seven_frame"),oldEndpoint=A.apiDecl(O,"retain_same_two_accepted_ports",I.parent.identity);
 ck("Original9 literal binders",endpoint.binders===oldEndpoint.binders);
 ck("Original9 exact ordered arguments",eq(endpoint.args,["t","P","d","p","g","ht","old","fourth","start"]));
 for(const p of inv.parent_body_preservation){
  let reconstructed=p.prepend+p.old.body;
  if(p.terminal_edit)reconstructed=reconstructed.replace(p.terminal_edit.before,p.terminal_edit.after);
  if(p.append)reconstructed+=p.append;
  ck("parent forward "+p.old.name,reconstructed===p.selected.body);
  let back=p.selected.body.slice(p.prepend.length);
  if(p.append)back=back.slice(0,-p.append.length);
  if(p.terminal_edit)back=back.replace(p.terminal_edit.after,p.terminal_edit.before);
  ck("parent inverse "+p.old.name,back===p.old.body);
 }
 const j=inv.retained_destructure_orders;
 ck("same76 pointwise fields",eq(j.newPoint,["oldAccepted",...j.oldPoint,"acceptedTwo"])&&j.newPoint.length===76);
 ck("same31 endpoint fields",eq(j.newGlobal,["oldAcceptedResult",...j.oldGlobal,"twoAccepted"])&&j.newGlobal.length===31);
 const sub=inv.frame_result_exact_substitution;
 ck("entire frame theorem result",sub.original_type.replace(/\b(t|d|p|z|r|a|b|c)\b/g,x=>sub.substitutions[x])===sub.selected_type);
 ck("refined predicate contains full result",pub.find(d=>d.name==="AcceptedSixSevenFrameHistory").body.endsWith(sub.selected_type));
 ck("one parent endpoint call",(S.match(/have parent := retain_same_two_accepted_ports /g)||[]).length===1);
 ck("one history supplier call",(S.match(/actual_two_fourteen_seven_step_history /g)||[]).length===1);
 ck("one frame refinement call",(S.match(/seven_step_six_columns_refinement /g)||[]).length===1);
 ck("same C chosen from prior record",S.includes("rcases history with ⟨wide,B,C,beforeB,beforeC,ports⟩")&&S.includes("using beforeC.1")&&S.includes("ports.2.1"));
 ck("same canonical clock normalization",S.includes("Canonical (orbit 196 (t - 2)) C L")&&S.includes("simpa only [Nat.sub_sub, Nat.reduceAdd] using beforeC.1"));
 ck("age derived in guarded body",S.includes("have original := acceptedTwo q17 u2")&&S.includes("⟨original.1,original.2,by omega,")&&S.includes("101 ≤ t - 9"));
 ck("true guarded conjunction",S.includes("columnSum w W 4 = 17 → columnSum u U 5 = 2 →")&&S.includes("99 ≤ t - 11 ∧ AcceptedSixSevenFrameHistory (t - 9) L a"));
 ck("source has no new predecessor/uniqueness call",!S.includes("previous_columns")&&!S.includes("canonical_unique"));
 ck("source no admitted proof or limits",!/\b(sorry|admit|native_decide|unsafe)\b/.test(S)&&!S.includes("maxHeartbeats")&&!S.includes("maxRecDepth"));
 ck("direct import pair",eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryActualTenSeventeenTwoAcceptedPorts","P196.Actual196TwoFourteenSuppliedSixColumns"]));
 ck("source additive inverse",inv.source_operation.before===null&&inv.source_operation.after===S&&inv.source_inverse.restores===null&&eq(inv.source_inverse.identity,I.source.identity));
 let beforeOwner=I.fullAudit.body;
 for(const e of fix.edits.slice().reverse()){
  ck("owner corrected exact span "+e.offset,beforeOwner.slice(e.offset,e.offset+e.after.length)===e.after);
  beforeOwner=beforeOwner.slice(0,e.offset)+e.before+beforeOwner.slice(e.offset+e.after.length);
 }
 ck("owner inverse exact identity",eq(H.ident(beforeOwner),fix.original_full));
 const scope=inv.audit_scope_history;
 let beforeScope=beforeOwner;
 for(const e of scope.edits.slice().reverse())beforeScope=beforeScope.replace(e.after,e.before);
 ck("scope layout inverse exact identity",eq(H.ident(beforeScope),scope.original_identity));
 ck("full audit named sections",I.fullAudit.body.includes("section RetainedOriginalNineAudit")&&I.fullAudit.body.includes("section SameSevenFrameAttachmentAudit"));
 ck("Foundation exact defining owner",I.foundation.body.includes("namespace DecimalDigits")&&I.foundation.body.includes(fix.owner_declaration)&&fix.existing_query==="DecimalDigits.carry");
 ck("no global alias absence claim",fix.transitive_alias_absence.startsWith("NOT_ESTABLISHED"));
 const peer=JSON.parse(I.framePeer.body);
 ck("closed frame peer selects exact source",peer.verdict==="PASS_SOURCE_API_ONLY_UNCOMPILED"&&eq(peer.selected_source,I.frameCore.identity));
 ck("all new native categories zero",Object.values(api.native).every(x=>x===0));
 return {status:C.every(x=>x.pass)?"PASS_DATA_API_ONLY":"FAIL_DATA_API_ONLY",passed:C.filter(x=>x.pass).length,total:C.length,failed:C.filter(x=>!x.pass),checks:C,native:0};
}
