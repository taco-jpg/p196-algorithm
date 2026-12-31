function runChecks(I,H) {
 const A=Function(I.apiHelpers+";return {decl,apiDecl,publicExample,binderArgs,balanced,combine};")();
 const R=Function(I.reader+";return {topBoundary};")();
 const E=Function(I.assertionReader+";return {assertionBlocks};")();
 const rows=[],check=(name,pass)=>rows.push({name,pass:!!pass});
 for(const name of ["source","publicAudit","focusedAudit","fullAudit","api","inverse","parentSource","parentFullAudit","parentPublicAudit","coreSource","corePublicAudit","portsAudit"]){
  const v=I[name],got=H.ident(v.body);
  check(name+"_exact_identity",["bytes","sha256","git_blob"].every(f=>got[f]===v.identity[f]));
 }
 const s=I.source.body,api=JSON.parse(I.api.body),inv=JSON.parse(I.inverse.body);
 const old=api.retained_parent_public,np=api.public;
 check("original_nine_literal",np.at(-1).binders===old.at(-1).binders&&np.at(-1).arity===9&&JSON.stringify(np.at(-1).args)===JSON.stringify(old.at(-1).args));
 check("pointwise_only_supplied_input",np[3].arity===8&&np[3].binders.includes("history : TenTwoSevenFrameAt t W P w d p g"));
 check("public_inventory",np.length===5&&np.reduce((n,d)=>n+d.arity,0)===32&&np.filter(d=>d.kind==="def").length===3);
 check("exact_imports",JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.Direct196Nongrowth.TwoEntryActualTenSeventeenTwoSevenStepFrame","P196.Actual196TwoFourteenSuppliedFourthSixColumns"]));
 for(const d of api.source_declarations)check("source_"+d.name,s.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
 for(const d of old)check("parent_"+d.name,I.parentSource.body.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
 for(const d of np)check("public_full_"+d.name,I.publicAudit.body.includes(A.publicExample(d)));
 check("whole_accepted_first",np[0].body.startsWith("AcceptedSixSevenFrameHistory t L a ∧"));
 check("whole_pointwise_first",np[1].body.startsWith("TenTwoSevenFrameAt t W P w d p g ∧"));
 check("whole_actual_first",np[2].body.startsWith("ActualTenTwoSevenFrameHistory t P d p g ∧"));
 const ds=inv.predicate_deltas,start=ds[0].before_body.indexOf("      SevenStepFrame");
 const expected="AcceptedSixSevenFrameHistory t L a ∧\n  "+ds[0].before_body.slice(0,start)+ds[0].group_indent+"("+ds[0].original_frame_tail+") ∧\n    "+ds[0].appended_fourth_tail;
 check("accepted_body_forward",expected===ds[0].after_body&&ds[0].after_body===np[0].body);
 check("accepted_body_inverse",ds[0].before_body.slice(0,start)+"      "+ds[0].original_frame_tail===ds[0].before_body);
 check("pointwise_body_forward",ds[1].prepend+ds[1].before_body.replace(ds[1].old_span,ds[1].new_span)===ds[1].after_body&&ds[1].after_body===np[1].body);
 check("pointwise_body_inverse",ds[1].after_body.slice(ds[1].prepend.length).replace(ds[1].new_span,ds[1].old_span)===ds[1].before_body);
 check("actual_body_forward",ds[2].prepend+ds[2].before_body+ds[2].append===ds[2].after_body&&ds[2].after_body===np[2].body);
 check("actual_body_inverse",ds[2].after_body.slice(ds[2].prepend.length,-ds[2].append.length)===ds[2].before_body);
 check("one_core_application",(s.match(/\bseven_step_fourth_six_columns_refinement\b/g)||[]).length===1);
 check("no_historical_constructor",!s.includes("actual_two_fourteen_seven_step_history"));
 check("no_copied_cell_or_first_three_proof",!s.includes("GCell")&&!s.includes("seven_step_six_columns_refinement")&&!/\b(omega|decide|native_decide)\b/.test(s));
 check("same_frame_projections",s.includes("p0 z0 r0 n0 n4 a7 b7 c7 n7 refined.1 refined.2.1"));
 check("same_guarded_existing_frame",s.includes("enrich_same_accepted_fourth_frame (t - 9) L a original.2.2.2"));
 check("old_guarded_result_retained",s.includes("⟨original.1,original.2.1,original.2.2.1,original.2.2.2,"));
 check("same_original9_parent_call",s.includes("retain_same_two_seven_frame t P d p g ht old fourth start"));
 check("same_q10_pointwise_call",s.includes("enrich_same_two_fourth_frame t W P w d p g (sevenFrame q10)"));
 check("no_placeholder_or_unsafe",!/\b(sorry|admit|axiom|unsafe)\b/.test(s));
 const core=api.imported_new[0],cut=core.type.lastIndexOf(") ∧\n    carry (columnSum e4 J4) (J4 - 3)");
 const tail=core.type.slice(cut+4).trim().replace(/\bp\b/g,"p0").replace(/\bz\b/g,"z0").replace(/\br\b/g,"r0");
 check("exact_core_tail_renaming",cut>=0&&tail===ds[0].appended_fourth_tail);
 const vars=x=>x.split(",").map(x=>x.trim()).filter(Boolean);
 const rcasesHistory=x=>vars(/rcases history with\s*⟨([\s\S]*?)⟩/.exec(x)?.[1]||"");
 const oldPoint=A.decl(I.parentSource.body,"enrich_same_two_seven_frame"),newPoint=A.decl(s,"enrich_same_two_fourth_frame");
 check("pointwise_field_spine",JSON.stringify(rcasesHistory(newPoint))===JSON.stringify(["oldTwoAccepted",...rcasesHistory(oldPoint)]));
 const rcasesActual=x=>vars(/rcases selected with\s*⟨([\s\S]*?)⟩/.exec(x)?.[1]||"");
 const oldActual=A.decl(I.parentSource.body,"retain_same_two_seven_frame"),newActual=A.decl(s,"retain_same_two_fourth_frame");
 check("actual_field_spine",JSON.stringify(rcasesActual(newActual))===JSON.stringify(["oldTwoAcceptedResult",...rcasesActual(oldActual),"sevenFrame"]));
 const helper=A.decl(s,"enrich_same_accepted_fourth_frame");
 check("all23_supplied_frame_witnesses",helper.includes("e1,e2,e3,e4,e5,e6,e7,J1,J2,J3,J4,J5,J6,J7,\n      p0,z0,r0,n0,n4,a7,b7,c7,n7,refined")&&helper.includes("e1,e2,e3,e4,e5,e6,e7,J1,J2,J3,J4,J5,J6,J7,\n    p0,z0,r0,n0,n4,a7,b7,c7,n7,fourth"));
 check("full_audit_assembly",A.combine([I.parentFullAudit.body,I.publicAudit.body,I.corePublicAudit.body,I.portsAudit.body])===I.fullAudit.body);
 check("focused_audit_assembly",A.combine([I.publicAudit.body,I.parentPublicAudit.body,I.corePublicAudit.body,I.portsAudit.body])===I.focusedAudit.body);
 const oldBlocks=E.assertionBlocks(I.parentFullAudit.body),blocks=E.assertionBlocks(I.fullAudit.body);
 const queries=[...I.fullAudit.body.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 oldBlocks.forEach((b,i)=>check("old_contract_"+(i+1),blocks[i]===b));
 let argumentCount=0;
 blocks.forEach((b,i)=>{
  const assignment=R.topBoundary(b,"assign"),header=b.slice(0,assignment).trim(),colon=R.topBoundary(header,"colon");
  const binders=header.slice(7,colon).trim(),args=A.binderArgs(binders),d=api.full_assertions[i];
  argumentCount+=args.length;
  check("full_API_contract_"+(i+1),d.assertion===b&&d.header===header&&d.binders===binders&&d.type===header.slice(colon+1).trim()&&
   JSON.stringify(d.args)===JSON.stringify(args)&&d.proof===b.slice(assignment+2).trim()&&d.query===queries[i]);
 });
 check("full217_1622",blocks.length===217&&queries.length===217&&argumentCount===1622);
 check("body_inventory117_plus4",api.inventory.full.body_checks===117+np.filter(d=>d.kind==="def").length+1);
 check("selected_parent_carry_owner",I.parentFullAudit.identity.git_blob==="f04277959a623b25112356efe7639d9f61e7e2e4"&&!I.fullAudit.body.includes("FoldedDecimal.carry "));
 for(const a of inv.additions){
  const v=[I.source,I.publicAudit,I.focusedAudit,I.fullAudit].find(x=>x.path===a.path);
  check("additive_inverse_"+a.path,a.before===""&&v?.body===a.after&&H.ident(a.after).git_blob===a.identity.git_blob);
 }
 const guard=inv.preseal_layout_guard;
 for(const f of guard.affected_files){
  const v=[I.source,I.publicAudit,I.focusedAudit,I.fullAudit].find(x=>x.path===f.path);
  const before=v.body.replace(guard.after,guard.before);
  check("layout_exact_inverse_"+f.path,v.body.split(guard.after).length===2&&H.ident(before).git_blob===f.before.git_blob&&before.replace(guard.before,guard.after)===v.body);
 }
 const oldSource=s.replace(guard.after,guard.before);
 for(const d of api.source_declarations)check("layout_header_unchanged_"+d.name,A.apiDecl(oldSource,d.name,guard.source_before).header===d.header);
 for(const [label,v] of [["source",I.source],["public",I.publicAudit],["focused",I.focusedAudit],["full",I.fullAudit]])check(label+"_balanced",A.balanced(v.body));
 check("parent_peer_bound",api.supplier_reviews.parent.decision==="959685a50ddc4a785ac284e784d5647ddc68d534");
 check("core_peer_bound",api.supplier_reviews.fourth_row.decision==="e3d1cd34014e1ff3c34087e2c0f4a3b7fcb0809e"&&api.supplier_reviews.fourth_row.status==="SOURCE_API_ONLY_UNCOMPILED");
 check("original_pending_comment_qualified",api.dependency_peer_qualification.original_source_comment==="Dependency peer remains pending."&&s.includes("Dependency peer remains pending."));
 return {schema:"p196-thin-attachment-data-checks-v1",status:rows.every(r=>r.pass)?"PASS_DATA_SOURCE_ONLY":"HAS_FAILED_CHECK",
  count:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),rows,
  retained_field_counts:{pointwise:rcasesHistory(newPoint).length,actual:rcasesActual(newActual).length},
  limits:{lean_parser:0,native:0,host:0,providers:0,refs:0}};
}