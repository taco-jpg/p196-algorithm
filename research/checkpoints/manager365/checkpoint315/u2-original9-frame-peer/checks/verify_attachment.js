return function reviewFrameAttachment(I){
 const H=Function(I.hash_helper.body)(),P=Function(I.parser.body)(),checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const rec=path=>{const r=I.members.find(x=>x.path===path);if(!r)throw Error("Missing "+path);return r;};
 const norm=s=>P.mask(s).replace(/\s+/g," ").trim();
 const clean=d=>{const declaration=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return {...d,declaration,body:declaration.slice(P.top(declaration,":=")+2).trim()};};
 const declarations=s=>P.scan(s).map(clean);
 const source=rec("sources/P196/Direct196Nongrowth/TwoEntryActualTenSeventeenTwoSevenStepFrame.lean");
 const api=JSON.parse(rec("FULL_API.json").body),inverse=JSON.parse(rec("SOURCE_AND_AUDIT_INVERSE.json").body);
 const sourceDecl=declarations(source.body),find=n=>{const d=sourceDecl.find(x=>x.name===n);if(!d)throw Error(n);return d;};
 const oldDecl=declarations(I.owners.parent.body),old=n=>oldDecl.find(x=>x.name===n);
 const publicDecl=sourceDecl.filter(d=>!d.private);
 function audits(s){
  const out=[],qs=[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  for(const m of s.matchAll(/^example\b/gm)){
   const rest=s.slice(m.index+7),end=/^(?:example\b|#print\b|open\b|set_option\b|namespace\b|section\b|end\b|import\b)/m.exec(rest),block=rest.slice(0,end?end.index:rest.length).trim();
   const markers=[...block.matchAll(/:=\s*by\b/g)],marker=markers[markers.length-1];if(!marker)throw Error("assertion proof boundary");
   const header=block.slice(0,marker.index).trim(),colon=P.top(header,":"),binders=header.slice(0,colon).trim();
   out.push({binders,args:P.args(binders),type:header.slice(colon+1).trim(),proof:block.slice(marker.index+marker[0].length).trim(),query:qs[out.length]});
  }
  if(out.length!==qs.length)throw Error("query count");
  return out;
 }
 const isBody=x=>{const s=norm(x.proof);return s==="exact Iff.rfl"||s==="exact rfl"||s.startsWith("constructor ")||/^funext\b[\s\S]*rfl$/.test(s);};
 const counts=a=>[a.length,a.reduce((n,x)=>n+x.args.length,0),a.filter(isBody).length];
 const change=(s,b,a)=>{if(s.split(b).length!==2)throw Error("not unique edit");return s.replace(b,a);};
 const apply=(s,edits,reverse=false)=>{let out=s;for(const e of [...edits].sort((a,b)=>b.offset-a.offset)){const b=reverse?e.after:e.before,a=reverse?e.before:e.after;if(out.slice(e.offset,e.offset+b.length)!==b)throw Error("offset");out=out.slice(0,e.offset)+a+out.slice(e.offset+b.length);}return out;};
 const pattern=d=>(/rcases\s+\w+\s+with\s*⟨([^]*?)⟩/.exec(P.mask(d.body))||[])[1]?.split(",").map(x=>x.trim());
 const returned=d=>{const b=P.mask(d.body),i=b.lastIndexOf("exact ⟨");return b.slice(i+7,b.indexOf("⟩",i)).split(",").map(x=>x.trim());};
 for(const m of I.members){
  check("member_hash:"+m.path,eq(H.ident(m.body),m.identity));
  check("member_publication:"+m.path,m.publication.created_sha===m.identity.git_blob&&m.publication.whole_read_sha===m.identity.git_blob&&m.publication.whole_read===true);
 }
 for(const [k,r] of Object.entries(I.owners))check("owner_hash:"+k,eq(H.ident(r.body),r.identity));
 check("hash_helper_identity",eq(H.ident(I.hash_helper.body),I.hash_helper.identity));
 check("parser_identity",eq(H.ident(I.parser.body),I.parser.identity));
 check("author_receipt_identity",eq(H.ident(I.author_receipt.body),I.author_receipt.identity));
 const receipt=JSON.parse(I.author_receipt.body);
 check("author_receipt_complete",eq(receipt.complete,I.author_complete));
 check("author_receipt_source",eq(receipt.selected_source,source.identity));
 check("source_pin",source.identity.git_blob==="1f1daf82fc75bed663f6fa642ece8687ac664cc4");
 check("source_API_identity",eq(api.source,source.identity));
 check("source_direct_imports",eq([...P.mask(source.body).matchAll(/^import\s+(\S+)$/gm)].map(x=>x[1]),api.direct_imports)&&eq(api.direct_imports,["P196.Direct196Nongrowth.TwoEntryActualTenSeventeenTwoAcceptedPorts","P196.Actual196TwoFourteenSuppliedSixColumns"]));
 check("source_options",source.body.includes("set_option autoImplicit false")&&source.body.includes("set_option Elab.async false"));
 check("source_no_placeholders_or_axioms",!/\b(?:sorry|admit|axiom)\b/.test(P.mask(source.body)));
 check("source_no_linter_suppression",!/\bset_option\s+(?:linter|warningAsError)/.test(P.mask(source.body)));
 check("source_no_reserved_prefix_binder",!/\b(?:have|let)\s+prefix\b|\(prefix\s*:/.test(P.mask(source.body)));
 check("source_declaration_inventory",sourceDecl.length===6&&publicDecl.length===5&&sourceDecl.filter(x=>x.private).length===1);
 for(const d of sourceDecl){
  const a=api.source_declarations.find(x=>x.name===d.name);
  check("decl_header:"+d.name,a&&a.header===d.header);
  check("decl_binders_type:"+d.name,a&&a.binders===d.binders&&a.type===d.type);
  check("decl_args:"+d.name,a&&eq(a.args,d.args)&&a.arity===d.arity);
  check("decl_body:"+d.name,a&&a.body===d.body);
  check("decl_owner_span:"+d.name,a&&eq(a.owner,source.identity)&&source.body.slice(a.offset,a.offset+a.declaration.length)===a.declaration);
  check("decl_no_unused_explicit_parameter:"+d.name,d.args.every(arg=>new RegExp("\\b"+arg.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"\\b").test(P.mask(d.type+" "+d.body))));
 }
 check("public_inventory_names",eq(publicDecl.map(x=>x.name),api.public.map(x=>x.name)));
 const ownerMap=new Map(Object.values(I.owners).map(r=>[r.identity.git_blob,r]));
 for(const d of api.imported){
  const r=ownerMap.get(d.owner.git_blob);
  check("imported_owner:"+d.qualified,!!r&&eq(d.owner,r.identity));
  check("imported_exact_span:"+d.qualified,!!r&&r.body.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
  const parsed=r&&!d.recursive_equations?declarations("namespace "+d.namespace+"\n"+d.declaration+"\nend "+d.namespace+"\n").find(x=>x.name===d.name):undefined;
  if(!d.recursive_equations){
   check("imported_header:"+d.qualified,parsed&&parsed.header===d.header);
   check("imported_type_binders:"+d.qualified,parsed&&parsed.type===d.type&&parsed.binders===d.binders);
   check("imported_body:"+d.qualified,parsed&&parsed.body===d.body);
  }
 }
 const paths={
  public:"audits/FullPublic5_32_3Bodies.lean",
  imported:"audits/FullImported14_115_10Bodies.lean",
  focused:"audits/FullFocused19_147_13Bodies.lean",
  full:"audits/FullOriginalNine210_1556_117Bodies.lean",
  inherited:"references/OriginalFull191_1409.lean"
 };
 const A=Object.fromEntries(Object.entries(paths).map(([k,p])=>[k,audits(rec(p).body)]));
 const expectedCounts={public:[5,32,3],imported:[14,115,10],focused:[19,147,13],full:[210,1556,117],inherited:[191,1409,104]};
 for(const [k,p] of Object.entries(paths)){
  check("audit_counts:"+k,eq(counts(A[k]),expectedCounts[k]),counts(A[k]));
  check("audit_API_identity:"+k,eq(api.inventory[k].identity,rec(p).identity));
 }
 function checkAssertion(a,d,label){
  check(label+":binders",a.binders===d.binders&&eq(a.args,d.args));
  check(label+":query",a.query===d.qualified);
  if(d.recursive_equations){
   const expected="SevenColumnProjection.segment q start = (fun n => match n with | 0 => [] | n + 1 => q start :: SevenColumnProjection.segment q (start + 1) n)";
   check(label+":full_recursive_equation",norm(a.type)===expected);
   check(label+":proof",norm(a.proof)==="funext n cases n <;> rfl");
  }else if(d.kind==="def"){
   const op=d.type==="Prop"?"↔":"=",call=d.qualified+" "+d.args.join(" "),expected=call+" "+op+" ("+d.body+")";
   check(label+":full_definition_body",norm(a.type)===norm(expected));
   check(label+":proof",norm(a.proof)===(op==="↔"?"exact Iff.rfl":"exact rfl"));
  }else{
   check(label+":full_theorem_result",a.type===d.type);
   check(label+":proof",norm(a.proof)===norm("exact "+d.qualified+" "+d.args.join(" ")));
  }
 }
 A.public.forEach((a,i)=>checkAssertion(a,api.public[i],"public:"+api.public[i].name));
 A.imported.forEach((a,i)=>checkAssertion(a,api.imported[i],"imported:"+api.imported[i].name));
 check("audit_focused_order",eq(A.focused,[...A.public,...A.imported]));
 check("audit_full_current_tail",eq(A.full.slice(191),A.focused));
 check("audit_full_API_count",api.full_assertions.length===210);
 for(let i=0;i<A.full.length;i++){
  const a=A.full[i],d=api.full_assertions[i];
  check("full_API_assertion:"+String(i+1),d.ordinal===i+1&&d.query===a.query&&d.binders===a.binders&&d.type===a.type&&eq(d.args,a.args)&&norm(d.proof)==="by "+norm(a.proof));
 }
 const correction=JSON.parse(rec("history/INHERITED_CARRY_OWNER_CORRECTION.json").body);
 const corrected=rec(paths.full).body,original=apply(corrected,correction.edits,true);
 check("owner_correction:two_exact_tokens",correction.edits.length===2&&correction.edits.every(e=>e.before==="FoldedDecimal.carry"&&e.after==="DecimalDigits.carry"));
 check("owner_correction:before_hash",eq(H.ident(original),correction.original_full));
 check("owner_correction:after_hash",eq(H.ident(corrected),correction.selected));
 check("owner_correction:forward_whole",apply(original,correction.edits)===corrected);
 check("owner_correction:inverse_whole",apply(apply(original,correction.edits),correction.edits,true)===original);
 const oldFull=audits(original);
 check("owner_correction:whole_inherited_assertions_literal",eq(oldFull.slice(0,191),A.inherited));
 check("owner_correction:only_one_assertion_changed",A.full.map((x,i)=>eq(x,oldFull[i])?null:i).filter(x=>x!==null).length===1);
 check("owner_correction:all_queries_literal",eq(A.full.map(x=>x.query),oldFull.map(x=>x.query)));
 const carry=A.full.find(x=>x.query==="DecimalDigits.carry");
 check("owner_correction:actual_declared_recursive_owner",norm(carry.type)==="DecimalDigits.carry q = (fun n => match n with | 0 => 0 | i + 1 => (q i + DecimalDigits.carry q i) / 10)");
 check("owner_correction:Foundation_declaration",I.owners.foundation.body.includes("namespace DecimalDigits")&&I.owners.foundation.body.includes(correction.owner_declaration)&&correction.literal_defining_owner.git_blob===I.owners.foundation.identity.git_blob);
 check("owner_correction:no_global_alias_absence_claim",correction.transitive_alias_absence.startsWith("NOT_ESTABLISHED"));
 const hist=inverse.audit_scope_history;let namespaceVersion=original;
 for(const e of hist.edits)namespaceVersion=change(namespaceVersion,e.after,e.before);
 check("scope_correction:original_hash",eq(H.ident(namespaceVersion),hist.original_identity));
 let sectionVersion=namespaceVersion;for(const e of hist.edits)sectionVersion=change(sectionVersion,e.before,e.after);
 check("scope_correction:forward_whole",sectionVersion===original&&eq(H.ident(sectionVersion),hist.selected_identity));
 check("scope_correction:named_sections",corrected.includes("section RetainedOriginalNineAudit")&&corrected.includes("section SameSevenFrameAttachmentAudit")&&!corrected.includes("namespace RetainedOriginalNineAudit")&&!corrected.includes("namespace SameSevenFrameAttachmentAudit"));
 for(const k of ["public","imported","focused"]){
  const text=rec(paths[k]).body,first=text.indexOf("\nexample");
  check("audit_namespaces:"+k,text.slice(0,first).includes("open Direct196Nongrowth.TwoEntryActualTenSeventeenTwoSevenStepFrame")&&text.slice(0,first).includes("SevenColumnProjection")&&text.slice(0,first).includes("open CarryHistory")&&text.slice(0,first).includes("open Actual196TwoFourteenOuterDescent Actual196TwoFourteenSuppliedSixColumns"));
 }
 const currentSection=corrected.slice(corrected.indexOf("section SameSevenFrameAttachmentAudit"));
 check("audit_namespaces:full_current_section",currentSection.slice(0,currentSection.indexOf("\nexample")).includes("open Direct196Nongrowth.TwoEntryActualTenSeventeenTwoSevenStepFrame"));
 check("source_add_inverse:whole_bytes",inverse.source_operation.before===null&&inverse.source_operation.after===source.body&&eq(inverse.source_operation.identity,source.identity)&&eq(inverse.source_inverse.identity,source.identity)&&inverse.source_inverse.restores===null);
 const newEnd=find("retain_same_two_seven_frame"),oldEnd=old("retain_same_two_accepted_ports");
 check("Original9:literal_binders",newEnd.binders===oldEnd.binders&&newEnd.binders===api.original_nine.binders_literal);
 check("Original9:ordered_args",eq(newEnd.args,["t","P","d","p","g","ht","old","fourth","start"])&&eq(newEnd.args,oldEnd.args));
 check("Original9:no_added_input",api.original_nine.additional_caller_inputs===0);
 check("Original9:one_parent_call",(P.mask(newEnd.body).match(/\bretain_same_two_accepted_ports\b/g)||[]).length===1);
 check("Original9:exact_parent_arguments",newEnd.body.includes("retain_same_two_accepted_ports t P d p g ht old fourth start"));
 for(const b of inverse.parent_body_preservation){
  const before=old(b.old.name),after=find(b.selected.name);
  check("parent_body:old_literal:"+before.name,before.body===b.old.body);
  check("parent_body:new_literal:"+after.name,after.body===b.selected.body);
  let expected=b.prepend+before.body;
  if(b.terminal_edit)expected=change(expected,b.terminal_edit.before,b.terminal_edit.after);
  if(b.append)expected+=b.append;
  check("parent_body:whole_forward:"+after.name,expected===after.body);
  let back=after.body;
  if(b.append){if(!back.endsWith(b.append))throw Error("append");back=back.slice(0,-b.append.length);}
  if(b.terminal_edit)back=change(back,b.terminal_edit.after,b.terminal_edit.before);
  if(!back.startsWith(b.prepend))throw Error("prepend");back=back.slice(b.prepend.length);
  check("parent_body:whole_inverse:"+after.name,back===before.body);
 }
 const point=find("enrich_same_two_seven_frame"),helper=find("enrich_same_accepted_frame");
 const np=pattern(point),ng=pattern(newEnd),op=pattern(old("enrich_same_two_accepted_ports")),og=pattern(oldEnd);
 check("same_point:destructure_once",(P.mask(point.body).match(/\brcases history with\b/g)||[]).length===1);
 check("same_point:all_original_fields_order",eq(np,["oldAccepted",...op,"acceptedTwo"]));
 check("same_point:constructor_order",eq(returned(point),["retained",...np.slice(0,-1),"extended"]));
 check("same_global:destructure_once",(P.mask(newEnd.body).match(/\brcases selected with\b/g)||[]).length===1);
 check("same_global:all_original_fields_order",eq(ng,["oldAcceptedResult",...og,"twoAccepted"]));
 check("same_global:constructor_order",eq(returned(newEnd),["parent",...ng,"enrich"]));
 check("same_global:existing_w_application",norm(newEnd.body).includes("enrich_same_two_seven_frame t W P w d p g (twoAccepted q10)"));
 check("same_point:guard_retained",point.body.includes("have extended (q17 : columnSum w W 4 = 17) (u2 : columnSum u U 5 = 2)"));
 check("same_point:original_guard_used",point.body.includes("have original := acceptedTwo q17 u2"));
 check("same_point:whole_old_two_result_first",norm(point.body).includes("exact ⟨original.1,original.2,by omega, enrich_same_accepted_frame (t - 9) L a original.2⟩"));
 check("same_point:age_from_retained_field",old("TenTwoAcceptedPortsAt").body.includes("101 ≤ t - 9")&&point.body.includes("99 ≤ t - 11"));
 const hpat=pattern(helper),frameVars=["e1","e2","e3","e4","e5","e6","e7","J1","J2","J3","J4","J5","J6","J7","p0","z0","r0","n0","n4","a7","b7","c7","n7"];
 check("same_BC:one_destructure",eq(hpat,["wide","B","C","beforeB","beforeC","ports"])&&(P.mask(helper.body).match(/\brcases history with\b/g)||[]).length===1);
 check("same_BC:whole_history_and_maps_retained",eq(returned(helper),["retained",...hpat,"canonicalC",...frameVars,"refined"]));
 check("same_C:canonical_projection",helper.body.includes("simpa only [Nat.sub_sub, Nat.reduceAdd] using beforeC.1"));
 check("same_C:four_prefix_projection",helper.body.includes("beforeC.2.2.2.2.2.2.1"));
 check("same_C:six_prefix_projection",helper.body.includes("ports.2.1"));
 check("same_history:one_call",(P.mask(helper.body).match(/\bactual_two_fourteen_seven_step_history\b/g)||[]).length===1);
 check("same_history:exact_clock_and_inputs",helper.body.includes("actual_two_fourteen_seven_step_history (t - 2) L C (by omega) canonicalC fourC"));
 check("same_refinement:one_call",(P.mask(helper.body).match(/\bseven_step_six_columns_refinement\b/g)||[]).length===1);
 check("same_refinement:exact_witness_arguments",norm(helper.body).includes("seven_step_six_columns_refinement (t - 2) L C "+frameVars.join(" ")+" frame sixC"));
 const hs=api.imported.find(x=>x.name==="actual_two_fourteen_seven_step_history");
 check("history_supplier:no_new_age_requirement",eq(hs.args,["t","L","d","hL","hd","hp"])&&hs.binders.includes("(hL : 4 ≤ L)")&&!hs.binders.includes("99"));
 const ports=declarations(I.owners.ports.body),step=declarations(I.owners.structure.body).find(x=>x.name==="SameNongrowingFourStep");
 check("same_C:full_existing_history",ports.find(x=>x.name==="ActualAcceptedSixHistory").body.startsWith("8 ≤ L ∧")&&ports.find(x=>x.name==="ActualAcceptedSixHistory").body.includes("SameNongrowingFourStep (t - 1) L b c L"));
 check("same_C:exact_canonical_clock",step.body.startsWith("Canonical (orbit 196 (t-1)) e K ∧ K = L ∧"));
 const stepFields=step.body.split(/\s∧\s/);
 check("same_C:seventh_field_prefix",stepFields[6].trim()==="wordPrefix (columnSum e K) 4 = s");
 check("same_C:ports_second_field",ports.find(x=>x.name==="AcceptedSixPorts").body.split(/\s∧\s/)[1].trim()==="wordPrefix c 6 = [2,14,11,17,9,11]");
 const fsub=inverse.frame_result_exact_substitution,fd=declarations(I.owners.refinement.body).find(x=>x.name==="seven_step_six_columns_refinement");
 check("frame_reuse:original_type_literal",fsub.original_type===fd.type);
 const substitutions=new Map(Object.entries(fsub.substitutions));
 const substituted=fd.type.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>substitutions.has(x)?substitutions.get(x):x);
 check("frame_reuse:whole_result_substitution",substituted===fsub.selected_type);
 check("frame_reuse:complete_tail_literal",find("AcceptedSixSevenFrameHistory").body.endsWith(fsub.selected_type));
 check("frame_reuse:all13_carry_equalities",(fsub.selected_type.match(/\bcarry\b/g)||[]).length===13);
 check("frame_reuse:all26_frame_parameters",fd.args.slice(0,-2).length===26);
 check("frame_reuse:peer_identity",rec("references/FrameSourcePeerDecision.json").identity.git_blob==="5678289c1c845e570084e571381ee4ee441a8a1d");
 check("frame_reuse:peer_scope",JSON.parse(rec("references/FrameSourcePeerDecision.json").body).verdict==="PASS_SOURCE_API_ONLY_UNCOMPILED");
 check("scope:no_branch_exclusion_in_new_result",!find("ActualTenTwoSevenFrameHistory").body.includes("False"));
 check("scope:parent_first",find("ActualTenTwoSevenFrameHistory").body.startsWith("ActualTenTwoAcceptedPortsHistory t P d p g ∧")&&find("TenTwoSevenFrameAt").body.startsWith("TenTwoAcceptedPortsAt t W P w d p g ∧")&&find("AcceptedSixSevenFrameHistory").body.startsWith("ActualAcceptedSixHistory t L a ∧"));
 return {schema:"p196-original-nine-frame-independent-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_DATA_ONLY":"FAIL",executed:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,counts:expectedCounts,source_changes:0,native:0,provider:0,host:0,ref:0};
};
