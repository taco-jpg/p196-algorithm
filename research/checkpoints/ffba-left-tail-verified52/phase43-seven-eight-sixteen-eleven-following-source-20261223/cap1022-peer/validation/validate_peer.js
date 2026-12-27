function reviewA9aee(f,bank,contracts,standards,supplement,H,T,authorPin){
 const rows=[];function ck(name,pass,detail){rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
 const src=f["RootEightPhaseFortyThreeSevenEightSixteenElevenFollowing.lean"],pin=JSON.parse(f["source_identity.json"]),core=JSON.parse(f["authority/core655.json"]),manifest=JSON.parse(f["MANIFEST.json"]),binding=JSON.parse(f["BYTE_BINDING.json"]);
 ck("author_map.identity",authorPin.bytes===1918839&&authorPin.sha256==="815417ff66ec740557e508cce0253fc041a5a625ebb24f50a35b21d59b02d2f0"&&authorPin.git_blob==="d998b745635d4a3bac021881b3fa6bea4ace4757");
 ck("author_files54",Object.keys(f).length===54);
 for(const [label,rs] of [["manifest",manifest.files],["binding",binding.files]]){
  ck(label+".count",rs.length===(label==="manifest"?52:53));
  for(const r of rs){
   ck(label+".path."+r.path,typeof f[r.path]==="string");
   const id=H.id(f[r.path]);for(const k of ["bytes","sha256","git_blob"])ck(label+"."+k+"."+r.path,id[k]===(r[k]??r[k+"_computed"]));
  }
 }
 for(const k of ["bytes","sha256","git_blob"])ck("source."+k,H.id(src)[k]===pin[k]);
 ck("source.actual_git",pin.actual_git===H.id(src).git_blob);
 const decls=JSON.parse(f["complete_new_declarations.json"]),theorems=decls.filter(x=>x.kind==="theorem");
 ck("source15bodies",theorems.length===15);ck("source9private",theorems.filter(x=>x.private).length===9);
 ck("source5definitions",decls.filter(x=>x.kind!=="theorem").length===5);
 const scans=[...src.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z0-9_]+)\b/gm)];
 ck("declaration_independent_names",JSON.stringify(scans.map(x=>x[3]))===JSON.stringify(decls.map(x=>x.name)));
 for(const d of decls){
  const got=T.decl(src,d.name);ck("declaration.complete."+d.name,got.full===d.complete);
  ck("declaration.header."+d.name,got.header===d.header);
  ck("declaration.position."+d.name,src.slice(d.start,d.end)===d.complete);
 }
 ck("source_no_holes_axioms_native",!/\b(sorry|admit|native_decide|by_contra)\b|^axiom\s/m.test(src));
 ck("source_options_literal",src.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000"));
 ck("source_sole_import",src.match(/^import .+$/gm)?.join("")==="import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenTenSeventeen");
 const ns="UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenElevenFollowing";
 const audits=[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);ck("audits6",audits.length===6);
 for(const a of audits){const name=a.slice(ns.length+1);ck("audit_namespace."+name,a.startsWith(ns+"."));ck("audit_public_unique."+name,theorems.filter(x=>x.name===name&&!x.private).length===1);}
 ck("project22",contracts.length===22);ck("project_sources20",Object.keys(bank).length===20);
 for(const c of contracts){
  const s=bank[c.module],id=H.id(s.text),d=T.decl(s.text,c.name);ck("api.full."+c.name,c.complete_declaration===d.full);
  ck("api.module."+c.name,s.module===c.module);
  for(const k of ["bytes","sha256","git_blob"])ck("api.source."+k+"."+c.name,id[k]===c.source_pin[k]);
 }
 let accepted=0;
 for(const [module,s] of Object.entries(bank)){
  const id=H.id(s.text),sp=s.current_source_pin||s;
  for(const k of ["bytes","sha256","git_blob"])ck("supplier."+k+"."+module,id[k]===(sp[k]??sp[k+"_computed"]));
  const a=s.current_authority||s.authority,tuple=core.pairs.find(x=>x.module===module&&x.source_sha256===id.sha256);
  ck("supplier.status."+module,!!tuple===a.status.startsWith("ACCEPTED"));
  if(tuple){accepted++;ck("supplier.current_tuple."+module,JSON.stringify(tuple)===JSON.stringify(a.tuple));}
 }
 ck("supplier_accepted14",accepted===14);
 ck("core655",core.accepted_count===655&&H.id(f["authority/core655.json"]).sha256==="fb12b2426194e3acd582ffbdf53dde524badb3cda09d8e21db46153ae7318e90");
 ck("acceptance_exact",H.id(f["authority/original639_ROOT_INTAKE.json"]).sha256==="869f4c6106b8a369aa8ee2adf8cf82eb98db461287685553ddc5fcd87258a38e");
 ck("standard31",standards.length===31);
 for(const s of [...standards,...supplement]){
  const full=f[s.full_source_path],got=H.id(s.complete_segment);
  ck("standard.member."+s.name,typeof full==="string"&&full.includes(s.complete_segment));
  ck("standard.substantive."+s.name,/\b(theorem|def|instance|inductive|structure|builtin_dsimproc)\b/.test(s.complete_segment));
  for(const k of ["bytes","sha256","git_blob"])ck("standard."+k+"."+s.name,got[k]===(s.segment_pin[k]??s.segment_pin[k+"_computed"]));
  ck("standard.full_source."+s.name,H.id(full).sha256===s.full_source_pin.sha256);
 }
 const alias=JSON.parse(f["private_aliases.json"])[0],owner=bank["P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters"],target=bank[alias.target_module];
 ck("alias_sole",JSON.parse(f["private_aliases.json"]).length===1);
 ck("alias.definition",owner.text.includes(alias.complete_macro));ck("alias.target_complete",T.decl(target.text,"reverse_digits_cons").full===alias.target_complete_declaration);
 ck("alias.private",alias.target_complete_declaration.startsWith("private theorem"));
 ck("alias.source",H.id(target.text).sha256===alias.target_source.sha256);
 ck("alias.pure",alias.complete_macro.includes("pure (Lean.mkIdent (Lean.mkPrivateNameCore"));
 ck("alias.module",alias.complete_macro.includes("`"+alias.target_module));ck("alias.target",alias.complete_macro.includes("`"+alias.target_user_name));ck("alias.used",src.includes("phase39_prefix_reverse_digits"));
 const generated=JSON.parse(f["generated_interfaces.json"])[0];
 ck("generated_List_basis",f["standard/Init/Prelude.lean"].includes(generated.full_inductive_declaration));
 ck("generated_List_exact_source",H.id(f["standard/Init/Prelude.lean"]).sha256===generated.full_source_pin.sha256);
 for(const p of JSON.parse(f["physical_parent_preservation.json"])){
  const c=contracts.find(x=>x.name===p.oldName),old=T.decl(bank[c.module].text,p.oldName),now=T.decl(src,p.newName);
  ck("parent.old_header."+p.oldName,old.header===p.old_header);ck("parent.new_header."+p.newName,now.header===p.current_header);
  ck("parent.args."+p.newName,T.parameters(old)===T.parameters(now));
  ck("parent.result."+p.newName,T.result(old)===p.parent_result_exact.trim());
  ck("parent.metadata_exact_old."+p.newName,old.header.includes(p.parent_result_exact));
  ck("parent.metadata_exact_new."+p.newName,now.header.includes(p.parent_result_exact));
  ck("parent.first_conjunct."+p.newName,T.strip(T.project(T.result(now),[1]))===T.strip(T.result(old)));
  ck("parent.literal_embedded."+p.newName,now.header.includes(T.result(old)));
  ck("parent.value_kept."+p.newName,now.full.includes("refine ⟨hKeep,?_⟩"));
 }
 const oldNames=["returning_phase43_seven_eight_sixteen_ten_ne_seventeen","returning_phase12_two_second9_seven_eight_sixteen_ten_ne_seventeen"];
 const projectionEvidence=[];
 for(let i=0;i<2;i++){
  const c=contracts.find(x=>x.name===oldNames[i]),keep=T.result(T.decl(bank[c.module].text,c.name)),base=T.project(keep,[1]);
  const pre=i===0?"returning_phase43_seven_seven_earlier":"returning_phase12_two_second9_seven_seven_earlier";
  const earlyContract=contracts.find(x=>x.name===pre),early=T.result(T.decl(bank[earlyContract.module].text,pre));
  const paths=[
   ["hBase.2.1.1.2.1",T.project(base,[2,1,1,2,1]),"SevenPhase40Trace Q"],
   ["hBase.2.2.2 h11 hc1 ht16 ho13",T.apply(T.project(base,[2,2,2]),4),"SixteenThirteenPhase38Trace Q"],
   ["(hBase.1.2 h11 hc1 ht16).2.2",T.project(T.apply(T.project(base,[1,2]),3),[2,2]),"SixteenPhase44Trace Q"],
   [i===0?"hEarly.1.1.2.1":"hEarly.1.1.2.2.1",T.project(early,i===0?[1,1,2,1]:[1,1,2,2,1]),"SevenPhase42LowerTrace Q"],
   ["hEarly.2",T.project(early,[2]),"SevenSevenEarlierTrace Q"]
  ];
  for(const [path,actual,expected] of paths){ck("typed."+i+"."+path,actual===expected);projectionEvidence.push({caller:i===0?"phase43":"phase12",path,actual,expected});}
 }
 const layouts=JSON.parse(f["record_layouts.json"]);
 for(const l of layouts){
  const d=T.decl(src,l.name);ck("layout.complete."+l.name,d.full===l.complete_definition);
  const fs=T.fields(T.rhs(d));if(l.prefix_fields){ck("layout.prefix."+l.name,JSON.stringify(fs.slice(0,-1))===JSON.stringify(l.prefix_fields));const ex=T.ex(fs.at(-1));ck("layout.binders."+l.name,ex.binders===l.existential.binders);ck("layout.fields."+l.name,JSON.stringify(ex.fields)===JSON.stringify(l.existential.fields));}
 }
 const efs=T.fields(T.rhs(T.decl(src,"ElevenFollowingSources")));ck("layout.raw_prefix13",efs.length===14);
 ck("layout.raw_exist18",T.ex(efs.at(-1)).fields.length===18);
 const ts=T.fields(T.rhs(T.decl(src,"SixteenElevenFollowingTrace")));ck("layout.trace_prefix5",ts.length===6);ck("layout.trace_exist14",T.ex(ts.at(-1)).fields.length===14);
 const scopedFacts=T.decl(src,"sixteen_eleven_following_facts").header;
 ck("facts_Q41_four_tails",scopedFacts.includes("exitCarry (Q 41).tail.tail.tail.tail.reverse 1=1")&&!scopedFacts.includes("exitCarry (Q 41).tail.tail.tail.tail.tail.reverse 1=1"));
 const oldDraft=f["history/five_tail_projection_draft_e9b.lean.txt"],newDraft=oldDraft.replace("exitCarry (Q 41).tail.tail.tail.tail.tail.reverse 1=1","exitCarry (Q 41).tail.tail.tail.tail.reverse 1=1");
 ck("history_exact_single_tail_correction",newDraft===src&&oldDraft!==src);
 const markers=["change [8]=R++[10] at hh","have hNshape : N=[17] := hNword","change (10:Nat)=11 at hh","digits F (d/10)++[4+exitCarry F (d/10)]","((3+exitCarry Y.reverse 0)::(digits Y.reverse 0).reverse)","have hLsame : LE=L42","have hMsame : ME=M44","have hYword : Y=aligned X 1 1","B=aligned K 1 0","elevenFollowingPhase40 d F=X++[10]","elevenFollowingPhase42 Y=K++[4]"];
 for(const m of markers)ck("same_word_marker."+m,src.includes(m));
 const ad=JSON.parse(f["adopted_reports/index.json"]);
 for(const r of ad){const id=H.id(f[r.path]);for(const k of ["bytes","sha256","git_blob"])ck("adopted."+k+"."+r.path,id[k]===r[k]);}
 ck("adopted871_subject",JSON.parse(f["adopted_reports/Env871_review.json"]).subject.sha256===bank["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenTenSeventeen"].sha256);
 ck("adopted518_subject",JSON.parse(f["adopted_reports/Env518_review.json"]).subject.sha256===bank["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenEarlierPreimages"].sha256);
 return {schema:"p196-a9aee-cap-independent-validation/v1",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,typed_projection_evidence:projectionEvidence,execution:{author_validator:0,scalar_enumeration:0,compiler:0,kernel:0,provider:0,original_endpoint:0,executor:0},method:"Independent exact source, data, complete interface, identity and typed preservation checks supporting a separate full manual fifteen-body mathematics review."};
}
