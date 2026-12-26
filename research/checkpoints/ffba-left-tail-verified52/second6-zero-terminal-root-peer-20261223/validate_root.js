function validateTerminal(M,H,D,currentCore) {
  const C=[];const ck=(id,pass,details)=>C.push({id,pass:!!pass,details});
  const F=M.files,src=F["RootEightPhaseFortyThreeSevenSixZeroTerminal.lean"];
  function pin(s,r){return typeof s==="string"&&H.utf8(s).length===r.bytes&&H.sha256(s)===r.sha256&&H.gitBlobOfText(s,H.utf8)===(r.computed_git_blob||r.git_blob);}
  const bind=JSON.parse(F["LOCAL_BINDING.json"]);
  ck("exact subject",pin(src,{bytes:11915,sha256:"3cb25581879d82f086f683fe387a59a7148abdc0afabd90a889f7460f16a98fb",computed_git_blob:"76a38b890ab053db20b20a4dfaf9dce7e065a2db"}));
  ck("complete map count",Object.keys(F).length===46&&bind.files.length===45&&bind.file_count===45);
  for(const r of bind.files)ck("packet:"+r.path,pin(F[r.path],r));
  const core=JSON.parse(F["authority/core627.json"]);
  ck("accepted authority retained",core.accepted_count===627&&core.pairs.length===627&&JSON.stringify(core.pairs)===JSON.stringify(currentCore.pairs.slice(0,627)));
  const suppliers=JSON.parse(F["supplier_bindings.json"]);
  for(const r of suppliers){const s=F[r.packet_path];ck("whole supplier:"+r.module,pin(s,r)&&JSON.stringify(H.inspectLeanSource(s).imports)===JSON.stringify(r.imports));if(r.accepted_ordinal){const a=core.pairs[r.accepted_ordinal-1];ck("accepted supplier:"+r.module,a.module===r.module&&a.source_sha256===r.sha256&&JSON.stringify(a)===JSON.stringify(r.accepted_tuple));}}
  for(const r of JSON.parse(F["standard_source_bindings.json"]))ck("whole standard:"+r.path,pin(F[r.path],r));
  for(const r of JSON.parse(F["project_contracts.json"])){let q=D(F[r.full_source_packet_path],r.name,r.kind==="complete header"?"header":"full");if(r.kind==="complete header")q=q.replace(/\s*:=\s*$/,"");ck("complete project contract:"+r.name,pin(r.text,r)&&H.sha256(F[r.full_source_packet_path])===r.full_source_sha256&&q.trimEnd()===r.text.trimEnd());}
  for(const r of JSON.parse(F["standard_contracts.json"]))ck("complete standard contract:"+r.qualified_name,pin(r.text,r)&&H.sha256(F[r.full_source_packet_path])===r.full_source_sha256&&F[r.full_source_packet_path].includes(r.text));
  const scan=H.inspectLeanSource(src),clean=H.stripLeanCommentsAndStrings(src);
  ck("six complete bodies five audits",Object.keys(scan.declarations).length===6&&scan.audits.length===5);
  ck("exact imports",JSON.stringify(scan.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLeading","P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourTrailingRaw","P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingPairs","Lean.PrivateName"]));
  ck("no proof escape",!/(^|[^A-Za-z0-9_])(sorry|admit|axiom|unsafe|native_decide|run_tac|elab_rules)(?=$|[^A-Za-z0-9_])/m.test(clean));
  ck("fixed options",["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"].every(s=>src.includes("set_option "+s)));
  for(const r of JSON.parse(F["new_declarations.json"]))ck("full new declaration:"+r.name,D(src,r.name,"full")===r.complete_declaration&&D(src,r.name,"header").replace(/\s*:=\s*$/,"")===r.complete_header&&pin(r.complete_declaration,r.declaration_identity)&&pin(r.complete_header,r.header_identity));
  const def=JSON.parse(F["new_definition.json"]);ck("actual second tail definition",D(src,def.name,"full")===def.text&&def.text.includes("(Q 49).tail.tail≠G++[18,8]"));
  for(const r of JSON.parse(F["pure_aliases.json"])){const owner=r.kind==="own"?src:F["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeThreeTrailingPairs.lean"];const contract=JSON.parse(F["project_contracts.json"]).find(x=>x.module===r.target_module&&x.name===r.target_name);ck("pure accepted alias:"+r.name,pin(r.text,r)&&owner.includes(r.text)&&r.text.includes("pure (Lean.mkIdent (Lean.mkPrivateNameCore")&&r.text.includes("`"+r.target_module)&&!!contract&&core.pairs[r.accepted_ordinal-1].module===r.target_module);}
  const leading=F["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeSevenSixZeroLeading.lean"];
  const norm=s=>s.replace(/\s+/g,"");
  for(const suffix of ["phase43","phase12_two_second9"]){const p="returning_"+suffix+"_seven_six_zero_leading",c="returning_"+suffix+"_seven_six_zero_terminal";const ph=D(leading,p,"header").replace(/\s*:=\s*$/,""),ch=D(src,c,"header").replace(/\s*:=\s*$/,"");const ps=ph.lastIndexOf(" :\n"),cs=ch.lastIndexOf(" :\n");ck("whole physical parent:"+suffix,norm(ph.slice(0,ps).replace(p,c))===norm(ch.slice(0,cs))&&norm(ch.slice(cs+3))==="("+norm(ph.slice(ps+3))+")∧SevenSixZeroTerminalTraceQ"&&D(src,c,"full").includes("exact ⟨hkeep,hnew.2.2⟩"));}
  const raw=D(src,"phase48_zero_pad_no_eighteen_eight","full");
  ck("raw exact terminal4 inlets",raw.includes("(digits D 1++[2+exitCarry D 1])")&&raw.includes("(0::(digits D.reverse 0).reverse)=R++[4]"));
  ck("two actual removals",raw.includes("ffba_six_zero_terminal_remove F R a 1 0")&&raw.includes("ffba_six_zero_terminal_remove E (G++[18]) d 1 (a/10)"));
  ck("empty remainder explicitly handled",raw.includes("by_cases hEnil : E=[]")&&raw.includes("have hbad : (d+exitCarry E 1)%10=18")&&raw.includes("obtain ⟨B,b,hEshape⟩"));
  ck("bounded residue final contradiction",raw.includes("have hmod : (b+(d+a/10)/10)%10<10")&&raw.includes("terminal_eight_preceding_digit_bound a d"));
  const scalar=D(src,"terminal_eight_preceding_digit_bound","full");
  ck("both source last cells retained",scalar.includes("have halast : a=2 ∨ a=11")&&scalar.includes("have hdrows : d=6 ∨ d=15"));
  const join=D(src,"seven_six_zero_terminal_sources","full");
  ck("same D whole word join",join.includes("(List.cons.inj (List.cons.inj (h48z.symm.trans h48)).2).2")&&join.includes("by simpa only [hDsame] using hD0")&&join.includes("using hno G"));
  ck("both complete raw parents retained",join.includes("have hZeroKeep := hZero")&&join.includes("have hLeadingKeep := hLeading")&&join.includes("refine ⟨hZeroKeep,hLeadingKeep,?_⟩"));
  for(const r of JSON.parse(F["adopted_peers/registry.json"]).reports)ck("exact adopted full report:"+r.path,pin(F[r.path],r));
  return {schema:"p196-root-terminal-source-api-checks/v1",checks:C,check_count:C.length,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass),native_executions:0,accepted_replays:0};
}
