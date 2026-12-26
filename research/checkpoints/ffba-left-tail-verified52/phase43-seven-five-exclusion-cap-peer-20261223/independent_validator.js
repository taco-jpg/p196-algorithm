function validate(input,H,D) {
  const checks=[];
  const check=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
  const norm=s=>s.replace(/\s+/g," ").trim();
  const imports=s=>s.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim());
  const s=input.source;
  check("subject.sha256",H.sha256(s)===input.pin.sha256);
  check("subject.git_blob",H.gitBlobOfText(s,H.utf8)===input.pin.git_blob);
  check("subject.bytes",H.utf8(s).length===input.pin.bytes);
  check("subject.local_full_read_equal",input.localRead===s);
  check("subject.sole_direct_import",JSON.stringify(imports(s))===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenFiveZeroCarry"]));
  const declarations=[...s.matchAll(/^(private )?theorem ([^\s(]+)/gm)].map(m=>({name:m[2],private:!!m[1]}));
  check("subject.nine_bodies",declarations.length===9);
  check("subject.one_private",declarations.filter(x=>x.private).length===1);
  const audits=[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
  check("subject.eight_exact_public_audits",JSON.stringify(audits)===JSON.stringify(declarations.filter(x=>!x.private).map(x=>x.name)));
  const clean=H.stripLeanCommentsAndStrings(s);
  check("subject.no_new_axiom_or_hole",!/(^|\s)(axiom|sorry|admit|sorryAx|native_decide|unsafe)\b/m.test(clean));
  check("subject.no_new_private_alias",!/^macro\s|mkPrivateNameCore/m.test(clean));
  check("subject.fixed_options",s.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000"));
  check("authority.core620.sha256",H.sha256(input.coreText)==="4e30eb4859bb227fe9f9857423fba7a27311957cec8eda7524fc922aab5c24a5");
  check("authority.core620.count",input.core.accepted_count===620&&input.core.pairs.length===620);
  for (const b of input.suppliers) {
    const text=input.sources[b.module];
    check("supplier.sha."+b.module,H.sha256(text)===b.sha256);
    check("supplier.git."+b.module,H.gitBlobOfText(text,H.utf8)===b.git_blob);
    check("supplier.bytes."+b.module,H.utf8(text).length===b.bytes);
    check("supplier.imports."+b.module,JSON.stringify(imports(text))===JSON.stringify(b.imports));
    const tuple=input.core.pairs.find(x=>x.module===b.module);
    if(tuple){
      check("supplier.accepted_tuple."+b.module,tuple.source_sha256===b.sha256&&JSON.stringify(tuple.imports)===JSON.stringify(b.imports)&&tuple.object_sha256===b.accepted_pair.object_sha256);
      check("supplier.accepted_ordinal."+b.module,input.core.pairs.indexOf(tuple)+1===b.current620_ordinal);
    } else check("supplier.pending."+b.module,b.status==="REVIEWED_SOURCE_NATIVE_PENDING"&&b.current620_ordinal===null);
  }
  for (const c of input.contracts) {
    const text=D(input.sources[c.module],c.name,c.kind);
    check("contract.full_text."+c.name,text===c.text);
    check("contract.hash."+c.name,H.sha256(text)===c.sha256&&H.sha256(input.sources[c.module])===c.source_sha256);
  }
  for(const b of input.standardSources){
    const text=input.standards[b.module];
    check("standard.source."+b.module,H.sha256(text)===b.sha256&&H.gitBlobOfText(text,H.utf8)===b.git_blob&&H.utf8(text).length===b.bytes);
  }
  for(const c of input.standardContracts){
    check("standard.declaration."+c.module+"."+c.name,input.standards[c.module].includes(c.text));
    check("standard.declaration_name."+c.module+"."+c.name,new RegExp("\\b(?:theorem|abbrev|def)\\s+(?:[A-Za-z0-9_]+\\.)?"+c.name.split(".").pop()+"\\b").test(c.text));
    check("standard.hash."+c.module+"."+c.name,H.sha256(c.text)===c.sha256&&H.sha256(input.standards[c.module])===c.source_sha256);
  }
  check("generated.cons_inj.full_List",input.standards["Init.Prelude"].includes(input.listDeclaration)&&input.listDeclaration.includes("| cons (head : α) (tail : List α) : List α"));
  for(const d of input.declarations){
    check("new.header."+d.name,D(s,d.name,"header")===d.header&&H.sha256(d.header)===d.header_sha256);
    check("new.body."+d.name,D(s,d.name,"body")===d.body&&H.sha256(d.body)===d.body_sha256);
  }
  const body=n=>D(s,n,"body");
  check("raw.aligned_true_tail_inlet",body("aligned_nine_ten_small_head").includes("aligned K (r/10) 0"));
  check("raw.actual_reverse_quotient",body("aligned_nine_ten_small_head").includes("(r+exitCarry K.reverse 0)/10=1"));
  check("raw.nonempty_target_tail_from_length",body("fifteen_following_tail_reverse_zero").includes("have hTlen : T.length=S.length")&&body("fifteen_following_tail_reverse_zero").includes("have hTne : T≠[]"));
  check("raw.full_terminal16_premise",D(s,"fifteen_following_tail_reverse_zero","header").includes("sevenFollowingResidual (15::S) 0=W++[16]"));
  check("raw.actual_second_cell",body("fifteen_following_tail_reverse_zero").includes("(s+1)%10+(15+exitCarry S.reverse 0)%10=t"));
  check("raw.same_T_outlet",body("fifteen_following_tail_reverse_zero").includes("have hTzero : exitCarry T.reverse 1=0"));
  check("bounds.same_Q43_cancellation",body("earlier_word_bounds").includes("(List.cons.inj (List.cons.inj (hQ43.symm.trans h43)).2).2"));
  check("bounds.same_Q45_cancellation",body("earlier_word_bounds").includes("U0=8::W := (List.cons.inj (hQ45.symm.trans h45)).2"));
  check("bounds.same_aligned_word",body("earlier_word_bounds").includes("exact hh.trans hMdef.symm"));
  check("join.same_R_reverse",body("seven_five_zero_carry_impossible").includes("simpa only [hLword,List.tail_cons] using h7.2.1"));
  check("join.full_M_and_W",body("seven_five_zero_carry_impossible").includes("have hMword : M=15::S")&&body("seven_five_zero_carry_impossible").includes("sevenFollowingResidual (15::S) 0=W++[16]"));
  check("join.actual_triple_tail_projection",body("seven_five_zero_carry_impossible").includes("congrArg (fun X : List Nat => X.headD 0) hRword"));
  check("join.opposing_same_suffix",body("seven_five_zero_carry_impossible").includes("have hone := hSelected.2.2"));
  const lo="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenPhaseFortyTwoLower";
  for(const [newName,oldName] of [["returning_phase43_seven_phase49_seven","returning_phase43_seven_phase49_ne_two_earlier"],["returning_phase12_two_second9_seven_phase49_seven","returning_phase12_two_second9_seven_phase49_ne_two_earlier"]]){
    const old=D(input.sources[lo],oldName,"header"),cur=D(s,newName,"header");
    const split="(hk7 : (Q 43).tail.headD 0=7) :";
    const [op,oc]=old.split(split),[np,nc]=cur.split(split);
    check("preserve.premises."+newName,norm(op.replace(oldName,newName))===norm(np));
    check("preserve.full_old_result."+newName,norm(nc.replace(/:=$/,""))===norm("("+oc.replace(/:=$/,"").trim()+") ∧ (Q 49).headD 0=7"));
  }
  check("manual.nine_complete_findings",input.findings.length===9&&input.findings.every(x=>x.result==="PASS")&&JSON.stringify(input.findings.map(x=>x.theorem))===JSON.stringify(declarations.map(x=>x.name)));
  return {schema:"p196-k7-head5-exclusion-cap-independent-checks/v1",check_count:checks.length,all_pass:checks.every(x=>x.pass),failed:checks.filter(x=>!x.pass),checks,method:"V8 source, exact retained contract, accepted tuple and literal preservation checks; no compiler, proof query, enumeration, archive, object, native or Git action."};
}

