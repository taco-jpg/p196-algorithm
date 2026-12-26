function validateEightFollowing(input,H,D) {
  const C=[];function check(id,pass,details){C.push({id,pass:Boolean(pass),details});}
  const src=input.source, M=input.author, bank=input.bank;
  const pin=M.publication_binding.source;
  check("subject_sha",H.sha256(src)===pin.sha256,pin.sha256);
  check("subject_bytes",H.utf8(src).length===pin.bytes,pin.bytes);
  check("subject_git",H.gitBlobOfText(src,H.utf8)===pin.git_blob,pin.git_blob);
  for(const r of M.publication_binding.files){
    const s=M.files[r.path];
    check("author_file_sha:"+r.path,typeof s==="string"&&H.sha256(s)===r.sha256,r.sha256);
    check("author_file_git:"+r.path,H.gitBlobOfText(s,H.utf8)===r.git_blob,r.git_blob);
    check("author_file_bytes:"+r.path,H.utf8(s).length===r.bytes,r.bytes);
  }
  for(const r of input.suppliers.concat(input.standardSources)){
    const b=bank[r.sha256];
    check("full_supplier_sha:"+r.module,!!b&&H.sha256(b.content)===r.sha256,r.sha256);
    check("full_supplier_git:"+r.module,!!b&&H.gitBlobOfText(b.content,H.utf8)===r.git_blob,r.git_blob);
    check("full_supplier_bytes:"+r.module,!!b&&H.utf8(b.content).length===r.bytes,r.bytes);
  }
  for(const r of input.projects){
    const s=bank[r.source_sha256].content;
    check("project_contract_hash:"+r.name,H.sha256(r.contract)===r.contract_sha256,r.contract_sha256);
    check("project_full_source:"+r.name,s.includes(r.contract.trimEnd()),r.source_sha256);
    const actual=D(s,r.name,r.kind==="theorem"?"header":"full");
    const want=r.contract.trimEnd();
    const got=r.kind==="theorem"?actual.replace(/\s*:=\s*$/,""):actual;
    check("project_complete_contract:"+r.name,got.trimEnd()===want,{kind:r.kind});
  }
  for(const r of input.standards){
    const name=r.qualified_name||r.name;
    check("standard_contract_hash:"+name,H.sha256(r.text)===r.sha256,r.sha256);
    check("standard_full_source:"+name,bank[r.source_sha256].content.includes(r.text.trimEnd()),r.source_sha256);
  }
  for(const r of input.macros){
    const owner=r.owner_sha256===pin.sha256?src:bank[r.owner_sha256].content;
    check("pure_macro_owner:"+r.symbol,owner.includes(r.macro_text)&&r.macro_text.includes("pure (Lean.mkIdent (Lean.mkPrivateNameCore"),r.owner_sha256);
    check("pure_macro_target:"+r.symbol,r.macro_text.includes("`"+r.target_module)&&r.macro_text.includes("`"+r.target_declaration),r.target_declaration);
    check("pure_macro_contract:"+r.symbol,bank[r.target_contract.source_sha256].content.includes(r.target_contract.contract),r.target_contract.source_sha256);
  }
  const scan=H.inspectLeanSource(src),clean=H.stripLeanCommentsAndStrings(src);
  check("nine_bodies",Object.keys(scan.declarations).length===9,9);
  check("six_audits",scan.audits.length===6,scan.audits);
  check("no_admitted_execution",!/(^|[^A-Za-z0-9_])(sorry|admit|axiom|unsafe|native_decide|run_tac|elab_rules)(?=$|[^A-Za-z0-9_])/m.test(clean),null);
  check("same_exact_imports",JSON.stringify(scan.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightOpeningSources","P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixReverseZero","Lean.PrivateName"]),scan.imports);
  for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])check("option:"+opt,src.includes("set_option "+opt),opt);
  const p=input.parents;
  for(const [label,parentName,childName]of [
    ["raw","seven_eight_opening_five","seven_eight_following_head_bounds"],
    ["general","returning_phase43_seven_eight_opening_five","returning_phase43_seven_eight_following_heads"],
    ["original_cut","returning_phase12_two_second9_seven_eight_opening_five","returning_phase12_two_second9_seven_eight_following_heads"]]){
    const parent=D(bank["7a6f0396bad556127eaf699ec0b4069a4f1689e5e3386937ff34349840446b83"].content,parentName,"header").replace(/\s*:=\s*$/,"");
    const child=D(src,childName,"header").replace(/\s*:=\s*$/,"");
    check("parent_full_header:"+label,parent===p[label+"_parent"],parentName);
    check("child_full_header:"+label,child===p[label+"_child"],childName);
    const split=h=>{let dep=0;for(let i=0;i<h.length;i++){if(h[i]==="("||h[i]==="{")dep++;if(h[i]===")"||h[i]==="}")dep--;if(h[i]===":"&&dep===0)return [h.slice(0,i),h.slice(i+1).trim()];}throw Error("No header split");};
    const a=split(parent),b=split(child),norm=x=>x.replace(/\s+/g,"");
    check("literal_parent_first_conjunct:"+label,norm(b[1])===norm("("+a[1]+") ∧ SevenEightFollowingHeadFacts Q"),null);
    check("literal_original_callers:"+label,norm(b[0].replace(childName,parentName))===norm(a[0]),null);
  }
  check("terminal16_retained",D(src,"phase50_eight_nine_following_impossible","full").includes("phase50SevenResidual X 15=J++[16]"),null);
  check("terminal4_retained",D(src,"phase48_three_following_head_bound","full").includes("sevenPhase48Residual (3::D) 14=(8::R)++[4]"),null);
  check("phase50_shared_reuse",src.includes("exact phase50_nine_following_impossible 17 B J (Or.inr rfl)"),null);
  check("actual_aligned_inlet0",src.includes("let B := aligned T 0 0")&&src.includes("X=aligned (8::R) 0 0"),null);
  check("phase48_low_inlet0",src.includes("(D.headD 0)%10+(3+exitCarry D.reverse 0)%10"),null);
  check("same_R_reverse_quotient",src.includes("(R.headD 0+exitCarry R.tail.reverse 0)/10=1"),null);
  check("no_prefix_realizability_claim",!src.includes("First228")&&!src.includes("orbit 196"),null);
  return {schema:"p196-eight-following-independent-checks/v1",checks:C,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass),native:false};
}
