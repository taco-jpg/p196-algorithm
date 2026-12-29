function focusTenZeroNineThirdCopy436(inputWrapper,correctionWrapper) {
 const I=JSON.parse(inputWrapper.body),A=JSON.parse(I.author_input.body),P=Object.fromEntries(A.bodies.map(w=>[w.record.computed_git_blob,w])),C=JSON.parse(correctionWrapper.body);
 const source=P["adda35fd0bf8c807a19bd9816bad661dc184857f"].body,donor=P["a84482c676a766243dc33c533b774f435ab010f4"].body;
 const F=P["8a865176625283648a8a20dd2411ed77670eb0a2"].body,PP=P["bddb63494cb05566e4013ecc37bb0ad00c35c7d6"].body;
 const parse=Function(I.supplements.parser.body+";return parseDH16Declaration;")(),norm=s=>s.replace(/\s+/g," ").trim(),need=(v,m)=>{if(!v)throw Error(m)};
 try{
  const a=parse(source,"canonical_next_map").declaration,b=parse(donor,"canonical_next_map").declaration;
  need(a===C.finding.selected_declaration&&b===C.finding.donor_declaration,"exact recorded layout operands");
  need(norm(a)===norm(b),"canonical token-literal copy");
  for(const n of ["one_step_clock","bit_one"])need(parse(source,n).declaration===parse(donor,n).declaration,"remaining literal copy "+n);
  need(JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]),"sole source import");
  need(PP.includes("import P196.Foundations.LychrelDigitSums"),"canonical Foundation provider");
  need(norm(F).includes("theorem column_equation (q : Nat → Nat) (i : Nat) : output q i + 10 * carry q (i + 1) = q i + carry q i"),"exact ordinary column equation");
  need(norm(F).includes("theorem output_bounded (q : Nat → Nat) (i : Nat) : output q i ≤ 9"),"exact ordinary output bound");
  need(source.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization"),"required namespaces");
  return {schema:"p196-ten-zero-nine-third-independent436-focused-v1",status:"PASS",total:1,passed:1,failed:0,corrected_group:"five literal adapters and direct Foundation APIs",base_input:inputWrapper.record,correction:correctionWrapper.record,scope:"failed canonical layout assertion plus original previously unexecuted group3 remainder",copy_qualification:"four byte-literal; one whitespace-only canonical_next_map",whole_checker_replayed:false,previous_two_copy_checks_replayed:false,scalar_execution:0,native:0};
 }catch(e){return {schema:"p196-ten-zero-nine-third-independent436-focused-v1",status:"FAIL",total:1,passed:0,failed:1,error:String(e.message||e),base_input:inputWrapper.record,correction:correctionWrapper.record,whole_checker_replayed:false,native:0};}
}
