function validate(input,H,D) {
  const checks=[];
  const ck=(name,pass)=>checks.push({name,pass:!!pass});
  const s=input.source, p=input.pin, inspection=H.inspectLeanSource(s);
  ck("exact current source pin",H.sha256(s)===p.sha256&&H.gitBlobOfText(s,H.utf8)===p.git_blob&&H.utf8(s).length===p.bytes);
  ck("one exact project import",JSON.stringify(inspection.imports)===JSON.stringify(input.imports));
  ck("eight distinct complete public audits",inspection.audits.length===8&&new Set(inspection.audits).size===8&&inspection.audits.every(x=>inspection.declarations[x]));
  ck("no proof escape or new axiom",!/(?:^|\W)(sorry|admit|axiom|native_decide|unsafe)(?:$|\W)/m.test(H.stripLeanCommentsAndStrings(s)));
  ck("no native execution command",!/#(?:eval|reduce|check)\b/.test(H.stripLeanCommentsAndStrings(s)));
  ck("finite established source limits",s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option maxRecDepth 10000")&&s.includes("set_option Elab.async false")&&s.includes("set_option autoImplicit false"));
  for(const r of input.suppliers) {
    const full=input.bank[r.module];
    ck("full supplier "+r.module,typeof full==="string"&&H.sha256(full)===r.sha256&&H.gitBlobOfText(full,H.utf8)===r.git_blob&&H.utf8(full).length===r.bytes);
    ck("actual supplier imports "+r.module,JSON.stringify(H.inspectLeanSource(full).imports)===JSON.stringify(r.imports));
    if(r.status==="EXACT_CURRENT620_ACCEPTED_TUPLE") {
      const old=input.core.pairs[r.accepted_ordinal-1];
      ck("exact accepted620 tuple "+r.module,old&&old.module===r.module&&old.source_sha256===r.sha256&&old.object_sha256===r.object_sha256&&JSON.stringify(old.imports)===JSON.stringify(r.imports));
    }
  }
  for(const c of input.contracts) ck("complete project contract "+c.name,D(input.bank[c.module],c.name)===c.text&&H.sha256(c.text)===c.sha256&&H.utf8(c.text).length===c.bytes);
  for(const c of input.standard) {
    const full=input.standardSources[c.module];
    ck("exact standard defining source "+c.module+"."+c.name,typeof full==="string"&&H.sha256(full)===c.source_sha256&&H.gitBlobOfText(full,H.utf8)===c.source_git_blob);
    ck("literal standard declaration "+c.module+"."+c.name,full.includes(c.text)&&H.sha256(c.text)===c.sha256);
  }
  for(const b of input.bodies) {
    ck("complete header "+b.name,D(s,b.name)===b.header&&H.sha256(b.header)===b.header_sha256);
    ck("complete body "+b.name,D(s,b.name,"body")===b.body&&H.sha256(b.body)===b.body_sha256);
  }
  for(const d of input.definitions) ck("complete definition "+d.name,D(s,d.name)===d.text&&H.sha256(d.text)===d.sha256);
  ck("nine complete declarations with one private helper",Object.keys(inspection.declarations).length===9&&input.bodies.length===9&&input.bodies.filter(x=>x.private).length===1);
  const g=input.generated,pre=input.standardSources[g.module];
  ck("exact generated List constructor source",H.sha256(pre)===g.source_sha256&&H.gitBlobOfText(pre,H.utf8)===g.source_git_blob&&H.utf8(pre).length===g.source_bytes);
  ck("literal List declaration for generated injectivity",pre.includes(g.source_declaration)&&H.sha256(g.source_declaration)===g.source_declaration_sha256&&g.source_declaration.includes("| cons (head : α) (tail : List α) : List α"));
  const norm=x=>x.replace(/\s+/g,"");
  for(const pair of input.parents) {
    const newH=D(s,pair.new),oldH=D(input.bank[pair.module],pair.old);
    const ni=newH.lastIndexOf(" :\n"),oi=oldH.lastIndexOf(" :\n");
    ck("same complete original premise prefix "+pair.new,ni>=0&&oi>=0&&norm(newH.slice(newH.indexOf("\n"),ni))===norm(oldH.slice(oldH.indexOf("\n"),oi)));
    const nr=norm(newH.slice(ni+3,-2)),or=norm(oldH.slice(oi+3,-2));
    ck("entire accepted620 parent first conjunct "+pair.new,nr==="("+or+")∧(Q49).headD0=7");
  }
  const raw=D(s,"fifteen_following_tail_reverse_zero","body");
  ck("whole terminal16 residual consumed",D(s,"fifteen_following_tail_reverse_zero").includes("(hmap : sevenFollowingResidual (15::S) 0=W++[16])"));
  ck("nonempty actual W tail derived from whole length",raw.includes("W.length=S.length+1")&&raw.includes("T.length=S.length")&&raw.includes("have hTne : T≠[]")&&raw.includes("congrArg List.length hmap"));
  ck("actual W-tail head equation retained",raw.includes("(s+1)%10+(15+exitCarry S.reverse 0)%10=t"));
  ck("actual tail reverse1 outlet uses same suffix",raw.includes("exitCarry U.reverse 1")&&raw.includes("exitCarry T.reverse 1=0")&&raw.includes("simpa only [hWword,List.tail_cons] using hTzero"));
  const bounds=D(s,"earlier_word_bounds","body");
  ck("same physical words determine all bounds",bounds.includes("hQ43.symm.trans h43")&&bounds.includes("hQ45.symm.trans h45")&&bounds.includes("have hL1same : L1=L")&&bounds.includes("have hM1same : M1=M"));
  const ex=D(s,"seven_five_zero_carry_impossible","body");
  ck("zero-carry actual third7 selects earlier row",ex.includes("hZero.2.2.1")&&ex.includes("rcases hRows with h7 | h8"));
  ck("same literal actual R used for three following rows",ex.includes("hZero.2.2.2")&&ex.includes("h43,hLword,List.tail_cons,List.headD_cons")&&ex.includes("hRhead.trans hk9")&&ex.includes("hRhead.trans hk10"));
  ck("actual M15 prefix transported through complete residual",ex.includes("have hMword : M=15::S")&&ex.includes("simpa only [hMword] using h44"));
  ck("contradictory outlets concern identical W tail",ex.includes("exitCarry W.tail.reverse 1=1")&&ex.includes("fifteen_following_tail_reverse_zero S W hS hBounds.2.2")&&ex.includes("have hone := hSelected.2.2"));
  ck("no complete K7 or original196 realization claim",!input.bodies.some(x=>/First228|196|K7.*False/.test(x.header)));
  return {schema:"ffba-seven-five-exclusion-author-validation/v1",scope:"Source/API/text-data checks only; no Lean or proof execution.",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass)};
}
