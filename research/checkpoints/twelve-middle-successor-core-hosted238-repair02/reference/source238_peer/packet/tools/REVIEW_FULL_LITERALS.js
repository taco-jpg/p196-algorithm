function review238FullLiterals(files,H,U,S) {
  const source=files["draft/OneEightLow111TwelveMiddleSuccessor.lean"];
  const audit=files["draft/OneEightLow111TwelveMiddleSuccessorAudit.lean"];
  const pubs=U.decls(source).filter(d=>d.kind==="theorem"&&!d.private);
  const lits=U.decls(audit).filter(d=>d.kind==="theorem");
  const records=[],expanded=[];
  for(let i=0;i<pubs.length;i++){
    const p=pubs[i],lit=lits[i],ph=S.binders(p.header),ah=S.binders(lit.header);
    records.push({id:p.name+"_name_and_arity",pass:lit.name==="literal_"+p.name&&ph.args.length===[18,17][i]&&JSON.stringify(ph.args)===JSON.stringify(ah.args),arity:ph.args.length});
    for(let j=0;j<ph.groups.length;j++){
      const r=S.compare(ph.groups[j].type,ah.groups[j].type);
      records.push({id:p.name+"_input_"+j,pass:r.pass,names:ph.groups[j].names});
      expanded.push({declaration:p.name,kind:"input",names:ph.groups[j].names,...r});
    }
    const r=S.compare(ph.result,ah.result);
    records.push({id:p.name+"_whole_result",pass:r.pass});
    expanded.push({declaration:p.name,kind:"whole_result",...r});
    records.push({id:p.name+"_full_exact_application",pass:U.compact(lit.body)===U.compact("by exact "+p.name+" "+ph.args.join(" "))});
  }
  return {records,expanded};
}
