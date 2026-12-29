function generate237Audit(source,U,S,R) {
 const pub=U.decls(source).filter(d=>d.kind==="theorem"&&!d.private);
 let out="import OneEightLow111ThirteenCompleteSuccessor\n\nnamespace P196.Research.OneEightLow111ThirteenCompleteSuccessorAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.OneEightLow111ThirteenCompleteSuccessor\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 2048\nset_option maxHeartbeats 8000000\n\n";
 for(const d of pub){const h=S.binders(d.header);out+="theorem literal_"+d.name+"\n"+h.groups.map(g=>"    "+g.delimiter+g.names.join(" ")+" : "+R(S.expanded(g.type).ast)+(g.delimiter==="("?")":g.delimiter==="{"?"}":"]")).join("\n")+" :\n    "+R(S.expanded(h.result).ast)+" := by\n  exact "+d.name+" "+h.args.join(" ")+"\n\n";}
 for(const d of pub)out+="#check literal_"+d.name+"\n#print axioms literal_"+d.name+"\n";
 return out+"\nend P196.Research.OneEightLow111ThirteenCompleteSuccessorAudit\n";
}
