function expandAndCompare(input,contracts,hash,newClause,newExpandedClause){
  const checks=[],built={};
  const add=(name,pass,detail)=>checks.push({name,pass,detail});
  const ws=s=>s.replace(/\s+/g," ").trim();
  function def(s,name){const m=new RegExp("^def "+name+"\\b","m").exec(s);if(!m)throw Error("missing def "+name);const start=m.index+m[0].length,sep=s.indexOf(": Prop :=",start);if(sep<0)throw Error("missing Prop delimiter "+name);const bodyStart=sep+9;let end=s.indexOf("\n\n",bodyStart);if(end<0)end=s.length;const header=s.slice(start,sep).trim(),body=s.slice(bodyStart,end).trim();return {name,header,body,lambda:"(fun "+header+" =>\n"+body+")"};}
  const s=input.sources,p=input.suppliers;
  const rows=def(s.Scalar,"SevenFourteenEighthRows"),ports=def(s.Physical,"SevenFourteenEighthPorts");
  const prior=def(p.parent_physical,"NineSevenTwelveSuccessorPorts"),priorRows=def(p.parent_scalar,"SevenTwelveSuccessorRows");
  const history=def(p.history,"AncestorHistory"),qContract=def(p.history,"OneSixFourContract"),sContract=def(p.history,"TenFourteenNineContract");
  built.definitions={rows,ports,prior,priorRows,history,qContract,sContract};
  const priorArgs="(q 7) (s 7) (carry q (K - 7)) (carry s (J - 8))";
  const oldExpandedBody=prior.body.replace("SevenTwelveSuccessorRows "+priorArgs,"("+priorRows.lambda+" "+priorArgs+")");
  const oldLambda="(fun "+prior.header+" =>\n"+oldExpandedBody+")";
  const oldFull="("+oldLambda+" b s q u H J K L)";
  const newFull="("+ports.lambda+" b s q u H J K)";
  const historyBody=history.body.replace("OneSixFourContract q K",qContract.lambda+" q K").replace("TenFourteenNineContract s J",sContract.lambda+" s J");
  const historyFull="(fun "+history.header+" =>\n"+historyBody+") s q u J K L";
  const expectedPhysicalHeader=contracts.physical[0].header.replace("AncestorHistory s q u J K L",historyFull).replace("NineSevenTwelveSuccessorPorts b s q u H J K L",oldFull);
  const expectedPhysicalResult=contracts.physical[0].result.replace("NineSevenTwelveSuccessorPorts b s q u H J K L",oldFull).replace("SevenFourteenEighthPorts b s q u H J K",newFull);
  const expectedRows="("+rows.lambda+" s q u k e)";
  add("scalar.complete_expanded_rows",ws(contracts.scalarAudit[1].result)===ws(expectedRows),{definition:hash(rows.body)});
  add("physical.complete_expanded17_header",ws(contracts.physicalAudit[1].header)===ws(expectedPhysicalHeader),{expected_chars:expectedPhysicalHeader.length,actual_chars:contracts.physicalAudit[1].header.length});
  add("physical.complete_expanded_result",ws(contracts.physicalAudit[1].result)===ws(expectedPhysicalResult),{expected_chars:expectedPhysicalResult.length,actual_chars:contracts.physicalAudit[1].result.length});
  const namedCall=/SevenFourteenEighthPorts\s+\(columnSum b H\) \(columnSum e J\) \(columnSum a K\) \(columnSum p L\) H J K/;
  const expectedActualClause=newClause.replace(namedCall,"("+ports.lambda+" (columnSum b H) (columnSum e J) (columnSum a K) (columnSum p L) H J K)");
  add("actual.complete_expanded_new_clause",ws(newExpandedClause)===ws(expectedActualClause),{expected_chars:expectedActualClause.length,actual_chars:newExpandedClause.length});
  const expectedCalls=[
    ["ScalarAudit","fourteen_eighth_rows s q u k e t hs hq hk he ht hu hSReverse hQReverse hSQ hQU",2],
    ["ScalarAudit","eight_emits_eighteen_nine_seed a p z r ha hp hz hr hReverse hEmit",1],
    ["PhysicalAudit","physical_seven_fourteen_eighth_ports b s q u H J K L hb hs hq hu hJH hHistory hcB hBS hPorts",2],
    ["ActualAudit","actual196000_terminal100_nine_seven_fourteen_eighth T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2",2]
  ];
  for(const [key,call,count] of expectedCalls){const got=s[key].split("exact "+call).length-1;add("audit.applied."+call.split(" ")[0],got===count,{expected:count,actual:got});}
  const endpoints=contracts.scalar.map(x=>x.name).concat(contracts.physical.map(x=>x.name),contracts.actual.map(x=>x.name));
  add("audit.all_axiom_commands",endpoints.every(name=>Object.values(s).some(t=>t.includes("#print axioms "+name))),endpoints);
  add("actual.public_has_no_added_global_premise",!contracts.actual[0].header.includes("hpal")&&!contracts.actual[0].header.includes("hD3")&&!contracts.actual[0].header.includes("hD4"),null);
  built.oldExpandedBody=oldExpandedBody;built.expectedPhysicalHeader=expectedPhysicalHeader;built.expectedPhysicalResult=expectedPhysicalResult;built.expectedActualClause=expectedActualClause;
  return {checks,built};
}
