function reviewPendingHead(input,H,U){
  const checks=[],own=[],called=[],literalBindings=[];
  function check(label,ok,details){checks.push({label,pass:!!ok,...(details===undefined?{}:{details})});}
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const source=input.source,data=input.data.value,docs=input.documents;
  const byModule=Object.fromEntries(docs.map(d=>[d.module,d]));
  for(const d of [source,input.data,...docs])check("whole-pin:"+d.pin.git_blob,eq(H.pin(d.text),d.pin));
  const ns="W20ScalarT240.Terminal22Selected16PendingHeadProjectionObstruction";
  const names=["twoWitness","thirdWitness","two_witness_member","two_head_outside","third_witness_member","third_head_outside","pending_two_blanket_projection_fails","pending_third_blanket_projection_fails"];
  check("exact-eight-own-names",eq([...source.text.matchAll(/^(?:def|theorem) ([^\s:(]+)/gm)].map(m=>m[1]),names));
  for(const name of names){const a=U.apiRecord(source,name,ns+"."+name,"subject",H);own.push(a);
    check("own-type-body:"+name,a.type+a.separator+a.body===a.full);
    check("own-source-interval:"+name,H.pin(source.text.slice(a.char_start,a.char_end)).git_blob===a.full_pin.git_blob);
  }
  const specs=[
   ["PrefixTreeMembership",["PrefixTree","members"],"PrefixTreeMembership"],
   ["PrefixTreeForest",["Forest","forestMembers"],"PrefixTreeForest"],
   ["Terminal22Selected16InitialFreshTrees",["pendingTwoTree","pendingTwo1","pendingThirdTree","pendingThird1"],"Terminal22Selected16InitialFresh"],
   ["Terminal22Preimage171EarlierTree22",["oneTree22","aTree22"],"Terminal22Preimage171Earlier"],
   ["Terminal22PersistentThreeColumnFourCutTree22",["oneTree22","aTree22"],"Terminal22PersistentThreeColumnFourCut"],
   ["Terminal22PersistentTwoColumnFourCutTree22",["oneTree22","priorTree22","aTree22"],"Terminal22PersistentTwoColumnFourCut"],
   ["Terminal22TenOneFiveEighteenColumnTrees",["fTree22","rTree22"],"Terminal22TenOneFiveEighteenColumn"],
   ["Terminal22TenOneEightEighteenNextColumnTree22",["pTree22"],"Terminal22TenOneEightEighteenNextColumn"],
   ["Terminal22PersistentColumnFiveCutTree22",["nTree22"],"Terminal22PersistentColumnFiveCut"],
   ["Terminal22Selected16ResidualHeads",["residualHeads"],"Terminal22Selected16ResidualProjection"]
  ];
  for(const [short,decls,namespace]of specs){const doc=byModule["P196.W20ScalarT240."+short];
    check("called-namespace:"+short,doc.text.includes("namespace W20ScalarT240."+namespace+"\n"));
    for(const name of decls){const a=U.apiRecord(doc,name,"W20ScalarT240."+namespace+"."+name,"called-definition",H);called.push(a);
      check("called-type-body:"+a.qualified_name,a.type+a.separator+a.body===a.full);
      check("called-source-interval:"+a.qualified_name,H.pin(doc.text.slice(a.char_start,a.char_end)).git_blob===a.full_pin.git_blob);
    }
  }
  const pending=byModule["P196.W20ScalarT240.Terminal22Selected16InitialFreshTrees"];
  function treeRows(doc,name){
    const a=U.declBlock(doc.text,name),ls=[...a.body.matchAll(/\[(?:\s*\d+\s*,)*\s*\d+\s*\]/g)].map(m=>JSON.parse(m[0]));
    const residue=a.body.replace(/\[(?:\s*\d+\s*,)*\s*\d+\s*\]/g,"X").replace(/\.node|\.empty|X|[()\s]/g,"");
    check("literal-tree-grammar:"+doc.module+"."+name,residue==="");
    return{a,rows:ls};
  }
  for(const [name,rows]of Object.entries(data.pending_rows)){
    const x=treeRows(pending,name);check("pending-literal-sequence:"+name,eq(rows,x.rows));
    literalBindings.push({kind:"pending",name,source:pending.pin,declaration_pin:H.pin(x.a.full),row_count:rows.length,rows_pin:H.pin(JSON.stringify(rows))});
  }
  const earlier=[];
  for(const leaf of data.earlier_leaves){
    const doc=byModule["P196.W20ScalarT240."+leaf.module],x=treeRows(doc,leaf.name);
    check("earlier-full-leaf:"+leaf.module+"."+leaf.name,leaf.definition.trimEnd()===x.a.full);
    check("earlier-literal-sequence:"+leaf.module+"."+leaf.name,eq(leaf.rows,x.rows));
    check("earlier-leaf-source:"+leaf.module+"."+leaf.name,eq(leaf.source,doc.pin));
    earlier.push(...x.rows);
    literalBindings.push({kind:"earlier",module:doc.module,name:leaf.name,source:doc.pin,declaration_pin:H.pin(x.a.full),row_count:x.rows.length,rows_pin:H.pin(JSON.stringify(x.rows))});
  }
  const d2=U.declBlock(pending.text,"pendingTwoTree").full,d3=U.declBlock(pending.text,"pendingThirdTree").full;
  check("pending-two-code1",/^\s*\| 1 => pendingTwo1$/m.test(d2));
  check("pending-third-code1",/^\s*\| 1 => pendingThird1$/m.test(d3));
  const residualDoc=byModule["P196.W20ScalarT240.Terminal22Selected16ResidualHeads"];
  const residual=JSON.parse(U.declBlock(residualDoc.text,"residualHeads").body.trim());
  check("six-heads-full-definition",eq(residual,data.residual_heads)&&residual.length===6);
  check("earlier-unique-count",new Set(earlier.map(JSON.stringify)).size===270);
  check("all-earlier-head-depths",earlier.every(q=>q.length===13));
  check("all-six-head-depths",residual.every(q=>q.length===13));
  const witnessResults=[];
  for(const [kind,name,treeName,expectLen]of [["two","twoWitness","pendingTwo1",14],["three","thirdWitness","pendingThird1",15]]){
    const w=JSON.parse(U.declBlock(source.text,name).body.trim()),head=w.slice(0,13);
    const saved=data.counterexamples[kind],rows=data.pending_rows[treeName],idx=rows.findIndex(q=>eq(q,w));
    check(kind+"-exact-saved-witness",eq(w,saved)&&w.length===expectLen);
    check(kind+"-exact-code1-membership",idx>=0);
    const inEarlier=earlier.some(q=>eq(q,head)),inResidual=residual.some(q=>eq(q,head));
    check(kind+"-outside-earlier",!inEarlier);check(kind+"-outside-six-heads",!inResidual);
    witnessResults.push({kind,witness:w,code:1,pending_row_index:idx,head13:head,earlier_member:inEarlier,residual_member:inResidual});
  }
  check("source-data-subject-pin",eq(data.lean,source.pin));
  check("source-data-code",data.counterexamples.code===1);
  check("recorded-pending-row-count",Object.values(data.pending_rows).reduce((n,a)=>n+a.length,0)===2722);
  const printed=[...source.text.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
  check("six-exact-prints",eq(printed,names.slice(2)));
  check("four-kernel-terms",(source.text.match(/decide \+kernel/g)||[]).length===4);
  check("two-universal-negation-proofs",U.declBlock(source.text,"pending_two_blanket_projection_fails").body.trim()==="by\n  intro h\n  exact two_head_outside (h twoWitness two_witness_member)"&&U.declBlock(source.text,"pending_third_blanket_projection_fails").body.trim()==="by\n  intro h\n  exact third_head_outside (h thirdWitness third_witness_member)");
  check("no-admitted-proof",!/\b(?:sorry|admit|native_decide)\b/.test(source.text));
  check("no-caps-premise-or-existence-claim",!/\bcapsB\b|\bhighCarry\b|\brows\b|\bwidth\b/.test(own.map(a=>a.type).join("\n")));
  check("namespace-source-closed",source.text.endsWith("end "+ns+"\n"));
  const chainDefs=[
   ["Terminal22Preimage171EarlierTree22","oneTree22","def oneTree22 : Forest :=\n  .join Terminal22PersistentThreeColumnFourCut.oneTree22 (.leaf aTree22)"],
   ["Terminal22PersistentThreeColumnFourCutTree22","oneTree22","def oneTree22 : Forest := .join Terminal22PersistentTwoColumnFourCut.oneTree22 (.leaf aTree22)"],
   ["Terminal22PersistentTwoColumnFourCutTree22","oneTree22","def oneTree22 : Forest := .join priorTree22 (.leaf aTree22)"],
   ["Terminal22PersistentTwoColumnFourCutTree22","priorTree22","def priorTree22 : Forest := Terminal22TenOneFiveEighteenColumn.fTree22"],
   ["Terminal22TenOneFiveEighteenColumnTrees","fTree22","def fTree22 : Forest := .join (.join (.leaf Terminal22TenOneEightEighteenNextColumn.pTree22) (.leaf Terminal22PersistentColumnFiveCut.nTree22)) (.leaf rTree22)"]
  ];
  for(const[short,name,full]of chainDefs)check("complete-earlier-join:"+short+"."+name,U.declBlock(byModule["P196.W20ScalarT240."+short].text,name).full===full);
  const importPaths=input.import_paths;
  for(const path of importPaths)for(let i=0;i+1<path.length;i++)check("import-edge:"+path[i]+"->"+path[i+1],byModule[path[i]].text.split("\n").includes("import "+path[i+1]));
  return{schema:"p196-pending-head-independent-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"BLOCKED",counts:{checks:checks.length,own:own.length,called:called.length,prints:printed.length,witnesses:2,pending_source_literals:2722,earlier_literal_heads:270,residual_heads:6},subject:source.pin,data:input.data.pin,checks,own,called,literal_bindings:literalBindings,witnesses:witnessResults,import_paths:importPaths,aggregate_inspection:{retained_author_observation:data.observed,independently_repeated_all_2722_membership_projection:false,reason:"Only the two named Lean witnesses receive membership/nonmembership checks; all pending literals are bound byte-for-byte to their saved definitions."},qualification:{native:"NOT_INVOKED",actual_cap_witness:false,actual_exclusion:false,all_2722_formal_theorem:false,transition_evaluations:0,classifier_evaluations:0,old_phase25_projection_replayed:false}};
}