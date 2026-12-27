function reviewReducedCover(input, H) {
  const checks=[];
  const check=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
  const pinEqual=(text,p)=>Object.keys(p).every(k=>H.pin(text)[k]===p[k]);
  const source=input.source.text,api=input.api.value,index=input.index.value;
  const refs=new Map(input.references.map(x=>[x.pin.git_blob,x]));
  refs.set(input.source.pin.git_blob,input.source);
  for(const row of index.sources){
    const d=refs.get(row.pin.git_blob);
    check("whole source "+row.module,!!d&&pinEqual(d.text,row.pin));
    const ns=d.text.match(/^namespace ([^\s]+)$/m)?.[1];
    check("actual namespace "+row.module,ns===row.namespace,{namespace:ns});
    const imports=[...d.text.matchAll(/^import (\S+)/gm)].map(x=>x[1]);
    check("exact imports "+row.module,JSON.stringify(imports)===JSON.stringify(row.imports));
  }
  const verified=[];
  for(const [kind,records] of [["own",api.own],["called",api.called]]){
    for(const r of records){
      const d=refs.get(r.source.git_blob);
      check(kind+" source "+r.qualified_name,!!d&&pinEqual(d.text,r.source));
      const at=d.text.indexOf(r.full);
      check(kind+" whole declaration "+r.qualified_name,at>=0&&d.text.indexOf(r.full,at+1)<0);
      check(kind+" byte interval "+r.qualified_name,H.utf8(d.text.slice(0,at)).length===r.start_byte&&H.utf8(d.text.slice(0,at+r.full.length)).length===r.end_byte);
      check(kind+" full/type/body "+r.qualified_name,pinEqual(r.full,r.full_pin)&&pinEqual(r.type,r.type_pin)&&pinEqual(r.body,r.body_pin)&&r.type+r.separator+r.body===r.full);
      const ns=d.text.match(/^namespace ([^\s]+)$/m)?.[1];
      check(kind+" qualified name "+r.qualified_name,r.qualified_name===ns+"."+r.name);
      verified.push(r);
    }
  }
  const own=new Map(api.own.map(x=>[x.name,x]));
  const names=[...source.matchAll(/^(?:def|theorem) ([A-Za-z_]\w*)/gm)].map(x=>x[1]);
  const printed=[...source.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]);
  check("28 complete own declarations",names.length===28&&JSON.stringify(names)===JSON.stringify(api.own.map(x=>x.name)));
  check("46 complete called declarations",api.called.length===46);
  check("24 exact theorem prints",printed.length===24&&JSON.stringify(printed)===JSON.stringify(api.own.filter(x=>x.kind==="theorem").map(x=>x.name)));
  check("source has no holes or added axioms",!/\b(?:sorry|admit|native_decide)\b|^axiom /m.test(source));
  const expectedCodes={"0":[2,3,4,5],"1":[0,1,4,5],"2":[1,2,5,6],"3":[1,2,5,6]};
  const actualCodes={};
  const endpointComparisons=[];
  for(const old of api.called.filter(x=>/^caps_initial_fresh_\d_\d$/.test(x.name))){
    const [,i,code]=old.name.match(/^caps_initial_fresh_(\d)_(\d)$/);
    (actualCodes[i]??=[]).push(+code);
    const current=own.get("caps_initial_reduced_"+i+"_"+code);
    const binders=t=>t.slice(t.indexOf("\n    (width"),t.indexOf(" :\n"));
    check("complete public binders "+i+"/"+code,binders(current.type)===binders(old.type));
    check("same caps/base/width15 "+i+"/"+code,current.type.includes("(hc : capsB width rows=true)")&&current.type.includes("(hb : b=0 ∨ b=80 ∨ b=160)")&&current.type.includes("(hw15 : 15≤width)"));
    check("same actual case "+i+"/"+code,current.type.includes("(hcase : CaseFacts rows b ("+i+":Fin 4))"));
    check("same residual/code call "+i+"/"+code,current.body.includes("same_row_reduced rows b residualTree"+i+" "+code));
    check("same old actual theorem "+i+"/"+code,current.body.includes(old.name+" width rows hc b hb hw15 hcase"));
    check("same residual projector "+i+"/"+code,current.body.includes("residual_projection_"+i));
    check("exact cover conclusion "+i+"/"+code,current.type.endsWith("InitialCover rows b "+code+" "));
    endpointComparisons.push({case:+i,code:+code,prior:old,current});
  }
  check("all16 exact case/code endpoints",JSON.stringify(actualCodes)===JSON.stringify(expectedCodes));
  const called=name=>{
    const a=api.called.filter(x=>x.qualified_name===name);
    if(a.length!==1)throw Error("exact called API "+name);
    return a[0];
  };
  const forestMember=called("W20ScalarT240.PrefixTreeForest.forestMembers");
  check("forest union membership semantics",forestMember.body.includes("| .leaf t => members t")&&forestMember.body.includes("| .join a b => forestMembers a ++ forestMembers b"));
  const cover=called("W20ScalarT240.ActualThreeForestSequence.Cover");
  check("same actual row at all three depths",cover.body.includes("(rows.getD (b+s) []).take (k-2)")&&cover.body.includes("(rows.getD (b+s) []).take (k-1)")&&cover.body.includes("(rows.getD (b+s) []).take k"));
  check("pure same-row reduction has no extra premise",!/\b(?:capsB|CaseFacts|highCarry|width|hw15)\b/.test(own.get("same_row_reduced").type));
  check("same-row reduction uses original take15",own.get("same_row_reduced").body.includes("lift_residual ((rows.getD (b+22) []).take 15)"));
  check("same-row reduction normalizes nested takes",own.get("same_row_reduced").body.includes("simpa only [InitialCover,ActualThreeForestSequence.Cover,List.take_take]"));
  check("one forest exactly extends Earlier",own.get("one22").body.trim()===".join Terminal22Preimage171Earlier.oneTree22 (.leaf residualHeadTree)");
  check("third forest preserves Fresh and pending",own.get("three22").body.trim()===".join (.leaf (Terminal22Selected16Fresh.forcedTree 22 code))\n    (.leaf (pendingThirdTree code))");
  check("two forest unchanged in Cover",own.get("InitialCover").body.includes("(initialTwoForest code)"));
  check("phase22/depth15 fixed",own.get("InitialCover").body.includes("ActualThreeForestSequence.Cover rows b 22 15 one22"));
  check("actual-code equality not invented",!source.includes("c22")&&!source.includes("highCarry"));
  for(let i=1;i<=3;i++)check("residual projector reused "+i,own.get("residual_projection_"+i).body.trim()==="by\n  exact residual"+i+"_project q hq");
  check("empty case0 exact",called("W20ScalarT240.Terminal22Selected16InitialCoverage.residualTree0").body.trim()===".empty"&&own.get("residual_projection_0").body.trim()==="by\n  cases hq");
  function literalTree(full) {
    const body=full.slice(full.indexOf(":=")+2).trim();
    const tokens=[];
    let pos=0;
    while(pos<body.length){
      const ws=/^\s+/.exec(body.slice(pos));if(ws){pos+=ws[0].length;continue;}
      const m=/^(?:\.node|\.empty|[()]|\[(?:\d+\s*(?:,\s*\d+\s*)*)?\])/.exec(body.slice(pos));
      if(!m)throw Error("nonliteral tree tail "+body.slice(pos,pos+50));
      tokens.push(m[0]);pos+=m[0].length;
    }
    let i=0;
    function tree(){
      const t=tokens[i++];
      if(t===".empty")return [];
      if(t==="("){
        const rows=tree();
        if(tokens[i++]!==")")throw Error("tree closing paren");
        return rows;
      }
      if(t!==".node")throw Error("tree constructor");
      const left=tree(),v=tokens[i++];
      if(!v?.startsWith("["))throw Error("node literal");
      const row=JSON.parse(v),right=tree();
      return [...left,row,...right];
    }
    const rows=tree();if(i!==tokens.length)throw Error("tree trailing tokens");
    return rows;
  }
  const headRows=literalTree(own.get("residualHeadTree").full);
  const oldHeads=called("W20ScalarT240.Terminal22Selected16ResidualProjection.residualHeads");
  const retainedHeads=JSON.parse(oldHeads.body.trim());
  check("six literal tree members exact order",JSON.stringify(headRows)===JSON.stringify(retainedHeads)&&headRows.length===6);
  check("six heads all depth13",headRows.every(x=>x.length===13));
  const leafSpecs=[
    ["W20ScalarT240.Terminal22Preimage171Earlier.aTree22",9],
    ["W20ScalarT240.Terminal22PersistentThreeColumnFourCut.aTree22",64],
    ["W20ScalarT240.Terminal22PersistentTwoColumnFourCut.aTree22",65],
    ["W20ScalarT240.Terminal22TenOneFiveEighteenColumn.rTree22",18],
    ["W20ScalarT240.Terminal22TenOneEightEighteenNextColumn.pTree22",19],
    ["W20ScalarT240.Terminal22PersistentColumnFiveCut.nTree22",95]
  ];
  const literalLeaves=leafSpecs.map(([name,count])=>{
    const record=called(name),rows=literalTree(record.full);
    check("exact prior leaf count "+name,rows.length===count);
    check("prior leaf depth13 "+name,rows.every(x=>x.length===13));
    for(const head of headRows)check("literal disjointness "+name+" "+head.join(","),!rows.some(x=>JSON.stringify(x)===JSON.stringify(head)));
    return {record,rows,count};
  });
  const chain=[
    ["W20ScalarT240.Terminal22Preimage171Earlier.oneTree22",".join Terminal22PersistentThreeColumnFourCut.oneTree22 (.leaf aTree22)"],
    ["W20ScalarT240.Terminal22PersistentThreeColumnFourCut.oneTree22",".join Terminal22PersistentTwoColumnFourCut.oneTree22 (.leaf aTree22)"],
    ["W20ScalarT240.Terminal22PersistentTwoColumnFourCut.oneTree22",".join priorTree22 (.leaf aTree22)"],
    ["W20ScalarT240.Terminal22PersistentTwoColumnFourCut.priorTree22","Terminal22TenOneFiveEighteenColumn.fTree22"],
    ["W20ScalarT240.Terminal22TenOneFiveEighteenColumn.fTree22",".join (.join (.leaf Terminal22TenOneEightEighteenNextColumn.pTree22) (.leaf Terminal22PersistentColumnFiveCut.nTree22)) (.leaf rTree22)"]
  ];
  for(const [name,body] of chain)check("complete prior forest chain "+name,called(name).body.trim()===body);
  check("270 existing literal rows retained",literalLeaves.reduce((n,x)=>n+x.count,0)===270);
  check("new certificate is literal disjointness only",own.get("residual_heads_are_new").type.includes("q ∉ forestMembers Terminal22Preimage171Earlier.oneTree22")&&own.get("residual_heads_are_new").body.trim()==="by\n  decide +kernel");
  const old=input.oldResidualAPI.value,current=input.correctedResidualAPI.value,amend=input.amendment.value;
  const expected=JSON.parse(JSON.stringify(old));
  for(let i=0;i<6;i++)expected.called[i].qualified_name="W20ScalarT240.Terminal22Selected16InitialCoverage."+expected.called[i].name;
  check("exact six-field amendment",JSON.stringify(expected)===JSON.stringify(current)&&amend.edits.length===6);
  const inverse=JSON.parse(JSON.stringify(current));
  for(let i=0;i<6;i++){
    const edit=amend.edits[i];
    check("amendment path "+i,edit.path==="called["+i+"].qualified_name");
    check("amendment before/after "+i,edit.before===old.called[i].qualified_name&&edit.after===current.called[i].qualified_name);
    const b=JSON.parse(JSON.stringify(old.called[i])),a=JSON.parse(JSON.stringify(current.called[i]));
    delete b.qualified_name;delete a.qualified_name;
    check("full source/type/body/span preserved "+i,JSON.stringify(a)===JSON.stringify(b));
    inverse.called[i].qualified_name=edit.before;
  }
  check("whole old API inverse",JSON.stringify(inverse)===JSON.stringify(old));
  check("exact old/new API raw pins",pinEqual(input.oldResidualAPI.text,amend.old_api)&&pinEqual(input.correctedResidualAPI.text,amend.new_api));
  check("unchanged residual source pin",JSON.stringify(amend.source)===JSON.stringify(input.residualSource.pin));
  return {
    schema:"p196-selected16-initial-reduced-independent-comparison-v1",
    status:"PASS_SOURCE_MATH_API_AND_NAMESPACE_AMENDMENT_NATIVE_NOT_INVOKED",
    source:input.source.pin,source_index:input.index.pin,api:input.api.pin,
    residual_api_before:input.oldResidualAPI.pin,residual_api_current:input.correctedResidualAPI.pin,
    residual_api_amendment:input.amendment.pin,
    checks,check_count:checks.length,failed_checks:checks.filter(x=>!x.pass).length,
    complete_own:api.own,complete_called:api.called,
    endpoints:endpointComparisons,literal_heads:headRows,literal_prior_leaves:literalLeaves,
    forest_chain:chain,
    review_scope:"Complete new source,28 declarations,24 prints,46 called APIs,34 actual source identities; prior Fresh23 and residual finite proofs reused from their closed source peers.",
    math_findings:[
      "The residual branch moves through the SAME actual row.take15.take13=row.take13; one and two branches remain intact.",
      "All16 actual endpoint binders retain width15, caps, base and CaseFacts exactly.",
      "The clean third forest retains all Fresh and pending-third destinations; no residual, pending or shorter-provider exclusion is assumed.",
      "The new literal-head disjointness theorem concerns270 existing forest literals and six heads only; it does not exclude an actual row.",
      "The cover does not prove the actual packed future carry code. That equality remains a separate downstream forced-transport obligation.",
      "The old ec245 imported qualified-name labels were incorrect. Only their six labels change; the old source/literal peer remains applicable with its metadata-attribution statement explicitly superseded."
    ],
    qualifications:{Lean_invocations:0,finite_kernel_evaluations:0,transition_or_classifier_evaluations:0,extractions:0,host_probes:0,source_changes:0,prior5629_check_replay:false}
  };
}
