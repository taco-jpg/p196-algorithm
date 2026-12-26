function verifyOriginal88OldestActualPredecessor(I) {
  const U=Function(I.utility_factory)();
  const P=Function(I.parser+"\nreturn {declaration,parseExpression,flattenRight,maskComments};")();
  const checks=[];
  function check(name,condition,detail){checks.push({name,passed:!!condition,...(detail===undefined?{}:{detail})});}
  const id=s=>U.rawIdentity(U.utf8Encode(s));
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const files=Object.fromEntries(I.files.map(f=>[f.role,f]));
  for(const f of I.files){
    const got=id(f.body);check("fileIdentity:"+f.role,got.computed_git_blob===f.git_blob&&got.bytes===f.bytes&&got.sha256===f.sha256);
  }
  const api=JSON.parse(files.api.body),closure=JSON.parse(files.closure.body),contract=JSON.parse(files.contract.body);
  const src=files.source.body,audit=files.audit.body;
  const mod=api.module,name=api.endpoint.name,d=P.declaration(src,name);
  const parentMod="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88UnguardedReturn";
  const parent=P.declaration(I.sources[parentMod],"original88_retained_profile_first_bit_zero");
  const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  const entries=Object.entries(I.sources),nodeMap=new Map(closure.rows.map(r=>[r.module,r]));
  const edges=[];
  for(const [module,raw] of entries){
    const row=nodeMap.get(module),got=id(raw),im=imports(raw);
    check("sourceIdentity:"+module,!!row&&got.computed_git_blob===row.computed_git_blob&&got.sha256===row.sha256&&got.bytes===row.bytes);
    check("literalImports:"+module,!!row&&equal(im,row.imports));
    for(const dependency of im){check("importClosed:"+module+"->"+dependency,dependency==="Std"||typeof I.sources[dependency]==="string");if(I.sources[dependency])edges.push({from:module,to:dependency});}
  }
  check("34Sources",entries.length===34&&closure.nodes===34&&nodeMap.size===34);
  check("49Edges",edges.length===49&&closure.edges===49&&equal(edges,closure.project_edges));
  const order=closure.topological_modules;
  check("topologyComplete",order.length===34&&new Set(order).size===34&&entries.every(([m])=>order.includes(m)));
  for(const edge of edges)check("topologicalOrder:"+edge.from+"->"+edge.to,order.indexOf(edge.to)<order.indexOf(edge.from));
  check("selectedSourceInPool",I.sources[mod]===src);
  check("selected820fOnly",id(I.sources["P196Research82.Source35OriginalRowIdentification"]).computed_git_blob==="820f9161294eb2400dc804a1ec668f3666795492");
  check("historicalFailureQualified",closure.historical_row_source==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4"&&closure.historical_source_status.includes("KNOWN_NATIVE_FAILURE"));
  check("sourcePin",id(src).computed_git_blob==="9a4afcdee918bf435a4b7f03c88b5c27d1ff2167");
  check("auditPin",id(audit).computed_git_blob==="f8550ed8b47a98f846aef6e4bf49f6e6763fd44a");
  check("literal18Caller",d.arguments.length===18&&d.prefix.replace(name,"NAME")===parent.prefix.replace("original88_retained_profile_first_bit_zero","NAME"));
  check("allAPIArguments",equal(api.endpoint.arguments,d.arguments)&&api.endpoint.arity===18);
  check("fullAPIHeader",api.endpoint.full_header===d.header&&api.endpoint.result===d.result);
  const example=d.header.replace("theorem "+name,"example");
  check("fullExampleHeader",api.endpoint.full_example_header===example&&audit.includes(example+" := by"));
  const actualArgs="t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne";
  check("fullImportedApplication",audit.includes("exact "+mod+"."+name+"\n    "+actualArgs));
  check("fullImportedAxiomPrint",audit.includes("#print axioms "+mod+"."+name));
  check("ownAxiomPrint",src.includes("#print axioms "+name));
  const oldBlocks=P.flattenRight(P.parseExpression(parent.result).root,"∧"),newBlocks=P.flattenRight(P.parseExpression(d.result).root,"∧");
  check("fourBundledResults",oldBlocks.length===4&&newBlocks.length===4);
  for(let j=0;j<3;j++)check("unchangedWholeResultBlock:"+j,oldBlocks[j].raw===newBlocks[j].raw&&api.retained_first_three_blocks[j].raw===oldBlocks[j].raw);
  function flatten(node,out=[]){
    if(node.kind==="∃"){
      const groups=node.binder.match(/\([^()]*\)/g)||[node.binder];
      for(const group of groups){const part=group.replace(/^\(/,"").replace(/\)$/,""),at=part.indexOf(":");if(at<0)throw Error("unparsed existential binder");for(const name of part.slice(0,at).trim().split(/\s+/))out.push({kind:"witness",name,type:part.slice(at+1).trim()});}
      return flatten(node.body,out);
    }
    if(node.kind==="∧"){out.push({kind:"fact",raw:node.left.raw});return flatten(node.right,out);}
    out.push({kind:"fact",raw:node.raw});return out;
  }
  const oldTerms=flatten(oldBlocks[3]),newTerms=flatten(newBlocks[3]);
  check("158To168",oldTerms.length===158&&newTerms.length===168);
  for(let j=0;j<158;j++)check("sameRetainedTerm:"+j,equal(oldTerms[j],newTerms[j]));
  check("fullTermInventory",equal(api.fourth_terms,newTerms));
  const oldW=oldTerms.filter(x=>x.kind==="witness"),newW=newTerms.filter(x=>x.kind==="witness");
  check("same12Plus2Witnesses",oldW.length===12&&newW.length===14&&equal(newW.slice(0,12),oldW)&&equal(newW.slice(12),[{kind:"witness",name:"u",type:"Nat → Nat"},{kind:"witness",name:"U",type:"Nat"}]));
  check("same146Plus8Facts",oldTerms.length-oldW.length===146&&newTerms.length-newW.length===154);
  const expectedExtra=[
    {kind:"fact",raw:"110 ≤ t"},
    {kind:"fact",raw:"24 ≤ V"},
    {kind:"fact",raw:"[columnSum v V 0, columnSum v V 1, columnSum v V 2,\n          columnSum v V 3, columnSum v V 4, columnSum v V 5, columnSum v V 6] =\n        [10,4+9*a,7+9*b,4,9,18,9]"},
    {kind:"witness",name:"u",type:"Nat → Nat"},{kind:"witness",name:"U",type:"Nat"},
    {kind:"fact",raw:"Canonical (orbit 196 (t-22)) u U"},
    {kind:"fact",raw:"Admissible U (columnSum u U)"},
    {kind:"fact",raw:"nextWidth (columnSum u U) U = V"},
    {kind:"fact",raw:"∀ j, j < V → nextColumns (columnSum u U) U j = columnSum v V j"},
    {kind:"fact",raw:"23 ≤ U"}
  ];
  for(let j=0;j<expectedExtra.length;j++)check("physicalAddition:"+j,equal(expectedExtra[j],newTerms[158+j]));
  const labels=oldTerms.map((x,j)=>x.kind==="witness"?x.name:"hRetained"+String(j).padStart(3,"0"));
  check("sameReturnedTupleDestruct",src.includes("obtain ⟨"+labels.join(", ")+"⟩ := hSelected"));
  check("sameReturnedTupleConstruct",src.includes("exact ⟨hPrior, hAge, hFirst, "+labels.join(", ")+", hLate, hV24, hvHead, u, U, huCan, huAdm, huWidth, huJoin, hU23⟩"));
  check("parentCalledOnce",src.split("ZeroGapOriginal88UnguardedReturn.original88_retained_profile_first_bit_zero").length-1===1&&src.includes("\n      "+actualArgs));
  check("literalLateProjection",src.includes("have hLate : 110 ≤ t := hAge.2.2.2.2.2.2.2.2.2"));
  check("widthFromSameV",oldTerms[64].raw==="V+1 = (((K-1)-1)-1)"&&src.includes("have hV24 : 24 ≤ V := by omega"));
  check("genuineOrbitTimeEquality",src.includes("have hTime : (t-22)+1 = (t-18)-3 := by omega")&&src.includes("(LychrelCertificates.orbit_add 196 (t-22) 1).symm")&&src.includes("simpa only [hTime] using h"));
  check("sameCanonicalV",oldTerms[61].raw==="Canonical (orbit 196 ((t-18)-3)) v V"&&src.includes("rw [hStep]\n    exact hRetained061"));
  check("actualPositiveInput",src.includes("canonical_step_pair_predecessor (orbit 196 (t-22)) v V\n      (DecimalDigits.orbit_positive 196 (by decide) (t-22)) hvStep"));
  check("finiteJoinReversedOnly",src.includes("exact (hvu j hj).symm"));
  check("widthBothBranches",src.includes("simpa only [nextWidth, if_pos hNG] using huWidth")&&src.includes("simpa only [nextWidth, if_neg hNG] using huWidth"));
  const headSites=[[0,"hv0"],[1,"hv1"],[2,"hv2"]];
  for(const [j,label] of headSites)check("retainedHeadIndex:"+j,src.includes("congrArg (fun xs : List Nat => xs.getD "+j+" 0) hRetained077"));
  check("physicalHead456",src.includes("simp only [hv0, hv1, hv2, hRetained083, hRetained084, hRetained106, hRetained146]"));
  check("bitsRemainFree",newTerms[73].raw==="a ≤ 1"&&newTerms[74].raw==="b ≤ 1"&&!/\b(?:have|let)\s+(?:ha0|hb0)\b/.test(src));
  const donor=I.sources[api.helper.donor_module],helper=api.helper.body;
  check("exactHelperDonor",id(donor).computed_git_blob==="162c0e54028953aeef280994f16341b405f8f726"&&donor.includes(helper)&&src.includes(helper));
  check("helperCanonicalExistence",helper.includes("DecimalDigits.canonical_exists n hn"));
  check("helperEstablishedRepresentation",helper.includes("FoldedDecimal.representation_next")&&helper.includes("ReverseAddInverse.same_width_step_eq_iff_pair_sums")&&helper.includes("DecimalQuantitativeMass.decimalLength_of_canonical"));
  const masked=P.maskComments(src).replace(/#print axioms[^\n]*/g,"");
  check("noProofEscape",!/\b(?:sorry|admit|axiom|native_decide|run_tac|by_contra)\b/.test(masked));
  check("onePublicEndpoint",[...masked.matchAll(/^theorem\s+/gm)].length===1);
  check("onePrivateHelper",[...masked.matchAll(/^private theorem\s+/gm)].length===1);
  check("noNewDefinition",!/^def\s+/m.test(masked));
  let stages=0;
  for(const pair of [...I.inverse.creation_pairs,...I.inverse.correspondence_pairs]){
    let raw=pair.before;
    for(const stage of pair.stages){check("forwardSpan:"+pair.name+":"+stages,raw.slice(stage.offset,stage.offset+stage.deleted.length)===stage.deleted);raw=raw.slice(0,stage.offset)+stage.inserted+raw.slice(stage.offset+stage.deleted.length);stages++;}
    check("forwardWhole:"+pair.name,raw===pair.after);
    for(const stage of [...pair.stages].reverse()){check("inverseSpan:"+pair.name,raw.slice(stage.offset,stage.offset+stage.inserted.length)===stage.inserted);raw=raw.slice(0,stage.offset)+stage.deleted+raw.slice(stage.offset+stage.inserted.length);}
    check("inverseWhole:"+pair.name,raw===pair.before);
    check("pairIdentity:"+pair.name,equal(id(pair.before),pair.before_identity)&&equal(id(pair.after),pair.after_identity));
  }
  check("completeInverseCounts",I.inverse.creation_pairs.length===5&&I.inverse.correspondence_pairs.length===3&&stages===8&&equal(I.inverse.counts,{whole_creations:5,correspondences:3,total_pairs:8,total_stages:8,total_positions:8}));
  check("inverseFiveFiles",I.files.every(f=>I.inverse.creation_pairs.some(p=>p.path===f.path&&p.after===f.body&&p.before==="")));
  check("sourceOnlyContract",contract.status==="SOURCE_ONLY_NATIVE_PENDING"&&contract.runtime_admission===null&&contract.native_execution===null&&contract.base===null&&contract.provider_actions===0&&contract.ref_actions===0&&contract.original_acquisitions===0);
  check("noGenericSelectionClaim",contract.nonclaims.includes("No a=0 or b=0 selection.")&&contract.nonclaims.includes("No generalized six-profile application is included in this physical bridge."));
  check("noHistoricalMutation",I.inverse.old_packets_changed===false&&I.inverse.native_executed===false);
  return {schema:"p196-original88-oldest-actual-predecessor-author-checks-v1",status:checks.every(c=>c.passed)?"PASS_SOURCE_ONLY":"FAIL",passed:checks.filter(c=>c.passed).length,total:checks.length,failed:checks.filter(c=>!c.passed),scope:api.scope,source_identity:id(src),audit_identity:id(audit),checks,limitations:["Static full-source/API/inverse checks; no Lean execution.","No actual generalized incoming classification is claimed in this physical bridge.","No provider/original/ref action."]};
}
