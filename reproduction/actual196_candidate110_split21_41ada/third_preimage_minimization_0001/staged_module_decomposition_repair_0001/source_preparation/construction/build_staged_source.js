function buildStagedThird(o) {
  const H=o.H,old=o.old,prior=o.prior,layout=o.layout,tableSpans=o.tableSpans;
  const N="Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001";
  const base="P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001";
  const target="P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimization0001";
  const options="set_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\n";
  const files={},records=[],slices=[],edits=[];
  const sourcePath=m=>"lean/"+m.replaceAll(".","/")+".lean";
  function at(s,from=0){const p=old.indexOf(s,from);if(p<0)throw Error("Missing source delimiter "+s);return p;}
  function slice(id,a,b){if(b<a)throw Error("Bad span "+id);const raw=old.slice(a,b);const v={id,offset_kind:"JavaScript UTF-16 code units",start:a,end:b,utf8:H.describe(raw)};slices.push(v);return raw;}
  function wrap(imports,body,inner=null,opens=[]){
    return imports.map(x=>"import "+x).join("\n")+
      "\n\n/-! Staged source decomposition of the exact saved Third certificate.\nThis module is uncompiled. It asserts no runtime or memory improvement. -/\n\nnamespace "+N+"\n"+options+"\n"+
      opens.map(x=>"open "+x+"\n").join("")+(opens.length?"\n":"")+
      (inner?"namespace "+inner+"\n\n":"")+body.trimEnd()+"\n"+
      (inner?"\nend "+inner+"\n":"")+"\nend "+N+"\n";
  }
  function add(name,kind,imports,raw,exported,audits,extra={}){
    const module=name===null?target:base+"."+name,path=sourcePath(module),pin=H.describe(raw);
    files[path]=raw;
    records.push({module,path,kind,direct_imports:imports,source:pin,exported_internal_names:exported,ordered_audit_constants:audits,compiled:false,object:null,FULL_accepted:false,...extra});
    return module;
  }
  const constants=slice("state_counts",at("def originalStates :"),at("private inductive ChunkedLiteral"));
  const generic=slice("literal_generic",at("private inductive ChunkedLiteral"),tableSpans[0].start_utf16);
  let exportedGeneric=generic;
  const exportedTokens=[
    "inductive ChunkedLiteral","def ChunkedLiteral.values","def ChunkedLiteral.read",
    "def literalLeaf","def literalJoin","theorem literal_read_eq","theorem literal_read_getD_eq"
  ];
  for(const token of exportedTokens){
    const before="private "+token,occ=exportedGeneric.split(before).length-1;
    if(occ!==1)throw Error("Generic visibility occurrence "+token);
    exportedGeneric=exportedGeneric.replace(before,token);
    edits.push({scope:"literal_generic",kind:"visibility",before,after:token,occurrences:1});
  }
  const literalBody=constants+"namespace StagedData\n\n"+exportedGeneric.trimEnd()+
    "\n\n#print axioms literal_read_eq\n#print axioms literal_read_getD_eq\n\nend StagedData\n";
  const literal=add("Literal","shared_literal_helpers",[prior.direct_imports[0]],wrap([prior.direct_imports[0]],literalBody),
    exportedTokens.map(x=>N+".StagedData."+x.replace(/^(inductive|def|theorem) /,"")),
    [N+".StagedData.literal_read_eq",N+".StagedData.literal_read_getD_eq"]);
  const tables=[
    ["originalTransitions","OriginalTransitions","readOriginalTransitions","Array Nat","#[]",true],
    ["originalTerminalMasks","OriginalTerminalMasks","readOriginalTerminalMasks","Nat","0",false],
    ["stateMap","StateMap","readStateMap","Nat","0",false],
    ["quotientTransitions","QuotientTransitions","readQuotientTransitions","Array Nat","#[]",true],
    ["quotientTerminalMasks","QuotientTerminalMasks","readQuotientTerminalMasks","Nat","0",false]
  ];
  const dataModules=[];
  for(let i=0;i<tables.length;i++){
    const [name,file,read,type,fallback,matrix]=tables[i],sp=tableSpans[i];
    const body=slice("table_"+name,sp.start_utf16,sp.end_utf16);
    let bridge="namespace StagedData\n\n"+
      "def "+read+" (s : Nat) : "+type+" :=\n  "+name+"_tree.read s "+fallback+"\n\n"+
      "theorem "+read+"_eq (s : Nat) :\n    "+read+" s = "+name+".getD s "+fallback+" :=\n  literal_read_eq "+name+"_tree s "+fallback+"\n";
    const audits=[N+".StagedData."+read+"_eq"];
    if(matrix){
      bridge+="\ntheorem "+read+"_getD_eq (s a : Nat) :\n    ("+read+" s).getD a 0 = ("+name+".getD s #[]).getD a 0 :=\n  congrArg (fun row : Array Nat => row.getD a 0) ("+read+"_eq s)\n";
      audits.push(N+".StagedData."+read+"_getD_eq");
    }
    bridge+="\n"+audits.map(x=>"#print axioms "+x).join("\n")+"\n\nend StagedData\n";
    const module=add(file,"literal_table",[literal],wrap([literal],body+"\n"+bridge,null,["StagedData"]),
      [N+"."+name,N+".StagedData."+read,...audits],audits,{literal_section:sp.accepted_pin,exact_literal_section_included:true});
    dataModules.push(module);
  }
  const semanticStart=at("def mapState (s : Nat)"),fastStart=at("private def fastMapState");
  const semantics=slice("public_semantics",semanticStart,fastStart);
  const semanticAudits=[N+".originalRun",N+".quotientRun"];
  const semanticsModule=add("Semantics","public_run_semantics",dataModules,
    wrap(dataModules,semantics+"\n"+semanticAudits.map(x=>"#print axioms "+x).join("\n")+"\n"),
    prior.public_definitions.filter(x=>!["originalStates","quotientStates",...tables.map(t=>t[0])].includes(x)).map(x=>N+"."+x),semanticAudits,
    {audit_kinds:["definition","definition"]});
  const firstCell=at("private theorem transition_mask_cell_0000");
  const reflectionOld=slice("reflection_core",fastStart,firstCell);
  let reflection=reflectionOld;
  const rewrites=[
    ["stateMap_tree.read s 0","readStateMap s"],
    ["(originalTransitions_tree.read s #[]).getD","(readOriginalTransitions s).getD"],
    ["(quotientTransitions_tree.read s #[]).getD","(readQuotientTransitions s).getD"],
    ["originalTerminalMasks_tree.read s 0","readOriginalTerminalMasks s"],
    ["quotientTerminalMasks_tree.read s 0","readQuotientTerminalMasks s"],
    ["(quotientTransitions_tree.read (fastMapState s) #[]).getD","(readQuotientTransitions (fastMapState s)).getD"],
    ["literal_read_eq stateMap_tree s 0","readStateMap_eq s"],
    ["literal_read_getD_eq originalTransitions_tree s a.val","readOriginalTransitions_getD_eq s a.val"],
    ["literal_read_getD_eq quotientTransitions_tree s a.val","readQuotientTransitions_getD_eq s a.val"],
    ["literal_read_eq originalTerminalMasks_tree s 0","readOriginalTerminalMasks_eq s"],
    ["literal_read_eq quotientTerminalMasks_tree s 0","readQuotientTerminalMasks_eq s"]
  ];
  for(const [before,after] of rewrites){const occurrences=reflection.split(before).length-1;if(occurrences<1)throw Error("Missing reflection rewrite "+before);reflection=reflection.split(before).join(after);edits.push({scope:"reflection_core",kind:"cross_module_read_bridge",before,after,occurrences});}
  const visibility=(reflection.match(/^private (?:noncomputable )?(?:def|abbrev|theorem) /gm)||[]).length;
  reflection=reflection.replace(/^private (?=(?:noncomputable )?(?:def|abbrev|theorem) )/gm,"");
  edits.push({scope:"reflection_core",kind:"visibility",before:"private (declaration prefix)",after:"",occurrences:visibility});
  if(/(?:originalTransitions|originalTerminalMasks|stateMap|quotientTransitions|quotientTerminalMasks)_tree/.test(reflection))throw Error("Private data tree escaped");
  const reflectedDeclarations=[...reflection.matchAll(/^(?:(?:noncomputable )?(?:def|abbrev)|theorem) ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  const reflectionAudits=[...reflection.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>N+".StagedCertificate."+m[1]);
  const reflectionModule=add("Reflection","boolean_reflection_core",[semanticsModule],
    wrap([semanticsModule],reflection+"\n"+reflectionAudits.map(x=>"#print axioms "+x).join("\n")+"\n","StagedCertificate",["StagedData"]),
    reflectedDeclarations.map(x=>N+".StagedCertificate."+x),reflectionAudits);
  const blockModules=[];
  for(let b=0;b<layout.old_blocks.length;b++){
    const block=layout.old_blocks[b],first=block.cells[0],a=at("private theorem "+first+" :"),endText="#check "+block.name+"\n",end=at(endText,a)+endText.length;
    let body=slice("block_"+String(b).padStart(4,"0"),a,end);
    const before="private theorem "+block.name+" :",after="theorem "+block.name+" :";
    if(body.split(before).length!==2)throw Error("Block visibility "+block.name);
    body=body.replace(before,after);
    edits.push({scope:"block_"+String(b).padStart(4,"0"),kind:"visibility",before,after,occurrences:1});
    const audit=N+".StagedCertificate."+block.name;
    const module=add("Block"+String(b).padStart(4,"0"),"bounded_certificate_block",[reflectionModule],
      wrap([reflectionModule],body+"\n#print axioms "+audit+"\n","StagedCertificate"),[audit],[audit],
      {cell_names:[...block.cells],cell_count:block.cells.length,row_start:block.start,row_count:block.count,all_cell_proof_texts_unchanged:true,block_proof_body_unchanged:true});
    blockModules.push(module);
  }
  const canonicalStart=at("private theorem transition_mask_fast_certificate");
  const closing="\nend "+N+"\n";
  if(!old.endsWith(closing))throw Error("Canonical close");
  const canonicalBody=slice("canonical_assembly_and_public_proofs",canonicalStart,old.length-closing.length);
  add(null,"canonical_public_target",blockModules,wrap(blockModules,canonicalBody,null,["StagedCertificate"]),prior.ordered_endpoints,prior.ordered_endpoints,{public_statement_count:2,public_proof_texts_unchanged:true});
  const graph=records.map(r=>({module:r.module,path:r.path,kind:r.kind,direct_imports:r.direct_imports,source:r.source,ordered_audit_constants:r.ordered_audit_constants,compiled:false,object:null,FULL_accepted:false}));
  return {schema:"p196.third.staged_module_decomposition.author_output.v1",old_source:H.describe(old),namespace:N,module_base:base,target,source_files:files,modules:records,graph,extraction_slices:slices,text_operations:edits,accepted_external_modules:13,new_modules:records.length,new_prerequisite_modules:records.length-1,final_closure:13+records.length,final_prerequisite_count:13+records.length-1,target_source_path:sourcePath(target),proof_or_finite_evaluation:false,compiled:false};
}
