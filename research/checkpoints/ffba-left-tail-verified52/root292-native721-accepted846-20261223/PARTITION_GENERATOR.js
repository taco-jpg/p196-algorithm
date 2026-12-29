function partitionHighThreeSource(source,coreSource,extract){
 const rootModule="P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixRows";
 const base="P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificate";
 const namespace="PhaseTwentySixTwentyEightHighThreePrefixRows";
 const decls=[...source.matchAll(/^(private\s+)?(theorem|lemma|abbrev|def)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)].map(m=>({name:m[3],kind:m[2],private:!!m[1],offset:m.index}));
 const coreNames=["highThreeTargetPrefix","highThreePredecessorsLow","highThreePredecessorsHigh","highThreePredecessorRows","phase26PrefixPossible","hi3_raw_cover_of_ports","hi3_raw_empty_of_ports","hi3_filter_check_of_ports","hi3_row_of_empty","hi3_cover_false_elim","hi3_outer_pred"];
 const finalNames=["phase26_phase28_high_three_prefix_check","complete_phase26_phase28_high_three_prefix_rows"];
 const coreSet=new Set(coreNames),finalSet=new Set(finalNames);
 const records=decls.map((d,i)=>{
  let text;
  if(coreSet.has(d.name)||finalSet.has(d.name))text=extract(source,d.name).text;
  else{
   const marker="#print axioms "+d.name;
   const end=source.indexOf(marker,d.offset);
   if(end<0||end>=(decls[i+1]?.offset??source.length))throw Error("Nonlocal audit boundary "+d.name);
   text=source.slice(d.offset,end).trimEnd();
  }
  if(!source.startsWith(text,d.offset))throw Error("Nonliteral declaration "+d.name);
  return {...d,text,exported_text:text.replace(/^private /,"")};
 });
 const recByName=new Map(records.map(x=>[x.name,x]));
 const groups=[{kind:"Core",module:base+"Core",names:coreNames}];
 const specs=[["Steps","hi3_step_",24],["Empty","hi3_empty_",64],["Excluded","hi3_excluded_",64],["Allowed","hi3_allowed_",32],["Paths","hi3_path_",64]];
 for(const [kind,prefix,size]of specs){
  const list=records.filter(d=>d.name.startsWith(prefix));
  for(let k=0;k<list.length;k+=size){
   const ordinal=String(Math.floor(k/size)+1).padStart(2,"0");
   groups.push({kind,module:base+kind+ordinal,names:list.slice(k,k+size).map(d=>d.name)});
  }
 }
 groups.push({kind:"Final",module:rootModule,names:finalNames});
 const owner=new Map(groups.flatMap(g=>g.names.map(n=>[n,g.module])));
 if(owner.size!==records.length)throw Error("Incomplete declaration ownership");
 const moduleOrder=new Map(groups.map((g,i)=>[g.module,i]));
 const files={};
 const groupRows=[];
 const originalImports=source.match(/^import .+$/gm).map(x=>x.slice(7));
 for(const group of groups){
  const imports=new Set(group.kind==="Core"?originalImports:[base+"Core"]);
  for(const name of group.names){
   const d=recByName.get(name);
   for(const token of d.text.match(/\b[A-Za-z_][A-Za-z0-9_']*\b/g)??[]){
    const dep=owner.get(token);
    if(dep&&dep!==group.module){
     if(moduleOrder.get(dep)>=moduleOrder.get(group.module))throw Error("Forward partition reference "+name+" -> "+token);
     imports.add(dep);
    }
   }
  }
  const sortedImports=[...imports].sort((a,b)=>(moduleOrder.get(a)??-100)-(moduleOrder.get(b)??-100)||a.localeCompare(b));
  let text;
  if(group.kind==="Core"){
   text=coreSource;
   const actualImports=coreSource.match(/^import .+$/gm).map(x=>x.slice(7));
   if(JSON.stringify(actualImports)!==JSON.stringify(originalImports))throw Error("Core imports drift");
  }else{
   text=sortedImports.map(x=>"import "+x).join("\n")+"\n\n"+
    "/-! Source-only partition of the existing d2dd6619 certificate.\\n"+
    "Only declaration placement and required helper visibility change.\\n"+
    "All original proof bodies, finite facts, and resource limits are literal. -/\\n";
   text=text.replace(/\\n/g,"\n");
   text+="namespace UniformCapLeftTailDynamics\n"+
    "open N152CarrySeparation N152CarrySeparation.NeutralRunInverse\n"+
    "open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge\n"+
    "open PhaseFourteenThirtySmallOnePrefixInverse\n"+
    "open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage\n"+
    "set_option autoImplicit false\nset_option Elab.async false\n"+
    "set_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\n"+
    "namespace "+namespace+"\n\n";
   for(const name of group.names){
    const d=recByName.get(name);text+=d.exported_text+"\n\n";
    if(/theorem|lemma/.test(d.kind))text+="#print axioms "+name+"\n\n";
   }
   text+="end "+namespace+"\nend UniformCapLeftTailDynamics\n";
  }
  const path="source/"+group.module.replace(/\./g,"/")+".lean";
  files[path]=text;
  groupRows.push({...group,path,imports:group.kind==="Core"?originalImports:sortedImports,theorem_count:group.names.filter(n=>/theorem|lemma/.test(recByName.get(n).kind)).length});
 }
 const layouts=[];
 let previousEnd=0;
 for(const d of records){
  const module=owner.get(d.name);const group=groupRows.find(g=>g.module===module);
  const text=files[group.path];const offset=text.indexOf(d.exported_text);
  if(offset<0||text.indexOf(d.exported_text,offset+1)>=0)throw Error("Unique partition declaration failure "+d.name);
  layouts.push({name:d.name,kind:d.kind,old_offset:d.offset,old_length:d.text.length,original_gap_before:source.slice(previousEnd,d.offset),private_prefix_removed:d.private,module,path:group.path,new_offset:offset,new_length:d.exported_text.length});
  previousEnd=d.offset+d.text.length;
 }
 const restored=layouts.map(r=>r.original_gap_before+(r.private_prefix_removed?"private ":"")+files[r.path].slice(r.new_offset,r.new_offset+r.new_length)).join("")+source.slice(previousEnd);
 if(restored!==source)throw Error("Full source inverse mismatch");
 return {files,groups:groupRows,layout:layouts,original_suffix:source.slice(previousEnd),original_module:rootModule,namespace:"UniformCapLeftTailDynamics."+namespace,source_only:true};
}
