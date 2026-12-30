function generateLowSplit(input,H) {
 const ns=input.namespace, base="P196.Actual196SourceNineE8LowFourthCertificate";
 const high="P196.Actual196SourceNineE8HighFourthCertificate";
 const pset=new Set(input.public_rows), rowMap=new Map(input.rows.map(r=>[r.name,r]));
 const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 20000\nset_option maxHeartbeats 4000000";
 const header=imports=>imports.map(n=>"import "+n).join("\n")+"\n\n";
 const context="namespace "+ns+"\n\nopen SevenColumn\nopen Actual196SourceNineE8HighFourthCertificate\n\n"+options+"\n\n";
 const formatRows=words=>"[\n"+words.map(w=>"  ["+w.join(",")+"]").join(",\n")+"\n]";
 const chunks=input.groups.map(g=>{
  const module=base+"Chunk"+g.suffix;
  const imports=[high,...g.imports.map(k=>base+"Chunk"+String(k).padStart(2,"0"))];
  const copied=g.rows.map(n=>{const r=rowMap.get(n);return pset.has(n)?r.text.replace(/^private /,""):r.text;});
  const dataName="lowFourthChunk"+g.suffix+"Rows", graphName="low_fourth_chunk"+g.suffix+"_graph_dead";
  const data="def "+dataName+" : List (List Nat) := "+formatRows(g.words);
  const graph="theorem "+graphName+" :\n    ∀ p : List Nat, p ∈ "+dataName+" → SixAncestorDead p := by\n  intro p hp\n  simp only ["+dataName+",List.mem_cons,List.not_mem_nil,or_false] at hp\n  rcases hp with "+g.rows.map(()=>"rfl").join(" | ")+"\n"+g.rows.map(n=>"  · exact "+n).join("\n");
  const exports=[...g.cross_export_rows,graphName];
  const comment="/-!\nSource-only partition of the original low-fourth certificate.\nThis chunk retains original rows "+g.rows[0]+" through "+g.rows[g.rows.length-1]+".\nEvery row proof body and both original kernel decisions are unchanged.\nOnly row lemmas needed by another chunk are exposed as technical reuse.\nThe original native080 failure remains separate; this source has no native entry.\n-/\n";
  const raw=header(imports)+comment+context+copied.join("\n\n")+"\n\n"+data+"\n\n"+graph+"\n\n"+exports.map(n=>"#print axioms "+n).join("\n")+"\n\nend "+ns+"\n";
  return {key:"construction-source-nine-e8-low-fourth-certificate-chunk"+g.suffix,module,namespace:ns,imports,exports:exports.map(n=>ns+"."+n),raw,pin:H(raw),row_names:g.rows,row_count:g.rows.length,cross_export_rows:g.cross_export_rows,graph_name:graphName,data_name:dataName};
 });
 const imports=chunks.map(s=>s.module);
 const graph=input.original_graph.header+" := by\n  intro p hp\n  change p ∈ ("+chunks.map(s=>s.data_name).join(" ++ ")+") at hp\n  simp only [List.mem_append] at hp\n  rcases hp with "+chunks.map((_,i)=>"h"+String(i).padStart(2,"0")).join(" | ")+"\n"+chunks.map((s,i)=>"  · exact "+s.graph_name+" p h"+String(i).padStart(2,"0")).join("\n");
 const comment="/-!\nStable low-fourth certificate API after the native080 resource failure.\nThe complete original lowFourthRows definition and both public theorem types\nare retained. The 374 row proofs are supplied by twelve bounded chunks.\nThis final file performs only logical membership assembly, with no new\nfinite predecessor or reflection decision and no accepted-provider proof.\n-/\n";
 const exports=[ns+".low_fourth_graph_dead",ns+".low_fourth_ancestor_certificate"];
 const raw=header(imports)+comment+context+input.original_data.text+"\n\n"+graph+"\n\n"+input.original_root.text+"\n\n#print axioms low_fourth_graph_dead\n#print axioms low_fourth_ancestor_certificate\n\nend "+ns+"\n";
 const final={key:"construction-source-nine-e8-low-fourth-certificate",module:base,namespace:ns,imports,exports,raw,pin:H(raw),row_count:0};
 return {chunks,final,sources:[...chunks,final]};
}
