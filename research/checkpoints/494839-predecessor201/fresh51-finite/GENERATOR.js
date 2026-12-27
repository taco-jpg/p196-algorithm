function generateFresh51Certificates(result,input,audit){
 if(result.status!=="COMPLETE"||audit.status!=="CLOSED_SAVED_GRAPH_SOURCE_CERTIFICATES_PENDING")throw Error("closed saved data required");
 const stem="Terminal22Selected16FreshResidual36Through45",ns="W20ScalarT240."+stem;
 const sorted=rs=>rs.slice().sort((a,b)=>{for(let j=0;j<a.length;j++){if(a[j]!==b[j])return a[j]-b[j];}return a.length-b.length;});
 const row=q=>"["+q.join(",")+"]";
 const list=qs=>qs.length?"[\n"+qs.map(q=>"  "+row(q)).join(",\n")+"\n]":"[]";
 const tree=qs=>{if(!qs.length)return".empty";const m=Math.floor(qs.length/2);return"(.node "+tree(qs.slice(0,m))+" "+row(qs[m])+" "+tree(qs.slice(m+1))+")";};
 const header=imports=>imports.map(x=>"import P196.W20ScalarT240."+x).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix JointChargeSupport PrefixTreeMembership PrefixTreeForest\nopen Terminal22Preimage171Earlier Terminal22Selected16ResidualThrough45\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 10000\n\n";
 const footer=names=>names.map(x=>"#print axioms "+x).join("\n")+"\nend "+ns+"\n";
 const sources=[],parts=[],layers=[],nodeMap=new Map(result.nodes.map(n=>[n.id,n]));
 const add=(suffix,text,prints)=>sources.push({module:"P196.W20ScalarT240."+stem+suffix,path:"source/P196/W20ScalarT240/"+stem+suffix+".lean.txt",text,prints:prints.map(n=>ns+"."+n)});
 let lit=header(["PrefixTreeForest","Terminal22Selected16ResidualThrough45Guards"]);
 lit+="/-- Exact literal saved layers. The dead layers retain every node with a dead entry context; no transition or guard is evaluated by source generation. -/\n";
 const litPrints=[];
 for(let s=36;s<=45;s++){
  const allNodes=result.layers[s-36].node_ids.map(id=>nodeMap.get(id)),deadNodes=audit.dead_layers[s-36].node_ids.map(id=>nodeMap.get(id));
  const all=sorted(allNodes.map(n=>n.prefix)),dead=sorted(deadNodes.map(n=>n.prefix));
  layers.push({phase:s,all_rows:all,dead_rows:dead,all_nodes:allNodes.map(n=>({id:n.id,prefix:n.prefix,context_ids:n.context_ids})),dead_node_ids:deadNodes.map(n=>n.id)});
  for(const [name,rs,tn,fn] of [["rows"+s,all,"tree"+s,"forest_rows"+s],["deadRows"+s,dead,"deadTree"+s,"forest_deadRows"+s]]){
   lit+="def "+name+" : List (List Nat) := "+list(rs)+"\n\n";
   lit+="def "+tn+" : PrefixTree := "+tree(rs)+"\n\n";
   lit+="theorem "+fn+" : forestMembers (.leaf "+tn+")="+name+" := by\n  rfl\n\n";
   litPrints.push(fn);
  }
 }
 const liveRows=sorted(audit.live_root_ids.map(id=>input.roots[id].prefix));
 lit+="def liveRows36 : List (List Nat) := "+list(liveRows)+"\n\n";
 lit+="def liveRootIds : List Nat := "+row(audit.live_root_ids)+"\n\n";
 lit+="def liveOriginal55Ids : List Nat := "+row(audit.live_root_ids.map(id=>input.roots[id].original_query_index))+"\n\n";
 lit+="def liveOriginalNodeIds : List Nat := "+row(audit.live_root_ids.map(id=>input.roots[id].original_node_id))+"\n\n";
 lit+="def livePhase27ContextIds : List (List Nat) := "+list(audit.live_root_ids.map(id=>input.roots[id].original_context_ids))+"\n\n";
 lit+="def deadRootIds : List Nat := "+row(audit.dead_root_ids)+"\n\n";
 lit+="theorem saved_counts : rows36.length=51 ∧ deadRows36.length=40 ∧\n    liveRows36.length=11 ∧ rows45.length=84 := by\n  decide +kernel\n\n";
 lit+="theorem entry_partition_checked :\n    rows36.all (fun q => decide (q∈deadRows36 ∨ q∈liveRows36))=true := by\n  decide +kernel\n\n";
 lit+="theorem entry_partition_subset :\n    (deadRows36++liveRows36).all (fun q => decide (q∈rows36))=true := by\n  decide +kernel\n\n";
 lit+="theorem entry_partition_disjoint :\n    deadRows36.all (fun q => decide (q∉liveRows36))=true := by\n  decide +kernel\n\n";
 lit+="theorem entry_partition (q : List Nat) :\n    q∈rows36 ↔ q∈deadRows36 ∨ q∈liveRows36 := by\n  constructor\n  · intro hq\n    exact of_decide_eq_true (List.all_eq_true.mp entry_partition_checked q hq)\n  · intro hq\n    exact of_decide_eq_true\n      (List.all_eq_true.mp entry_partition_subset q (List.mem_append.mpr hq))\n\n";
 litPrints.push("saved_counts","entry_partition_checked","entry_partition_subset","entry_partition_disjoint","entry_partition");
 lit+=footer(litPrints);add("Literals",lit,litPrints);
 for(let s=36;s<=44;s++){
  let txt=header([stem+"Literals"]);const prints=[];
  for(const kind of ["all","dead"]){
   const rs=kind==="all"?layers[s-36].all_rows:layers[s-36].dead_rows;
   const pre=kind==="all"?"part":"deadPart",srcRows=(kind==="all"?"rows":"deadRows")+s,dstTree=(kind==="all"?"tree":"deadTree")+(s+1),stepName=(kind==="all"?"step":"deadStep")+s,sourceName=(kind==="all"?"source_rows":"source_deadRows")+s;
   const ps=[];for(let at=0,j=0;at<rs.length;at+=16,j++){const qs=rs.slice(at,at+16),name=pre+s+"_"+j;ps.push({name,rows:qs});parts.push({phase:s,kind,name,rows:qs,target:dstTree,guard:"lateOneGuard "+(s+1),inlets:[0,1]});txt+="def "+name+" : List (List Nat) := "+list(qs)+"\n\n";txt+="theorem "+name+"_ok :\n    forestStepClaim "+s+" "+name+" (.leaf "+dstTree+") (lateOneGuard "+(s+1)+") := by\n  unfold forestStepClaim\n  decide +kernel\n\n";prints.push(name+"_ok");}
   if(!ps.length)throw Error("unexpected empty source");
   const assoc=j=>j===ps.length-1?ps[j].name:ps[j].name+" ++ ("+assoc(j+1)+")";
   const proof=j=>j===ps.length-1?ps[j].name+"_ok":"(append_sources "+s+" "+ps[j].name+" ("+assoc(j+1)+") (.leaf "+dstTree+") (lateOneGuard "+(s+1)+")\n    "+ps[j].name+"_ok "+proof(j+1)+")";
   txt+="theorem "+sourceName+" : "+srcRows+"="+assoc(0)+" := by\n  rfl\n\n";
   txt+="theorem "+stepName+" :\n    forestStepClaim "+s+" "+srcRows+" (.leaf "+dstTree+") (lateOneGuard "+(s+1)+") := by\n  rw ["+sourceName+"]\n  exact "+proof(0)+"\n\n";
   prints.push(sourceName,stepName);
  }
  txt+=footer(prints);add("Step"+s,txt,prints);
 }
 let finite=header([stem+"Consumer",...Array.from({length:9},(_,j)=>stem+"Step"+(36+j))]),fp=[];
 for(const [name,treeName]of[["savedForest","tree"],["savedDeadForest","deadTree"]]){
  finite+="def "+name+" : Nat → Forest\n"+Array.from({length:10},(_,j)=>"  | "+(36+j)+" => .leaf "+treeName+(36+j)).join("\n")+"\n  | _ => .leaf .empty\n\n";
 }
 finite+="theorem seed_rows : seedRows=rows36 := by\n  rfl\n\n";fp.push("seed_rows");
 const disj=Array.from({length:9},(_,j)=>"s="+(36+j)).join(" ∨ "),rcases=Array(9).fill("rfl").join(" | ");
 const dispatch=(forest,treeName,rowName,stepName,forestRows)=>"    intro s hlo hhi\n    have hs : "+disj+" := by omega\n    rcases hs with "+rcases+"\n"+Array.from({length:9},(_,j)=>{const s=36+j;return"    · change forestStepClaim "+s+" (forestMembers (.leaf "+treeName+s+")) (.leaf "+treeName+(s+1)+") (lateOneGuard "+(s+1)+")\n      rw ["+forestRows+s+"]\n      exact "+stepName+s;}).join("\n");
 finite+="/-- The exact retained conditional certificate is instantiated with every saved reachable row, including all84 terminal45 rows. -/\ndef savedCertificate : Certificate := {\n  forest := savedForest\n  seed_cover := by\n    intro q h\n    change q∈forestMembers (.leaf tree36)\n    rw [forest_rows36]\n    simpa only [seed_rows] using h\n  steps := by\n"+dispatch("savedForest","tree","rows","step","forest_rows")+"\n}\n\n";fp.push("savedCertificate");
 finite+="theorem dead_steps : ∀ s : Nat, 36≤s → s≤44 →\n    forestStepClaim s (forestMembers (savedDeadForest s))\n      (savedDeadForest (s+1)) (lateOneGuard (s+1)) := by\n"+dispatch("savedDeadForest","deadTree","deadRows","deadStep","forest_deadRows").split("\n").map(l=>l.startsWith("  ")?l.slice(2):l).join("\n")+"\n\n";fp.push("dead_steps");
 finite+="theorem dead_empty45 : forestMembers (savedDeadForest 45)=[] := by\n  rfl\n\n";fp.push("dead_empty45");
 finite+=footer(fp);add("Finite",finite,fp);
 const lineage={schema:"p196-fresh51-finite-saved-literal-lineage-v1",status:"SOURCE_ONLY_NOT_INVOKED",original_context_table:input.original_context_table,original_root_table:input.roots,source_context_table:input.context_table,root_summaries:result.root_summaries,dead_root_ids:audit.dead_root_ids,live_root_ids:audit.live_root_ids,live_original55_ids:audit.live_root_ids.map(id=>input.roots[id].original_query_index),layers,parts,witnesses:result.witnesses,qualification:"Literal sorting/partitioning only; no norm, transition, guard, classifier or feasibility search is executed. Every finite claim retains both Fin2 inlets, full partialEdgeB and lateOneGuard."};
 return {sources,lineage};
}
