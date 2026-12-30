function generatePzeroCertificates(forest,H) {
 const ns="Actual196SourceNineE8ThirdTwelvePZeroCertificate",base="P196.Actual196SourceNineE8ThirdTwelvePZeroCertificate";
 const framework="P196.Actual196SourceNineE8ThirdTwelvePZeroFramework";
 const map=new Map(forest.nodes.map(n=>[n.id,n]));
 const ordered=forest.postorder.map(id=>map.get(id));
 const pos=new Map(ordered.map((n,i)=>[n.id,i]));
 const groups=Array.from({length:Math.ceil(ordered.length/32)},(_,i)=>ordered.slice(i*32,(i+1)*32));
 const suffix=i=>String(i).padStart(2,"0"),nodeName=i=>"node"+String(i).padStart(4,"0"),bundle=i=>"pzero_chunk"+suffix(i)+"_certificate";
 const word=w=>"["+w.join(",")+"]";
 const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 20000\nset_option maxHeartbeats 4000000";
 const projection=id=>{const p=pos.get(id),g=Math.floor(p/32),j=p%32;return {module:base+"Chunk"+suffix(g),group:g,position:j,size:groups[g].length,expression:bundle(g)+".2".repeat(j)+(j<groups[g].length-1?".1":"")};};
 const metadata=[];
 const sources=groups.map((group,k)=>{
  const refs=new Set();
  const declarations=group.map((n,j)=>{
   const index=k*32+j,name=nodeName(index),head="private theorem "+name+" : PZeroAncestorDead "+word(n.word)+" := by";
   let body;
   const links=[];
   if(n.terminal){
    body="  apply PZeroAncestorDead.known\n  unfold KnownThreePrefix\n  decide +kernel";
   }else{
    if(!n.breaks_width7_reflection)throw new Error("reflection metadata "+n.id);
    if(n.predecessor_ids.some(id=>pos.get(id)>=index))throw new Error("row order "+n.id);
    body="  apply PZeroAncestorDead.step\n  · unfold BreaksSevenReflection\n    decide +kernel\n  · intro s hs\n    have htable : prefixPredecessors "+word(n.word)+" = "+word(n.predecessors.map(word))+" := by\n      decide +kernel\n    rw [htable] at hs\n";
    if(n.predecessor_ids.length===0)body+="    simp only [List.not_mem_nil] at hs";
    else{
     body+="    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs\n    rcases hs with "+n.predecessor_ids.map(()=>"rfl").join(" | ")+"\n";
     body+=n.predecessor_ids.map(id=>{
      const pp=pos.get(id),pg=Math.floor(pp/32);
      if(pg===k){links.push({id,kind:"LOCAL",name:nodeName(pp)});return "    · exact "+nodeName(pp);}
      const pr=projection(id);refs.add(pg);links.push({id,kind:"EARLIER_BUNDLE_PROJECTION",...pr});return "    · exact "+pr.expression;
     }).join("\n");
    }
   }
   const raw=head+"\n"+body;
   metadata.push({id:n.id,position:index,name,chunk:k,word:n.word,terminal:n.terminal,rank:n.rank,predecessors:n.predecessors,predecessor_ids:n.predecessor_ids,links,complete_declaration:raw,declaration_pin:H(raw),kernel_decisions:n.terminal?1:2});
   return raw;
  });
  const imports=[framework,...[...refs].sort((a,b)=>a-b).map(i=>base+"Chunk"+suffix(i))];
  const pub="theorem "+bundle(k)+" :\n    "+group.map(n=>"PZeroAncestorDead "+word(n.word)).join(" ∧\n    ")+" := by\n  exact ⟨"+group.map((_,j)=>nodeName(k*32+j)).join(",")+ "⟩";
  const raw=imports.map(m=>"import "+m).join("\n")+"\n\n/-!\nBounded exact saved-graph certificate, chunk "+suffix(k)+".\nEach complete predecessor equality is an original saved row, with all ordered\noutputs retained. Known leaves use only the six named public terminal guards.\nThe conjunction export exposes all local proof terms without adding row-by-row\npublic endpoints. No accepted proof or earlier chunk is recomputed here.\n-/\nnamespace "+ns+"\n\nopen SevenColumn\nopen Actual196SourceNineE8TwoThreeFifthCertificate\nopen Actual196SourceNineE8ThirdTwelvePZeroFramework\n\n"+options+"\n\n"+declarations.join("\n\n")+"\n\n"+pub+"\n\n#print axioms "+bundle(k)+"\n\nend "+ns+"\n";
  return {key:"construction-source-nine-e8-third-twelve-pzero-certificate-chunk"+suffix(k),module:base+"Chunk"+suffix(k),namespace:ns,raw,pin:H(raw),imports,exports:[ns+"."+bundle(k)],row_ids:group.map(n=>n.id),row_count:group.length};
 });
 const rootIds=forest.roots.map(r=>r.id),rootRefs=rootIds.map(projection),imports=[...new Set(rootRefs.map(r=>r.module))];
 const raw=imports.map(m=>"import "+m).join("\n")+"\n\n/-!\nThe three complete retained p=0 roots, assembled from the exact saved DAG.\nThe original b/w correlation is kept; all p=1 alternatives are outside scope.\n-/\nnamespace "+ns+"\n\nopen Actual196SourceNineE8ThirdTwelvePZeroFramework\n\n"+options+"\n\ntheorem pzero_three_root_certificate\n    (b w : Nat) (hb : b<2) (hw : w<2) (hwb : w≤b) :\n    PZeroAncestorDead [18,2,12,8,8+9*b,0,9+9*w] := by\n  have hbCases : b=0 ∨ b=1 := by omega\n  rcases hbCases with hb0 | hb1\n  · have hw0 : w=0 := by omega\n    simpa only [hb0,hw0,Nat.mul_zero,Nat.add_zero] using "+rootRefs[0].expression+"\n  · have hwCases : w=0 ∨ w=1 := by omega\n    rcases hwCases with hw0 | hw1\n    · simpa only [hb1,hw0,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.reduceAdd] using "+rootRefs[1].expression+"\n    · simpa only [hb1,hw1,Nat.mul_one,Nat.reduceAdd] using "+rootRefs[2].expression+"\n\n#print axioms pzero_three_root_certificate\n\nend "+ns+"\n";
 const final={key:"construction-source-nine-e8-third-twelve-pzero-certificate",module:base,namespace:ns,raw,pin:H(raw),imports,exports:[ns+".pzero_three_root_certificate"],root_references:rootRefs};
 return {chunks:sources,final,metadata,sources:[...sources,final]};
}
