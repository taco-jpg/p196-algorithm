(function recover707ExactSources(saved,guardText){
 const N="Terminal24Selected220CarryCodeCut",NS="W20ScalarT240."+N,M="P196.W20ScalarT240.";
 const H=(new Function("return ("+load("semantic_hashing_source")+")()"))();
 const levels=new Map(saved.value.levels.map(x=>[x.phase,x]));
 const rows=new Map([...levels].map(([p,x])=>[p,[...x.rows].sort((a,b)=>{for(let i=0;i<a.length;i++){if(a[i]!==b[i])return a[i]-b[i];}return 0;})]));
 const guardType=guardText.split("theorem caps_persistent_one_column_guards")[1].split(" := by")[0];
 const depths=new Map([...guardType.matchAll(/extendedGuard (\d+) \(\(rows.getD \(b\+\d+\) \[\]\)\.take (\d+)\)/g)].map(x=>[+x[1],+x[2]-1]));
 const lit=q=>"["+q.join(",")+"]",listlit=qs=>"["+qs.map(lit).join(",\n  ")+"]";
 const tree=qs=>{if(!qs.length)return".empty";let k=Math.floor(qs.length/2);return"(.node "+tree(qs.slice(0,k))+" "+lit(qs[k])+" "+tree(qs.slice(k+1))+")";};
 const app=xs=>xs.length===1?xs[0]:xs[0]+" ++ ("+app(xs.slice(1))+")";
 const proof=(p,names,proofs)=>names.length===1?proofs[0]:`appendStep ${p} ${names[0]} (${app(names.slice(1))}) pTree${p+1} (targetGuard ${p+1})\n    (${proofs[0]}) (${proof(p,names.slice(1),proofs.slice(1))})`;
 const header="open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership JointChargeSupport\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 100000\n\n";
 const sources=[],texts={},parts=[],trees=[];
 const module=(suffix,imports,body)=>{
 const name=N+suffix,t=imports.map(x=>"import "+M+x+"\n").join("")+"\nnamespace "+NS+"\n"+header+body+"\nend "+NS+"\n",path="source/P196/W20ScalarT240/"+name+".lean.txt";
 const prints=[...t.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]);
 sources.push({module:M+name,path,...H.pin(t),imports:imports.map(x=>M+x),namespace:NS,axiom_commands:prints.map(x=>NS+"."+x),source_print_commands:prints.map(x=>"#print axioms "+x),status:"NOT_INVOKED"});texts[path]=t;return t;
 };
 module("Guards",["PrefixTreeMembership","Terminal22TenOneTwoSevenCutGuards"],
 "def targetGuard (s : Nat) (q : List Nat) : Bool :=\n  Terminal22TenOneTwoSevenCut.targetGuard s q\n\n"+
 "theorem appendStep (s : Nat) (xs ys : List (List Nat))\n"+
 "    (dst : PrefixTree) (guard : List Nat → Bool)\n"+
 "    (hx : treeStepClaim s xs dst guard) (hy : treeStepClaim s ys dst guard) :\n"+
 "    treeStepClaim s (xs++ys) dst guard := by\n"+
 "  intro c\n  simpa only [List.all_append,Bool.and_eq_true] using And.intro (hx c) (hy c)\n\n"+
 "#print axioms appendStep\n");
 for(let p=24;p<=45;p++){
 const t=module("Tree"+p,[N+"Guards"],`def pTree${p} : PrefixTree :=\n  ${tree(rows.get(p))}\n\n`+`def pAt${p} : List (List Nat) := members pTree${p}\n`);
 trees.push({phase:p,depth:depths.get(p),rows:rows.get(p),original_selected_order:levels.get(p).rows,source:H.pin(t)});
 }
 for(let p=24;p<45;p++){
 const qs=rows.get(p),chunks=[];for(let j=0;j<qs.length;j+=32)chunks.push(qs.slice(j,j+32));
 let body="",names=[],proofs=[];
 for(let j=0;j<chunks.length;j++){
 let q=chunks[j],name=`partRows${p}_${j}`,thm=`partStep${p}_${j}`;names.push(name);proofs.push(thm);
 let block=`def ${name} : List (List Nat) :=\n  ${listlit(q)}\n\n`;
 block+=`theorem ${thm} : treeStepClaim ${p} ${name} pTree${p+1} (targetGuard ${p+1}) := by\n  unfold treeStepClaim\n  decide +kernel\n\n#print axioms ${thm}\n\n`;body+=block;
 parts.push({phase:p,part:j,rows:q,count:q.length,full_source_block:block,block_pin:H.pin(block),both_carries:"Fin2",predicate:"partialEdgeB -> actual targetGuard -> contains destination",status:"NOT_INVOKED"});
 }
 body+=`theorem partition${p} : pAt${p}=${app(names)} := by\n  decide +kernel\n\n`;
 body+=`theorem step${p} : treeStepClaim ${p} pAt${p} pTree${p+1} (targetGuard ${p+1}) := by\n  rewrite [partition${p}]\n  exact ${proof(p,names,proofs)}\n\n#print axioms partition${p}\n#print axioms step${p}\n`;
 module("Step"+p,[N+"Tree"+p,N+"Tree"+(p+1)],body);
 }
 module("Finite",Array.from({length:21},(_,i)=>N+"Step"+(i+24)),
 "def seed24 : List Nat := "+lit(saved.value.seed)+"\n\n"+
 "theorem seed24_mem : seed24∈pAt24 := by\n  decide +kernel\n\n"+
 "theorem empty45 : pAt45=[] := by\n  rfl\n\n"+
 "#print axioms seed24_mem\n#print axioms empty45\n");
 let body="private theorem crop_extended_guard (s n : Nat) (Q : List Nat)\n";
 body+="    (hlen : n+1≤Q.length)\n";
 body+="    (h : Terminal22TenOneEightEighteenNextColumn.extendedGuard s (Q.take (n+1))=true) :\n";
 body+="    targetGuard s (Q.take n)=true := by\n";
 body+="  have plen : (Q.take (n+1)).length=n+1 := by\n    rw [List.length_take,Nat.min_eq_left hlen]\n";
 body+="  change Terminal22TenOneTwoSevenCut.targetGuard s\n    ((Q.take (n+1)).take ((Q.take (n+1)).length-1))=true at h\n";
 body+="  rw [plen] at h\n  change Terminal22TenOneTwoSevenCut.targetGuard s (Q.take n)=true\n";
 body+="  simpa only [Nat.add_sub_cancel,List.take_take,\n    Nat.min_eq_left (by omega : n≤n+1)] using h\n\n";
 body+="private theorem caps_crop_extended_guard\n";
 body+="    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n";
 body+="    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)\n";
 body+="    (s n : Nat) (hs : s≤53) (hw : n+1≤width)\n";
 body+="    (h : Terminal22TenOneEightEighteenNextColumn.extendedGuard s\n      ((rows.getD (b+s) []).take (n+1))=true) :\n";
 body+="    targetGuard s ((rows.getD (b+s) []).take n)=true := by\n";
 body+="  have ht : b+s<240 := by\n    rcases hb with rfl | rfl | rfl <;> omega\n";
 body+="  have hlen := (caps_head_data width rows hc (b+s) ht).source_length\n";
 body+="  exact crop_extended_guard s n (rows.getD (b+s) []) (by omega) h\n\n";
 body+="/-- The same actual phase24 prefix is excluded by the complete saved\n";
 body+="24..45 certificate. The actual phase27 and phase36 facts remain explicit. -/\n";
 body+="theorem caps_seed24_impossible\n";
 body+="    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n";
 body+="    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw13 : 13≤width)\n";
 body+="    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])\n";
 body+="    (h36 : (rows.getD (b+36) []).getD 4 0=13)\n";
 body+="    (h24 : (rows.getD (b+24) []).take 12=seed24) : False := by\n";
 body+="  let Q (s : Nat) := rows.getD (b+s) []\n";
 body+="  have guards := PersistentColumnActualGuards.caps_persistent_one_column_guards\n    width rows hc b hb hw13 h27 h36\n";
 body+="  rcases guards with ⟨"+Array.from({length:31},(_,i)=>"g"+(i+23)).join(",")+"⟩\n";
 body+="  have m24 : (Q 24).take 12∈pAt24 := h24.symm ▸ seed24_mem\n";
 for(let p=24;p<45;p++){
 let n=depths.get(p),m=depths.get(p+1);
 body+=`  have guard${p+1} : targetGuard ${p+1} ((Q ${p+1}).take ${m})=true :=\n`;
 body+=`    caps_crop_extended_guard width rows hc b hb ${p+1} ${m} (by decide) (by omega) g${p+1}\n`;
 body+=`  have m${p+1} := caps_tree_forward_mem width rows hc b hb ${p} (by decide) ${n}\n`;
 body+=`    (by decide) (by omega) pAt${p} pTree${p+1} (targetGuard ${p+1}) m${p} guard${p+1} step${p}\n`;
 body+=`  change (Q ${p+1}).take ${m}∈pAt${p+1} at m${p+1}\n`;
 }
 body+="  simpa only [empty45,List.not_mem_nil] using m45\n\n#print axioms caps_seed24_impossible\n";
 module("Actual",[N+"Finite","PersistentColumnActualGuards"],body);
 const index={schema:"p196-selected220-code-branch-source-index-v1",namespace:NS,sources,build_order:sources.map(x=>x.module),source_count:sources.length,print_count:sources.reduce((a,r)=>a+r.axiom_commands.length,0),selection:saved.pin,query_calls:0,model_calls:0,Lean_calls:0,status:"AUTHOR_SOURCE_PENDING_INDEPENDENT_PEER"};
 const indexText=JSON.stringify(index,null,2)+"\n";
 const partsText=JSON.stringify({parts,rows:340,both_bit_obligations:680,explicit_right_append_association:true,status:"NOT_INVOKED"},null,2)+"\n";
 const treesText=JSON.stringify({records:trees,first_empty_phase:45,all_nonempty_lengths_matched_exact_guard_type:true},null,2)+"\n";
 if(H.pin(indexText).git_blob!=="66e32f428eb32ebcb14a3aeb93e1079e8bbbbbb8")throw Error("original46 index mismatch "+JSON.stringify(H.pin(indexText)));
 if(H.pin(partsText).git_blob!=="37e067f7e0588759f9d939802d9dd09357c64068")throw Error("parts mismatch");
 if(H.pin(treesText).git_blob!=="2cfade2895e6e626e19e738f275063dca19b1e9d")throw Error("trees mismatch");
 return {texts,index,indexText,partsText,treesText,counts:{sources:sources.length,prints:index.print_count,parts:parts.length},recovery:"Pure text reserialization; exact original index, partition, and tree pin equality; no recurrence or Lean evaluation."};
})
