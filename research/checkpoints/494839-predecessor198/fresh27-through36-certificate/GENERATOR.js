/* Literal source generation from the published once-only result; no transition, guard, membership, classifier or solver call. */
function generateFresh27Certificate(original){
 const prefix="P196.W20ScalarT240.Terminal22Selected16FreshResidual27Through36";
 const ns="W20ScalarT240.Terminal22Selected16FreshResidual27Through36";
 const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 const lit=q=>"["+q.join(",")+"]";
 const list=qs=>"[\n"+qs.map(q=>"  "+lit(q)).join(",\n")+"\n]";
 const tree=qs=>{if(!qs.length)return ".empty";const m=Math.floor(qs.length/2);return "(.node "+tree(qs.slice(0,m))+" "+lit(qs[m])+" "+tree(qs.slice(m+1))+")";};
 const rows={},bindings=[],nodes=new Map(original.nodes.map(n=>[n.id,n]));
 for(const layer of original.layers){
  const selected=layer.node_ids.map(id=>nodes.get(id)).slice().sort((a,b)=>cmp(a.prefix,b.prefix));
  rows[layer.phase]=selected.map(n=>n.prefix);
  bindings.push({phase:layer.phase,source_node_ids:layer.node_ids,sorted_node_ids:selected.map(n=>n.id),rows:rows[layer.phase],context_ids:selected.map(n=>n.context_ids)});
 }
 const files=[];
 const header=imports=>imports.map(m=>"import "+m).join("\n")+
 "\n\nnamespace "+ns+"\nopen ExceptionalPrefix JointChargeSupport PrefixTreeMembership PrefixTreeForest\nopen Terminal22Preimage171Earlier\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 10000\n\n";
 const finish=(text,prints)=>text+"\n"+prints.map(n=>"#print axioms "+n).join("\n")+"\nend "+ns+"\n";
 const add=(suffix,text,prints)=>files.push({module:prefix+suffix,path:"source/P196/W20ScalarT240/Terminal22Selected16FreshResidual27Through36"+suffix+".lean.txt",text:finish(text,prints),prints:prints.map(n=>ns+"."+n)});
 let literal=header(["P196.W20ScalarT240.PrefixTreeForest","P196.W20ScalarT240.Terminal22Selected16ResidualThrough36Guards"]);
 literal+="/-- Literal layers copied from the complete once-only saved graph. Sorting changes only their presentation; original node/context joins are retained separately. -/\n";
 const literalPrints=[];
 for(let s=27;s<=36;s++){
  literal+="def rows"+s+" : List (List Nat) := "+list(rows[s])+"\n\n";
  literal+="def tree"+s+" : PrefixTree := "+tree(rows[s])+"\n\n";
  literal+="theorem forest_rows"+s+" : forestMembers (.leaf tree"+s+")=rows"+s+" := by\n  rfl\n\n";
  literalPrints.push("forest_rows"+s);
 }
 literal+="theorem terminal_rows_count : rows36.length=55 := by\n  decide\n";
 literalPrints.push("terminal_rows_count");
 add("Literals",literal,literalPrints);
 const partitions=[];
 for(let s=27;s<=35;s++){
  let src=header([prefix+"Literals"]);const prints=[],parts=[];
  for(let j=0;j<rows[s].length;j+=16){
   const k=j/16,n="part"+s+"_"+k,qs=rows[s].slice(j,j+16);parts.push(n);
   src+="def "+n+" : List (List Nat) := "+list(qs)+"\n\n";
   src+="theorem "+n+"_ok :\n    forestStepClaim "+s+" "+n+" (.leaf tree"+(s+1)+") (oneGuard "+(s+1)+") := by\n  unfold forestStepClaim\n  decide +kernel\n\n";
   prints.push(n+"_ok");
   partitions.push({phase:s,name:n,offset:j,rows:qs,node_ids:bindings.find(x=>x.phase===s).sorted_node_ids.slice(j,j+16),inlets:[0,1],target_phase:s+1,guard:"oneGuard "+(s+1),proof_status:"NOT_INVOKED"});
  }
  const append=parts.reduceRight((acc,n)=>acc? n+" ++ ("+acc+")":n,"");
  src+="theorem source_rows"+s+" : rows"+s+"="+append+" := by\n  rfl\n\n";prints.push("source_rows"+s);
  const compose=(start)=>start===parts.length-1?parts[start]+"_ok":
   "(append_sources "+s+" "+parts[start]+" ("+parts.slice(start+1).reduceRight((acc,n)=>acc?n+" ++ ("+acc+")":n,"")+") (.leaf tree"+(s+1)+") (oneGuard "+(s+1)+")\n    "+parts[start]+"_ok "+compose(start+1)+")";
  src+="theorem step"+s+" :\n    forestStepClaim "+s+" rows"+s+" (.leaf tree"+(s+1)+") (oneGuard "+(s+1)+") := by\n  rw [source_rows"+s+"]\n  exact "+compose(0)+"\n";
  prints.push("step"+s);add("Step"+s,src,prints);
 }
 let finite=header([prefix+"Consumer",...Array.from({length:9},(_,i)=>prefix+"Step"+(27+i))]);
 finite+="def savedForest : Nat → Forest\n"+Array.from({length:10},(_,i)=>"  | "+(27+i)+" => .leaf tree"+(27+i)).join("\n")+"\n  | _ => .leaf .empty\n\n";
 finite+="theorem seed_rows : seedRows=rows27 := by\n  rfl\n\n";
 finite+="/-- A concrete instance of the retained conditional certificate. Each leaf is a complete implication over both Fin2 inlets, the full physical edge and the full original guard. -/\n";
 finite+="def savedCertificate : Certificate := {\n  forest := savedForest\n  seed_cover := by\n    intro q h\n    change q∈forestMembers (.leaf tree27)\n    rw [forest_rows27]\n    simpa only [seed_rows] using h\n  steps := by\n    intro s hlo hhi\n    have hs : "+Array.from({length:9},(_,i)=>"s="+(27+i)).join(" ∨ ")+" := by omega\n    rcases hs with "+Array.from({length:9},()=>"rfl").join(" | ")+"\n";
 for(let s=27;s<=35;s++)finite+="    · change forestStepClaim "+s+" (forestMembers (.leaf tree"+s+")) (.leaf tree"+(s+1)+") (oneGuard "+(s+1)+")\n      rw [forest_rows"+s+"]\n      exact step"+s+"\n";
 finite+="}\n";add("Finite",finite,["seed_rows","savedCertificate"]);
 let actual=header([prefix+"Finite"]);
 actual+="/-- The SAME actual phase27 entry reaches one of the55 exact saved phase36 rows. No emptiness or provider premise is introduced. -/\n";
 actual+="theorem caps_endpoint36\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)\n    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])\n    (h36 : (rows.getD (b+36) []).getD 4 0=13)\n    (hentry : (rows.getD (b+27) []).take 12∈seedRows) :\n    (rows.getD (b+36) []).take 10∈rows36 := by\n  have endpoint := caps_certificate_endpoint savedCertificate\n    width rows hc b hb hw15 h27 h36 hentry\n  change (rows.getD (b+36) []).take 10∈forestMembers (.leaf tree36) at endpoint\n  simpa only [forest_rows36] using endpoint\n\n";
 actual+="/-- Preserve the full residual24 context, the actual Fin8 value and its SAME-row packed-carry equation. Both saved roots survive; the conclusion is only a55-row cover. -/\n";
 actual+="theorem caps_residual24_endpoint36\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)\n    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])\n    (h36 : (rows.getD (b+36) []).getD 4 0=13)\n    (code : Fin 8)\n    (hcode : code.val=\n      highCarry (b+22) (rows.getD (b+22) []) 12+\n        2*highCarry (b+23) (rows.getD (b+23) []) 12+\n        4*highCarry (b+24) (rows.getD (b+24) []) 12)\n    (hremaining : code.val/2=1)\n    (hsrc : (rows.getD (b+24) []).take 15 ∈\n      Terminal22Selected16FreshPhase23Code1Residual.residual24Rows) :\n    (rows.getD (b+36) []).take 10∈rows36 := by\n  have endpoint := caps_residual24_certificate_endpoint savedCertificate\n    width rows hc b hb hw15 h27 h36 code hcode hremaining hsrc\n  change (rows.getD (b+36) []).take 10∈forestMembers (.leaf tree36) at endpoint\n  simpa only [forest_rows36] using endpoint\n";
 add("Actual",actual,["caps_endpoint36","caps_residual24_endpoint36"]);
 return {files,bindings,partitions,rows,source_result:"575116c2000b356da641de7e17301fb1ae36bf11",generation:"LITERAL_COPY_SORT_AND_SOURCE_CONSTRUCTION_ONLY_NO_PREDICATE_CALL"};
}
