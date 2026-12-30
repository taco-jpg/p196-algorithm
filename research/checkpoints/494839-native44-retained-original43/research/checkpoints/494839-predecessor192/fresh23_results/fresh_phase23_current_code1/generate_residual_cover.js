function generateFreshPhase23ResidualSources(input,result,conditionalDeclarations) {
 const require=(v,m)=>{if(!v)throw Error(m)};
 require(input.scope.phase===23&&input.scope.current_remaining_code===1&&input.source_rows.length===1483,"frozen input");
 require(result.outcome==="COMPLETE"&&result.counts.obligations===2966&&result.counts.missing===67&&result.claim_holds===false,"original failed broad cover");
 const byRow=new Map();
 for(const ordinal of result.missing_target_ordinals){
  const t=result.traces[ordinal];
  require(t.ordinal===ordinal&&t.antecedent===true&&t.implication===false,"exact missing trace");
  require(!t.membership.one&&!t.membership.two&&!t.membership.three,"exact absent providers");
  const key=JSON.stringify(t.target);if(!byRow.has(key))byRow.set(key,{row:t.target.slice(),trace_ordinals:[],source_indices:[],inlets:[]});
  const r=byRow.get(key);r.trace_ordinals.push(ordinal);r.source_indices.push(t.source_index);r.inlets.push(t.inward);
 }
 const compare=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length};
 const residual=[...byRow.values()].sort((a,b)=>compare(a.row,b.row)),rows=residual.map(r=>r.row);
 require(rows.length===54&&rows.every(r=>r.length===15&&r.every(x=>Number.isInteger(x)&&0<=x&&x<=18)),"exact54 full targets");
 const rowText=q=>"["+q.join(",")+"]";
 function tree(rs){if(rs.length===0)return".empty";const m=Math.floor(rs.length/2);return"(.node "+tree(rs.slice(0,m))+" "+rowText(rs[m])+" "+tree(rs.slice(m+1))+")";}
 const stem="Terminal22Selected16FreshPhase23Code1Residual",ns="W20ScalarT240."+stem;
 const partName=i=>"part"+String(i).padStart(2,"0"),rowName=i=>"sourcePart"+String(i).padStart(2,"0"),label=i=>"h"+String(i).padStart(2,"0"),chunks=[];
 for(let start=0;start<input.source_rows.length;start+=32)chunks.push(input.source_rows.slice(start,start+32));
 require(chunks.length===47,"47 fixed source parts");
 const header="\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixTreeMembership PrefixTreeForest\nopen ActualGuardedTripleForests Terminal22Preimage171Earlier Terminal22Selected220Early\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 10000\n\n",tail="\nend "+ns+"\n";
 const sources=[],add=(suffix,text)=>sources.push({module:"P196.W20ScalarT240."+stem+suffix,path:"source/P196/W20ScalarT240/"+stem+suffix+".lean.txt",text,status:"SOURCE_ONLY_NOT_INVOKED"});
 let defs="import P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees23\nimport P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees24\nimport P196.W20ScalarT240.Terminal22Preimage171EarlierTree24\nimport P196.W20ScalarT240.ActualGuardedTripleForests\n"+header;
 defs+="/-- Exactly the54 distinct phase24 targets from the67 saved missing traces.\nNo negative, live, or actual-cap classification is asserted for these rows. -/\ndef residual24Rows : List (List Nat) :=\n  [\n"+rows.map(r=>"    "+rowText(r)).join(",\n")+"\n  ]\n\n";
 defs+="def residual24Tree : PrefixTree :=\n  "+tree(rows)+"\n\n";
 defs+="def threeTarget24 : Forest :=\n  .join (.leaf Terminal22Selected16Fresh.forced24_0Tree) (.leaf residual24Tree)\n\n";
 defs+="def stepClaim (srcs : List (List Nat)) : Prop :=\n  guardedTripleForestStepClaim 23 srcs\n    Terminal22Preimage171Earlier.oneTree24\n    Terminal22Preimage171Earlier.twoTree24 threeTarget24\n    (gateThree 1) (oneGuard 24)\n\n";
 defs+="def CorrectedCertificate : Prop :=\n  stepClaim Terminal22Selected16Fresh.forced23_1At\n\n";
 for(let i=0;i<chunks.length;i++)defs+="def "+rowName(i)+" : List (List Nat) :=\n  [\n"+chunks[i].map(q=>"    "+rowText(q)).join(",\n")+"\n  ]\n\n";
 add("Defs",defs+tail);
 let parts="import P196.W20ScalarT240."+stem+"Defs\n"+header;
 for(let i=0;i<chunks.length;i++)parts+="theorem "+partName(i)+" : stepClaim "+rowName(i)+" := by\n  unfold stepClaim guardedTripleForestStepClaim\n  decide +kernel\n\n";
 for(let i=0;i<chunks.length;i++)parts+="#print axioms "+partName(i)+"\n";
 add("Parts",parts+tail);
 const concat=i=>i===chunks.length-1?rowName(i):"("+rowName(i)+" ++ "+concat(i+1)+")";
 let finite="import P196.W20ScalarT240."+stem+"Parts\n"+header;
 finite+="theorem members_residual24Tree : members residual24Tree=residual24Rows := by\n  rfl\n\n";
 finite+="theorem source_partition : Terminal22Selected16Fresh.forced23_1At =\n    "+concat(0)+" := by\n  rfl\n\n";
 finite+="theorem all_sources : stepClaim Terminal22Selected16Fresh.forced23_1At := by\n";
 finite+="  have "+label(chunks.length-1)+" : stepClaim "+rowName(chunks.length-1)+" := "+partName(chunks.length-1)+"\n";
 for(let i=chunks.length-2;i>=0;i--)finite+="  have "+label(i)+" : stepClaim "+concat(i)+" :=\n    append_guarded_triple_sources 23 "+rowName(i)+" "+concat(i+1)+"\n      Terminal22Preimage171Earlier.oneTree24\n      Terminal22Preimage171Earlier.twoTree24 threeTarget24\n      (gateThree 1) (oneGuard 24) "+partName(i)+" "+label(i+1)+"\n";
 finite+="  simpa only [source_partition] using h00\n\n";
 finite+="theorem corrected_certificate : CorrectedCertificate := by\n  exact all_sources\n\n";
 finite+="#print axioms members_residual24Tree\n#print axioms source_partition\n#print axioms all_sources\n#print axioms corrected_certificate\n";
 add("Finite",finite+tail);
 let actual="import P196.W20ScalarT240."+stem+"Finite\nimport P196.W20ScalarT240.ActualPackedCarryGates\nimport P196.W20ScalarT240.PersistentColumnActualGuards\nimport P196.W20ScalarT240.Terminal22Selected16FreshCode3Actual\n"+header.replace("open ExceptionalPrefix PrefixTreeMembership","open ExceptionalPrefix JointChargeSupport PrefixTreeMembership").replace("open ActualGuardedTripleForests Terminal22Preimage171Earlier Terminal22Selected220Early","open ActualGuardedTripleForests Terminal22Preimage171Earlier Terminal22Selected220Early\nopen Selected220CarryGateSchedule");
 function actualType(oldName,newName){
  const d=conditionalDeclarations.find(r=>r.name===oldName);require(!!d,"conditional type");
  const end="      members Terminal22Selected16Fresh.forced24_0Tree";
  require(d.type.includes(end),"exact final Fresh alternative");
  return d.type.replace("theorem "+oldName,"theorem "+newName).replace("    (hcertificate : Certificate)\n","").replace(end,end+" ∨\n    (rows.getD (b+24) []).take 15 ∈ residual24Rows");
 }
 actual+="/-- Corrected cover on the same actual rows/code. The residual branch\nis an explicit unresolved provider, not an exclusion or cap witness. -/\n";
 actual+=actualType("caps_step23_of_certificate","caps_step23_to_cover")+" := by\n";
 actual+="  have gates := caps_packed_future_gates width rows hc b hb hw15 code hcode\n";
 actual+="  have hbit : (code.val/2)%2=1 := by omega\n";
 actual+="  have hgate : gateThree 1 ((rows.getD (b+23) []).take 15)\n      (highCarry (b+23) (rows.getD (b+23) []) 15)=true := by\n    simpa only [hbit] using gates.2.1.2.2\n";
 actual+="  have guards := PersistentColumnActualGuards.caps_persistent_one_column_guards\n    width rows hc b hb (by omega) h27 h36\n";
 actual+="  have moved := caps_guarded_triple_forests_forward_mem width rows hc b hb\n    23 (by decide) 15 (by decide) hw15\n    Terminal22Selected16Fresh.forced23_1At\n    Terminal22Preimage171Earlier.oneTree24\n    Terminal22Preimage171Earlier.twoTree24 threeTarget24\n    (gateThree 1) (oneGuard 24) hsrc hgate guards.2.1 corrected_certificate\n";
 actual+="  rcases moved with hOne | hTwo | hThird\n  · exact Or.inl hOne\n  · exact Or.inr (Or.inl hTwo)\n  · have split : (rows.getD (b+24) []).take 15 ∈\n        members Terminal22Selected16Fresh.forced24_0Tree ∨\n        (rows.getD (b+24) []).take 15 ∈ members residual24Tree := by\n      simpa only [threeTarget24,forestMembers,List.mem_append] using hThird\n    rcases split with hFresh | hResidual\n    · exact Or.inr (Or.inr (Or.inl hFresh))\n    · exact Or.inr (Or.inr (Or.inr (by\n        simpa only [members_residual24Tree] using hResidual)))\n\n";
 actual+=actualType("caps_code3_to_phase24_of_certificate","caps_code3_to_phase24_cover")+" := by\n";
 actual+="  have h23 := Terminal22Selected16FreshCode3Actual.caps_step22_to_fresh23\n    width rows hc b hb hw15 h27 h36 code hcode hthree hsrc\n";
 actual+="  exact caps_step23_to_cover width rows hc b hb hw15 h27 h36\n    code hcode (by omega) h23\n\n";
 actual+="#print axioms caps_step23_to_cover\n#print axioms caps_code3_to_phase24_cover\n";
 add("Actual",actual+tail);
 return {sources,parts:chunks.map((rs,i)=>({index:i,name:partName(i),source_rows:rowName(i),start:32*i,end:32*i+rs.length,rows:rs,both_inlet_obligations:2*rs.length})),
 residual_targets:residual,counts:{sources:4,source_rows:1483,inlet_obligations:2966,parts:47,residual_rows:54,missing_traces:67,prints:53},
 qualification:"Pure source serialization from unchanged original traces; no transition or old/new tree-membership predicate rerun. All Lean sources remain NOT_INVOKED."};
}
