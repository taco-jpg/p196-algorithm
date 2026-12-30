function generateFreshPhase23Code1Sources(input, result, conditionalDeclarations) {
 const require=(v,m)=>{if(!v)throw Error(m)};
 require(input.scope.phase===23&&input.scope.current_remaining_code===1&&input.source_rows.length===1483,"exact new input scope");
 require(result.outcome==="COMPLETE"&&result.claim_holds===true&&result.counts.obligations===2966&&result.counts.missing===0,"complete original implication result required");
 require(result.traces.length===2966&&result.missing_target_ordinals.length===0,"complete retained pair trace");
 for(let i=0;i<result.traces.length;i++){
  const t=result.traces[i];
  require(t.ordinal===i&&t.source_index===Math.floor(i/2)&&t.inward===i%2,"exact pair provenance");
  require(JSON.stringify(t.source)===JSON.stringify(input.source_rows[t.source_index])&&t.implication===true,"exact saved source/implication");
 }
 const stem="Terminal22Selected16FreshPhase23Code1",namespace="W20ScalarT240."+stem+"Finite";
 const partName=i=>"part"+String(i).padStart(2,"0"),rowName=i=>"sourcePart"+String(i).padStart(2,"0"),label=i=>"h"+String(i).padStart(2,"0");
 const rowText=q=>"["+q.join(",")+"]",records=[],chunks=[];
 const head=()=>"\nnamespace "+namespace+"\nopen ExceptionalPrefix PrefixTreeMembership PrefixTreeForest\nopen ActualGuardedTripleForests Terminal22Preimage171Earlier Terminal22Selected220Early\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 10000\n\n";
 const tail="\nend "+namespace+"\n";
 const add=(suffix,content)=>records.push({module:"P196.W20ScalarT240."+stem+suffix,path:"source/P196/W20ScalarT240/"+stem+suffix+".lean.txt",text:content,status:"SOURCE_ONLY_NOT_INVOKED"});
 for(let start=0;start<input.source_rows.length;start+=32)chunks.push(input.source_rows.slice(start,start+32));
 require(chunks.length===47,"exact 47 partitions");
 let defs="import P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees23\nimport P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees24\nimport P196.W20ScalarT240.Terminal22Preimage171EarlierTree24\nimport P196.W20ScalarT240.ActualGuardedTripleForests\n"+head();
 defs+="def stepClaim (srcs : List (List Nat)) : Prop :=\n  guardedTripleForestStepClaim 23 srcs\n    Terminal22Preimage171Earlier.oneTree24\n    Terminal22Preimage171Earlier.twoTree24\n    (.leaf Terminal22Selected16Fresh.forced24_0Tree)\n    (gateThree 1) (oneGuard 24)\n\n";
 for(let i=0;i<chunks.length;i++)defs+="def "+rowName(i)+" : List (List Nat) :=\n  [\n"+chunks[i].map(q=>"    "+rowText(q)).join(",\n")+"\n  ]\n\n";
 add("Defs",defs+tail);
 let parts="import P196.W20ScalarT240."+stem+"Defs\n"+head();
 for(let i=0;i<chunks.length;i++)parts+="theorem "+partName(i)+" : stepClaim "+rowName(i)+" := by\n  unfold stepClaim guardedTripleForestStepClaim\n  decide +kernel\n\n";
 for(let i=0;i<chunks.length;i++)parts+="#print axioms "+partName(i)+"\n";
 add("Parts",parts+tail);
 const concat=i=>i===chunks.length-1?rowName(i):"("+rowName(i)+" ++ "+concat(i+1)+")";
 let finite="import P196.W20ScalarT240."+stem+"Parts\nimport P196.W20ScalarT240."+stem+"Step\n"+head();
 finite+="theorem source_partition : Terminal22Selected16Fresh.forced23_1At =\n    "+concat(0)+" := by\n  rfl\n\n";
 finite+="theorem all_sources : stepClaim Terminal22Selected16Fresh.forced23_1At := by\n";
 finite+="  have "+label(chunks.length-1)+" : stepClaim "+rowName(chunks.length-1)+" := "+partName(chunks.length-1)+"\n";
 for(let i=chunks.length-2;i>=0;i--)finite+="  have "+label(i)+" : stepClaim "+concat(i)+" :=\n    append_guarded_triple_sources 23 "+rowName(i)+" "+concat(i+1)+"\n      Terminal22Preimage171Earlier.oneTree24\n      Terminal22Preimage171Earlier.twoTree24\n      (.leaf Terminal22Selected16Fresh.forced24_0Tree)\n      (gateThree 1) (oneGuard 24) "+partName(i)+" "+label(i+1)+"\n";
 finite+="  simpa only [source_partition] using h00\n\n";
 finite+="theorem certificate : "+stem+"Step.Certificate := by\n  exact all_sources\n\n";
 finite+="#print axioms source_partition\n#print axioms all_sources\n#print axioms certificate\n";
 add("Finite",finite+tail);
 const actualNs="W20ScalarT240."+stem+"Actual";
 let actual="import P196.W20ScalarT240."+stem+"Finite\n\nnamespace "+actualNs+"\nopen ExceptionalPrefix JointChargeSupport PrefixTreeMembership PrefixTreeForest\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 10000\n\n";
 for(const [oldName,newName,actualCondition]of [
  ["caps_step23_of_certificate","caps_step23","hremaining"],
  ["caps_code3_to_phase24_of_certificate","caps_code3_to_phase24","hthree"]
 ]){
  const d=conditionalDeclarations.find(r=>r.name===oldName);
  require(!!d&&d.type.includes("    (hcertificate : Certificate)\n"),"exact conditional declaration");
  const type=d.type.replace("theorem "+oldName,"theorem "+newName).replace("    (hcertificate : Certificate)\n","");
  actual+=type+" := by\n  exact "+stem+"Step."+oldName+"\n    width rows hc b hb hw15 h27 h36 code hcode "+actualCondition+"\n    "+stem+"Finite.certificate hsrc\n\n";
 }
 actual+="#print axioms caps_step23\n#print axioms caps_code3_to_phase24\nend "+actualNs+"\n";
 add("Actual",actual);
 return {sources:records,partitions:chunks.map((rows,i)=>({index:i,name:partName(i),source_rows:rowName(i),start:32*i,end:32*i+rows.length,rows,both_inlet_obligations:2*rows.length})),
 counts:{sources:4,parts:47,source_rows:1483,both_inlet_obligations:2966,prints:52},
 qualification:"Source generated only from complete original fixed result; all generated Lean bodies remain NOT_INVOKED. No transition/gate/membership predicate is evaluated by this generator."};
}
