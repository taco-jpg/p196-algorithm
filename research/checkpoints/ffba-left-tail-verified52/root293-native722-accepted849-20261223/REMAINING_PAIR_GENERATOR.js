function generateRemainingEndpointCertificates(input,prior) {
function planRemainingEndpointSources(input,prior){
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const nodeKey=n=>JSON.stringify(n.slice(0,7));
 const edgeKey=n=>JSON.stringify([n[0][0],...n.slice(1,7)]);
 const stemKey=n=>JSON.stringify([n[0].slice(0,-2),...n.slice(1,7)]);
 const edgeTriples=n=>n[7].map(e=>e.slice(0,3));
 const oldNodes=new Map(),oldEdges=new Map();
 for(const rec of prior.nodes){
  const key=nodeKey(rec.node);
  if(!oldNodes.has(key))oldNodes.set(key,{...rec,key,rows:"UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedRows_"+rec.id,cover:"UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_"+rec.id,kind:"prior"});
  if(rec.node[0].length&&!oldEdges.has(edgeKey(rec.node)))oldEdges.set(edgeKey(rec.node),{key:edgeKey(rec.node),header:[rec.node[0][0],...rec.node.slice(1,7)],edges:edgeTriples(rec.node),theorem:"UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_"+rec.id,kind:"prior"});
 }
 const allEdges=new Map(),tailNodes=new Map(),groups=new Map();
 for(const c of input.cases){
  const byId=new Map(c.nodes.map(rec=>[rec.id,rec.node])),prefix=c.query.Y.slice(0,8),gkey=JSON.stringify(prefix);
  if(!groups.has(gkey))groups.set(gkey,{prefix,cases:[],nodes:new Map(),tailStates:new Set()});
  const g=groups.get(gkey);g.cases.push(c.index);
  for(const rec of c.nodes){
   const n=rec.node,children=n[7].map(e=>({edge:e.slice(0,3),aligned_cell:e[3],child_key:nodeKey(byId.get(e[4])),child_state:byId.get(e[4]).slice(2,7),child_stem:byId.get(e[4])[0].length>2?stemKey(byId.get(e[4])):null}));
   if(n[0].length){
    const k=edgeKey(n),candidate={key:k,header:[n[0][0],...n.slice(1,7)],edges:edgeTriples(n),origins:[{case_index:c.index,node_id:rec.id}]};
    const existing=allEdges.get(k)??oldEdges.get(k);
    if(existing&&!same(existing.edges,candidate.edges))throw Error("Conflicting saved local equations");
    if(!allEdges.has(k))allEdges.set(k,oldEdges.has(k)?{...oldEdges.get(k),origins:candidate.origins}:candidate);
    else allEdges.get(k).origins.push(...candidate.origins);
   }
   if(n[0].length<=2){
    const k=nodeKey(n),candidate={key:k,header:n.slice(0,7),children,source_node:rec,origins:[{case_index:c.index,node_id:rec.id}]};
    if(tailNodes.has(k)){
     if(!same(tailNodes.get(k).children,children))throw Error("Conflicting saved tail graph");
     tailNodes.get(k).origins.push(...candidate.origins);
    }else tailNodes.set(k,oldNodes.has(k)?{...candidate,prior:oldNodes.get(k)}:candidate);
   }else{
    const k=stemKey(n),candidate={key:k,prefix:n[0].slice(0,-2),ports:n.slice(2,7),seed:n[1],edge_key:edgeKey(n),children:children.map(x=>({edge:x.edge,aligned_cell:x.aligned_cell,child_state:x.child_state,child_stem:x.child_stem})),origins:[{case_index:c.index,node_id:rec.id}]};
    if(g.nodes.has(k)){
     if(!same(g.nodes.get(k).children,candidate.children))throw Error("Conflicting arbitrary-tail stem");
     g.nodes.get(k).origins.push(...candidate.origins);
    }else g.nodes.set(k,candidate);
    for(const child of candidate.children)if(child.child_stem===null)g.tailStates.add(JSON.stringify(child.child_state));
   }
  }
 }
 const allNewEdges=[...allEdges.values()].filter(x=>x.kind!=="prior").sort((a,b)=>a.key.localeCompare(b.key));
 const edgeBatches=[];
 for(let start=0;start<allNewEdges.length;start+=128){
  const bi=edgeBatches.length+1,namespace="ClosingSavedEndpointRestrictionLocal"+String(bi).padStart(2,"0"),module="P196.UniformCapLeftTailDynamics.RootEight"+namespace;
  const entries=allNewEdges.slice(start,start+128).map((x,j)=>({...x,index:start+j,namespace,module,theorem:"UniformCapLeftTailDynamics."+namespace+".localEdges_"+String(start+j).padStart(4,"0")}));
  edgeBatches.push({namespace,module,entries});for(const x of entries)allEdges.set(x.key,x);
 }
 const tails=[...tailNodes.values()].sort((a,b)=>a.header[0].length-b.header[0].length||a.key.localeCompare(b.key)),tailBatches=[];
 const fresh=tails.filter(x=>!x.prior);
 for(let start=0;start<fresh.length;start+=112){
  const bi=tailBatches.length+1,namespace="ClosingSavedEndpointRestrictionTail"+String(bi).padStart(2,"0"),module="P196.UniformCapLeftTailDynamics.RootEight"+namespace;
  const entries=fresh.slice(start,start+112).map((x,j)=>({...x,index:start+j,namespace,module,rows:"UniformCapLeftTailDynamics."+namespace+".tailRows_"+String(start+j).padStart(4,"0"),cover:"UniformCapLeftTailDynamics."+namespace+".tailCover_"+String(start+j).padStart(4,"0")}));
  tailBatches.push({namespace,module,entries});for(const x of entries)tailNodes.set(x.key,x);
 }
 for(const [k,x] of tailNodes)if(x.prior)tailNodes.set(k,{...x,rows:x.prior.rows,cover:x.prior.cover});
 const groupPlans=[...groups.values()].map((g,idx)=>{
  const namespace="ClosingSavedEndpointRestrictionFamily"+String(idx+1).padStart(2,"0"),module="P196.UniformCapLeftTailDynamics.RootEight"+namespace;
  const nodes=[...g.nodes.values()].sort((a,b)=>a.prefix.length-b.prefix.length||a.key.localeCompare(b.key)).map((x,j)=>({...x,index:j,rows:"stemRows_"+String(j).padStart(3,"0"),cover:"stemCover_"+String(j).padStart(3,"0")}));
  const states=[...g.tailStates].sort().map(JSON.parse);
  for(const ci of g.cases){const c=input.cases.find(x=>x.index===ci),byKey=new Map(c.nodes.map(x=>[nodeKey(x.node),x]));for(const st of states)if(!byKey.has(JSON.stringify([c.query.Y.slice(8),[],...st])))throw Error("Missing recorded two-cell tail state");}
  return{namespace,module,prefix:g.prefix,cases:g.cases,nodes,tailStates:states};
 });
 return{schema:"p196-remaining-endpoint-shared-source-plan/v1",input_identity:null,previous_pair37_identity:null,shared_module:"P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionShared",edgeBatches,tailBatches,groups:groupPlans,edges:[...allEdges.values()],tails:[...tailNodes.values()],counts:{cases:input.cases.length,new_local_equations:allNewEdges.length,reused_local_equations:[...allEdges.values()].filter(x=>x.kind==="prior").length,new_two_cell_nodes:fresh.length,reused_two_cell_nodes:tails.length-fresh.length,arbitrary_tail_stem_bodies:groupPlans.reduce((s,g)=>s+g.nodes.length,0),families:groupPlans.length}};
}

function remainingCertificateUtilities(){
 const nat=n=>{if(!Number.isSafeInteger(n)||n<0)throw Error("Invalid saved natural");return String(n);};
 const list=xs=>"["+xs.map(nat).join(",")+"]",tuple=xs=>"("+xs.map(nat).join(",")+")";
 const row=r=>"("+list(r[0])+","+nat(r[1])+","+nat(r[2])+")",rowList=rs=>"["+rs.map(row).join(",")+"]";
 const local=fq=>fq.split(".").pop(),union=xs=>xs.length?xs.join(" ++ "):"[]";
 function lift(j,n,h){if(n===1)return h;if(j===0)return "List.mem_append.mpr (Or.inl "+h+")";return "List.mem_append.mpr (Or.inr ("+lift(j-1,n-1,h)+"))";}
 function header(imports,namespace,description){return imports.map(m=>"import "+m).join("\n")+"\n\n/-! "+description+"\nSOURCE_ONLY_NATIVE_PENDING. -/\nnamespace UniformCapLeftTailDynamics\nopen N152CarrySeparation N152CarrySeparation.NeutralRunInverse\nopen CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage\nopen CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds\nopen ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix\nopen ClosingTailShortLongCover ClosingTailFiniteCover ClosingSyntheticTenFilteredCover\nopen ClosingOriginalOneEndpointCompatibility ClosingOriginalEndpointFiniteCover\nopen ClosingTerminalFilteredCoverage ClosingSavedEndpointRestrictionShared\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\nnamespace "+namespace+"\n\n";}
 function finish(source,namespace,audits){return source+"end "+namespace+"\nend UniformCapLeftTailDynamics\n\n"+audits.map(n=>"#print axioms UniformCapLeftTailDynamics."+namespace+"."+n).join("\n")+"\n";}
 return{nat,list,tuple,row,rowList,local,union,lift,header,finish};
}

function buildRemainingLocalAndTailSources(plan,U){
 const {nat,list,tuple,local,union,lift,header,finish}=U;
 const edges=new Map(plan.edges.map(e=>[e.key,e])),tails=new Map(plan.tails.map(t=>[t.key,t]));
 const files=[];let previous=plan.shared_module;
 for(const bank of plan.edgeBatches){
  const audits=[];let s=header([previous],bank.namespace,"Shared one-cell equations copied from the fixed saved DAGs.\nNo recursive inverse or terminal filter is evaluated by a local equation.");
  for(const e of bank.entries){const h=e.header,n=local(e.theorem);s+="theorem "+n+" :\n    prefixPortTransitions "+nat(h[0])+" "+list(h[1])+" "+h.slice(2).map(nat).join(" ")+"=["+e.edges.map(tuple).join(",")+"] := by\n  decide\n\n";audits.push(n);}
  files.push({module:bank.module,namespace:bank.namespace,kind:"shared_local_equations",source:finish(s,bank.namespace,audits),audits,imports:[previous]});previous=bank.module;
 }
 for(const bank of plan.tailBatches){
  const audits=[];let s=header([previous],bank.namespace,"Shared exact two-cell suffix coverage from recorded children.\nEvery source/image endpoint remains in the returned row.");
  for(const n of bank.entries){
   const h=n.header,rs=local(n.rows),cv=local(n.cover),ys=h[0],seed=h[1],ports=h.slice(2),args=list(ys)+" "+list(seed)+" "+ports.map(nat).join(" ");
   if(!ys.length){
    s+="def "+rs+" : List EndpointRow := [([],"+nat(h[4])+","+nat(h[5])+")]\n\n";
    s+="theorem "+cv+" :\n    PlainNodeCoverage "+args+" "+rs+" := by\n  apply plain_node_nil "+list(seed)+" "+ports.map(nat).join(" ")+" "+rs+"\n  change ([],"+nat(h[4])+","+nat(h[5])+")∈[([],"+nat(h[4])+","+nat(h[5])+")]\n  exact List.mem_cons.mpr (Or.inl rfl)\n\n";audits.push(cv);continue;
   }
   const eq=edges.get(JSON.stringify([ys[0],...h.slice(1)]));if(!eq)throw Error("Missing local suffix equation");
   const items=n.children.map(c=>"("+tails.get(c.child_key).rows+".map (prependEndpoint "+nat(c.edge[0])+"))");
   s+="def "+rs+" : List EndpointRow := "+union(items)+"\n\n";
   s+="theorem "+cv+" :\n    PlainNodeCoverage "+args+" "+rs+" := by\n";
   if(!n.children.length){s+="  exact empty_plain_node_coverage "+nat(ys[0])+" "+list(ys.slice(1))+" "+list(seed)+" "+ports.map(nat).join(" ")+" "+eq.theorem+"\n\n";audits.push(cv);continue;}
   const et="["+n.children.map(c=>tuple(c.edge)).join(",")+"]";
   s+="  apply prefix_cons_cover_of_edges "+nat(ys[0])+" "+list(ys.slice(1))+" "+list(seed)+"\n    "+ports.map(nat).join(" ")+" "+et+"\n    (fun row => row∈"+rs+") "+eq.theorem+"\n  intro edge hEdge\n  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge\n  rcases hEdge with "+n.children.map(()=>"rfl").join(" | ")+"\n";
   n.children.forEach((c,j)=>{const ch=tails.get(c.child_key);s+="  · intro row hRow\n    have hChild : row∈"+ch.rows+" := "+ch.cover+" row hRow\n    have hLift : prependEndpoint "+nat(c.edge[0])+" row∈"+ch.rows+".map (prependEndpoint "+nat(c.edge[0])+") :=\n      List.mem_map.mpr ⟨row,hChild,rfl⟩\n    change prependEndpoint "+nat(c.edge[0])+" row∈"+union(items)+"\n    exact "+lift(j,n.children.length,"hLift")+"\n";});
   s+="\n";audits.push(cv);
  }
  files.push({module:bank.module,namespace:bank.namespace,kind:"shared_two_cell_coverage",source:finish(s,bank.namespace,audits),audits,imports:[previous]});previous=bank.module;
 }
 return{files,tailImport:previous};
}

function buildRemainingStemFamily(g,plan,tailImport,U){
 const {nat,list,tuple,union,lift,header}=U,edges=new Map(plan.edges.map(e=>[e.key,e])),byStem=new Map(g.nodes.map(n=>[n.key,n]));
 const audits=[];let s=header([tailImport],g.namespace,"Arbitrary-suffix coverage for the fixed leading eight cells "+list(g.prefix)+".\nThe suffix covers are hypotheses until instantiated with recorded two-cell DAGs.\nActual conclusions preserve the whole original parent and leave its image endpoint unrestricted.");
 s+="def familyTailStates : List TailPortState := ["+g.tailStates.map(tuple).join(",")+"]\n\n";
 for(const n of g.nodes){
  const eq=edges.get(n.edge_key);if(!eq)throw Error("Missing stem equation");
  const childRows=c=>c.child_stem?"("+byStem.get(c.child_stem).rows+" outputs)":"(outputs "+tuple(c.child_state)+")";
  const items=n.children.map(c=>"("+childRows(c)+".map (prependEndpoint "+nat(c.edge[0])+"))");
  s+="def "+n.rows+" (outputs : TailPortState → List EndpointRow) : List EndpointRow :=\n  "+union(items)+"\n\n";
  s+="theorem "+n.cover+"\n    (tail : List Nat) (outputs : TailPortState → List EndpointRow)\n    (hTail : SavedTailCoverage tail familyTailStates outputs) :\n    PlainNodeCoverage ("+list(n.prefix)+"++tail) "+list(n.seed)+" "+n.ports.map(nat).join(" ")+"\n      ("+n.rows+" outputs) := by\n";
  if(!n.children.length){s+="  exact empty_plain_node_coverage "+nat(n.prefix[0])+" ("+list(n.prefix.slice(1))+"++tail) "+list(n.seed)+" "+n.ports.map(nat).join(" ")+" "+eq.theorem+"\n\n";audits.push(n.cover);continue;}
  const et="["+n.children.map(c=>tuple(c.edge)).join(",")+"]";
  s+="  apply prefix_cons_cover_of_edges "+nat(n.prefix[0])+" ("+list(n.prefix.slice(1))+"++tail) "+list(n.seed)+"\n    "+n.ports.map(nat).join(" ")+" "+et+"\n    (fun row => row∈"+n.rows+" outputs) "+eq.theorem+"\n  intro edge hEdge\n  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge\n  rcases hEdge with "+n.children.map(()=>"rfl").join(" | ")+"\n";
  n.children.forEach((c,j)=>{
   const out=childRows(c),proof=c.child_stem?byStem.get(c.child_stem).cover+" tail outputs hTail":"hTail "+tuple(c.child_state)+" (by decide)";
   s+="  · intro row hRow\n    have hChild : row∈"+out+" := "+proof+" row hRow\n    have hLift : prependEndpoint "+nat(c.edge[0])+" row∈"+out+".map (prependEndpoint "+nat(c.edge[0])+") :=\n      List.mem_map.mpr ⟨row,hChild,rfl⟩\n    change prependEndpoint "+nat(c.edge[0])+" row∈"+union(items)+"\n    exact "+lift(j,n.children.length,"hLift")+"\n";
  });s+="\n";audits.push(n.cover);
 }
 const root0=byStem.get(JSON.stringify([g.prefix,[],0,1,0,0,3])),root1=byStem.get(JSON.stringify([g.prefix,[],0,1,0,1,4]));
 if(!root0||!root1)throw Error("Missing two stem roots");
 return{source:s,audits,root0,root1};
}

function appendRemainingCaseConsumer(c,g,roots,plan,U){
 const {list,tuple,rowList}=U,tails=new Map(plan.tails.map(t=>[t.key,t])),{root0,root1}=roots;
 const audits=[],p="case"+c.index,word=c.query.Y,tail=word.slice(8),forbidden=c.recorded_rejected_pairs[0][0],forced=1-forbidden;
 if(!c.recorded_rejected_pairs.every(r=>r[0]===forbidden))throw Error("Mixed recorded source restrictions");
 let s="def "+p+"Word : List Nat := "+list(word)+"\ndef "+p+"TerminalRows : List EndpointRow := "+rowList(c.query.long_terminal_rows)+"\n\n";
 s+="def "+p+"TailRows : TailPortState → List EndpointRow\n";
 for(const st of g.tailStates){const t=tails.get(JSON.stringify([tail,[],...st]));if(!t)throw Error("Missing instantiated tail cover");s+="  | "+tuple(st)+" => "+t.rows+"\n";}
 s+="  | _ => []\n\n";
 s+="theorem "+p+"_tail_coverage :\n    SavedTailCoverage "+list(tail)+" familyTailStates "+p+"TailRows := by\n  intro state hState\n  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState\n  rcases hState with "+g.tailStates.map(()=>"rfl").join(" | ")+"\n";
 for(const st of g.tailStates)s+="  · exact "+tails.get(JSON.stringify([tail,[],...st])).cover+"\n";
 s+="\n";audits.push(p+"_tail_coverage");
 s+="def "+p+"RawRows : List EndpointRow :=\n  "+root0.rows+" "+p+"TailRows++"+root1.rows+" "+p+"TailRows\n\n";
 s+="theorem "+p+"_saved_terminal_filter :\n    "+p+"RawRows.filter\n      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)="+p+"TerminalRows := by\n  decide\n\n";audits.push(p+"_saved_terminal_filter");
 s+="theorem "+p+"_terminal_cover :\n    ClosingTerminalCover "+p+"Word [] "+p+"TerminalRows := by\n  intro row hMember\n  have hFiltered : row∈(ClosingOneRows "+p+"Word []).filter\n      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember\n  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered\n  have hUnion : row∈prefixPreimagesWithPorts "+p+"Word [] 0 1 0 0 3++\n      prefixPreimagesWithPorts "+p+"Word [] 0 1 0 1 4 := hRaw\n  have hPlain : row∈"+p+"RawRows := by\n    change row∈"+root0.rows+" "+p+"TailRows++"+root1.rows+" "+p+"TailRows\n    rcases List.mem_append.mp hUnion with hZero | hOne\n    · exact List.mem_append.mpr (Or.inl\n        ("+root0.cover+" "+list(tail)+" "+p+"TailRows "+p+"_tail_coverage row hZero))\n    · exact List.mem_append.mpr (Or.inr\n        ("+root1.cover+" "+list(tail)+" "+p+"TailRows "+p+"_tail_coverage row hOne))\n  have hKeep : row∈"+p+"RawRows.filter\n      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=\n    List.mem_filter.mpr ⟨hPlain,hCheck⟩\n  rw ["+p+"_saved_terminal_filter] at hKeep\n  exact hKeep\n\n";audits.push(p+"_terminal_cover");
 s+="theorem "+p+"_terminal_rows_force_source\n    (row : EndpointRow) (hRow : row∈"+p+"TerminalRows) :\n    ClosingRowForcesSource row "+forced+" := by\n  simp only ["+p+"TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow\n  rcases hRow with "+c.query.long_terminal_rows.map(()=>"rfl").join(" | ")+" <;> decide\n\n";audits.push(p+"_terminal_rows_force_source");
 s+="theorem "+p+"_actual_source_endpoint\n    (Q : Nat → List Nat) (B : List Nat) (n : Nat)\n    (hWhole : ClosingOpeningWholeState Q B n)\n    (hTake : (Q 1).take 10="+p+"Word) :\n    ClosingOpeningWholeState Q B n ∧\n      exitCarry ((Q 1).drop 10).reverse 0="+forced+" := by\n  exact closing_ten_original_source_from_finite_rows Q B "+p+"Word n "+forced+"\n    "+p+"TerminalRows hWhole (by decide) hTake\n    "+p+"_terminal_cover "+p+"_terminal_rows_force_source\n\n";audits.push(p+"_actual_source_endpoint");
 s+="theorem "+p+"_actual_original_forbidden_row\n    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)\n    (hWhole : ClosingOpeningWholeState Q B n)\n    (hTake : (Q 1).take 10="+p+"Word)\n    (hOriginal : OriginalOneEndpoint Q 10=("+p+"Word,"+forbidden+",image)) :\n    False := by\n  exact closing_ten_original_wrong_source_impossible Q B "+p+"Word n\n    "+forced+" "+forbidden+" image "+p+"TerminalRows hWhole (by decide) hTake\n    "+p+"_terminal_cover "+p+"_terminal_rows_force_source hOriginal (by decide)\n\n";audits.push(p+"_actual_original_forbidden_row");
 return{source:s,audits};
}

 const plan=planRemainingEndpointSources(input,prior),U=remainingCertificateUtilities();
 const base=buildRemainingLocalAndTailSources(plan,U),files=base.files,cases=new Map(input.cases.map(c=>[c.index,c]));
 for(const g of plan.groups){const part=buildRemainingStemFamily(g,plan,base.tailImport,U);let source=part.source;const audits=[...part.audits];for(const index of g.cases){const c=appendRemainingCaseConsumer(cases.get(index),g,part,plan,U);source+=c.source;audits.push(...c.audits);}files.push({module:g.module,namespace:g.namespace,kind:'arbitrary_tail_family_and_actual_consumers',cases:g.cases,prefix:g.prefix,source:U.finish(source,g.namespace,audits),audits,imports:[base.tailImport]});}
 return {files,counts:{modules:files.length,bodies:files.reduce((n,f)=>n+f.audits.length,0),audits:files.reduce((n,f)=>n+f.audits.length,0),cases:input.cases.length},qualification:'Text construction only from recorded nodes; no inverse, checker, adapter, or Lean execution.'};
}