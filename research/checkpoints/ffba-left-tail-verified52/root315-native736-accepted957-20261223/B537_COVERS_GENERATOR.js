function buildB537SavedSources(input, plan) {
  const list = xs => "["+xs.join(",")+"]";
  const row = r => "("+list(r[0])+","+r[1]+","+r[2]+")";
  const rows = rs => "["+rs.map(row).join(",")+"]";
  const edges = es => "["+es.map(e=>"("+e.join(",")+")").join(",")+"]";
  const args = a => a[0]+" "+list(a[1])+" "+a.slice(2).join(" ");
  const state = n => list(n[0])+" "+list(n[1])+" "+n.slice(2,7).join(" ");
  const root = "P196.UniformCapLeftTailDynamics.";
  const preamble = (imports,ns,note) =>
    imports.map(x=>"import "+x).join("\n")+"\n\n/-! "+note+
    " SOURCE_ONLY_NATIVE_PENDING. -/\n"+
    "namespace UniformCapLeftTailDynamics\n"+
    "open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage\n"+
    "open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds\n"+
    "set_option autoImplicit false\nset_option Elab.async false\n"+
    "set_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\n"+
    "namespace "+ns+"\n\n";
  const footer=(ns,names)=>"\n"+names.map(n=>"#print axioms UniformCapLeftTailDynamics."+ns+"."+n).join("\n")+
    "\nend "+ns+"\nend UniformCapLeftTailDynamics\n";
  const cellsModule=root+"RootEightPhaseThirteenB537Cells";
  const cellsNs="PhaseThirteenB537Cells";
  const bindings=new Map();
  let cells=preamble([root+"RootEightCarryAnnotatedFilteredDAGCoverage"],cellsNs,
    "Exact new one-cell equations copied from the original B537 Q13/Q11 saved graphs. Matching established current954 equations and shared pending node facts are imported.");
  const cellNames=[];
  plan.fresh.forEach((x,i)=>{
    const name="cell_"+String(i).padStart(3,"0");
    cells+="theorem "+name+" :\n    prefixPortTransitions "+args(x.args)+"="+edges(x.edges)+" := by\n  decide\n\n";
    cellNames.push(name);
    bindings.set(x.key,{module:cellsModule,name:"UniformCapLeftTailDynamics."+cellsNs+"."+name});
  });
  plan.reused.forEach(x=>bindings.set(x.key,{module:x.provider.module,name:x.provider.name}));
  cells+=footer(cellsNs,cellNames);
  const subjects=[{module:cellsModule,namespace:cellsNs,text:cells,bodies:cellNames}];
  for(const kind of ["q13","q11_2931","q11_2930"]){
    const q=input.queries[kind];
    const is13=kind==="q13",queryIndex=q.query.index;
    const ns=q.namespace;
    const module=q.module;
    const nodeTheorem=id=>q.node_bindings[id]?.name||"saved_node_"+id;
    const nodes=q.nodes.slice().sort((a,b)=>a.node[0].length-b.node[0].length||a.id-b.id);
    const imports=new Set([root+"RootEightCarryAnnotatedFilteredDAGCoverage"]);
    nodes.forEach(({id,node:n})=>{if(q.node_bindings[id])imports.add(q.node_bindings[id].module);else if(n[0].length)imports.add(bindings.get(JSON.stringify([n[0][0],n[1],...n.slice(2,7)])).module);});
    let text=preamble([...imports].sort(),ns,
      "Complete original saved-node coverage, preserving all root branches, edge order, endpoint pairs and raw alternatives. No inverse is evaluated by a certificate.");
    const names=[],inventory=[];
    for(const {id,node:n}of nodes){
      const output=q.decoded.node_rows[id];
      if(!output)throw Error("Missing recorded row list "+kind+"/"+id);
      const outName="saved_rows_"+id,theorem="saved_node_"+id;
      text+="def "+outName+" : List EndpointRow := "+rows(output)+"\n\n";
      if(q.node_bindings[id]){inventory.push({id,definition:outName,reused:q.node_bindings[id],source_state:n.slice(0,7),recorded_row_count:output.length});continue;}
      text+="theorem "+theorem+" :\n    PlainNodeCoverage "+state(n)+" "+outName+" := by\n";
      if(n[0].length===0){
        text+="  exact plain_node_nil "+list(n[1])+" "+n.slice(2,7).join(" ")+" "+outName+" (by decide)\n\n";
      }else{
        const es=n[7].map(e=>e.slice(0,3)),el=edges(es),tail=list(n[0].slice(1)),seed=list(n[1]);
        const bind=bindings.get(JSON.stringify([n[0][0],n[1],...n.slice(2,7)]));
        text+="  have hChildren : ∀ e, e∈"+el+" →\n"+
          "      PrefixTransitionCover "+tail+" "+seed+" "+n[2]+" "+n[3]+"\n"+
          "        (fun result => result∈"+outName+") e := by\n"+
          "    intro e hEdge\n";
        if(es.length===0){
          text+="    exact False.elim (List.not_mem_nil hEdge)\n";
        }else{
          text+="    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge\n"+
            "    rcases hEdge with "+es.map(()=>"rfl").join(" | ")+"\n";
          for(const e of n[7]){
            const first=es.length===1?"    ":"    · ",pad=es.length===1?"    ":"      ";
            text+=first+"intro child hChild\n"+
              pad+"have hMember : child∈saved_rows_"+e[4]+" := "+nodeTheorem(e[4])+" child hChild\n";
            if(q.decoded.node_rows[e[4]].length===0){
              text+=pad+"exact False.elim (List.not_mem_nil hMember)\n";
            }else{
              text+=pad+"have hLift : ((saved_rows_"+e[4]+").map (prependEndpoint "+e[0]+")).all\n"+
                pad+"    (fun result => decide (result∈"+outName+"))=true := by decide +kernel\n"+
                pad+"exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint "+e[0]+" child)\n"+
                pad+"  (List.mem_map.mpr ⟨child,hMember,rfl⟩))\n";
            }
          }
        }
        text+="  intro result hResult\n"+
          "  exact prefix_cons_cover_of_edges "+n[0][0]+" "+tail+" "+seed+" "+n.slice(2,7).join(" ")+"\n"+
          "    "+el+" (fun result => result∈"+outName+")\n"+
          "    "+bind.name+" hChildren result hResult\n\n";
      }
      names.push(theorem);inventory.push({id,definition:outName,theorem,source_state:n.slice(0,7),recorded_row_count:output.length});
    }
    if(is13){
      const roots=q.query.roots,two=q.decoded.node_rows[roots[0]],six=q.decoded.node_rows[roots[3]];
      if(q.decoded.node_rows[roots[1]].length||q.decoded.node_rows[roots[2]].length)throw Error("Unexpected recorded root branch");
      text+="def savedB : List Nat := "+list(q.query.B)+"\n\n"+
        "def savedTarget : List Nat := 11::savedB\n\n"+
        "def savedTwoRows : List EndpointRow := "+rows(two)+"\n\n"+
        "def savedSixRows : List EndpointRow := "+rows(six)+"\n\n"+
        "def savedRawRows : List EndpointRow := savedTwoRows++savedSixRows\n\n"+
        "def savedOutputs : List EndpointRow := "+rows(input.original_q13_annotation.record.retained.map(r=>r.slice(1)))+"\n\n";
      text+="theorem saved_two_raw_coverage :\n"+
        "    ∀ result, result∈invWithPorts savedTarget [2] 0 0 7 → result∈savedTwoRows := by\n"+
        "  exact inv_with_ports_cover savedTarget [2] 0 0 7 (fun result => result∈savedTwoRows)\n"+
        "    (by intro result hResult; exact saved_node_"+roots[0]+" result hResult)\n"+
        "    (by\n      intro result hResult\n"+
        "      have hEmpty : result∈([] : List EndpointRow) := saved_node_"+roots[1]+" result hResult\n"+
        "      exact False.elim (List.not_mem_nil hEmpty))\n\n";
      text+="theorem saved_six_raw_coverage :\n"+
        "    ∀ result, result∈invWithPorts savedTarget [6] 0 0 7 → result∈savedSixRows := by\n"+
        "  exact inv_with_ports_cover savedTarget [6] 0 0 7 (fun result => result∈savedSixRows)\n"+
        "    (by\n      intro result hResult\n"+
        "      have hEmpty : result∈([] : List EndpointRow) := saved_node_"+roots[2]+" result hResult\n"+
        "      exact False.elim (List.not_mem_nil hEmpty))\n"+
        "    (by intro result hResult; exact saved_node_"+roots[3]+" result hResult)\n\n";
      text+="theorem saved_raw_coverage (result : EndpointRow)\n"+
        "    (hResult : result∈invWithPorts savedTarget [2] 0 0 7 ++\n"+
        "      invWithPorts savedTarget [6] 0 0 7) : result∈savedRawRows := by\n"+
        "  rcases List.mem_append.mp hResult with hTwo | hSix\n"+
        "  · exact List.mem_append.mpr (Or.inl (saved_two_raw_coverage result hTwo))\n"+
        "  · exact List.mem_append.mpr (Or.inr (saved_six_raw_coverage result hSix))\n\n";
      text+="theorem saved_terminal_filter :\n"+
        "    savedRawRows.filter (fun result => terminal16ExactPrefixPossible result.1 2 result.2.1)=savedOutputs := by\n"+
        "  decide +kernel\n\n";
      text+="theorem saved_query537_coverage (result : EndpointRow)\n"+
        "    (hResult : result∈invWithPorts savedTarget [2] 0 0 7 ++\n"+
        "      invWithPorts savedTarget [6] 0 0 7)\n"+
        "    (hTerminal : terminal16ExactPrefixPossible result.1 2 result.2.1=true) :\n"+
        "    result∈savedOutputs := by\n"+
        "  have hFiltered : result∈savedRawRows.filter\n"+
        "      (fun entry => terminal16ExactPrefixPossible entry.1 2 entry.2.1) :=\n"+
        "    List.mem_filter.mpr ⟨saved_raw_coverage result hResult,hTerminal⟩\n"+
        "  rw [saved_terminal_filter] at hFiltered\n  exact hFiltered\n\n";
      names.push("saved_two_raw_coverage","saved_six_raw_coverage","saved_raw_coverage","saved_terminal_filter","saved_query537_coverage");
    }else{
      const roots=q.query.roots;
      text+="def savedTarget : List Nat := "+list(q.query.C)+"\n\n"+
        "def savedRawRows : List EndpointRow := "+rows(q.decoded.raw_rows)+"\n\n"+
        "theorem saved_raw_coverage :\n"+
        "    ∀ result, result∈invWithPorts savedTarget [] 1 1 2 → result∈savedRawRows := by\n"+
        "  exact inv_with_ports_cover savedTarget [] 1 1 2 (fun result => result∈savedRawRows)\n";
      for(const id of roots){
        if(JSON.stringify(q.decoded.node_rows[id])===JSON.stringify(q.decoded.raw_rows)){
          text+="    (by intro result hResult; exact "+nodeTheorem(id)+" result hResult)\n";
        }else if(q.decoded.node_rows[id].length===0){
          text+="    (by\n      intro result hResult\n"+
            "      have hEmpty : result∈([] : List EndpointRow) := "+nodeTheorem(id)+" result hResult\n"+
            "      exact False.elim (List.not_mem_nil hEmpty))\n";
        }else throw Error("Unexpected nonempty split roots");
      }
      text+="\n";names.push("saved_raw_coverage");
      if(q.decoded.raw_rows.length===0){
        text+="theorem saved_query"+queryIndex+"_impossible (result : EndpointRow)\n"+
          "    (hResult : result∈invWithPorts savedTarget [] 1 1 2) : False := by\n"+
          "  exact List.not_mem_nil (saved_raw_coverage result hResult)\n\n";
        names.push("saved_query"+queryIndex+"_impossible");
      }else{
        text+="def savedOutputs : List EndpointRow := "+rows(q.annotation.retained.map(r=>r.slice(1)))+"\n\n"+
          "theorem saved_terminal_filter :\n"+
          "    savedRawRows.filter (fun result => terminal16ExactPrefixPossible result.1 6 result.2.1)=savedOutputs := by\n"+
          "  decide +kernel\n\n"+
          "theorem saved_query"+queryIndex+"_coverage :\n"+
          "    FilteredEndpointCoverage savedTarget [] 1 1 2 6 savedOutputs := by\n"+
          "  intro result hResult hTerminal\n"+
          "  have hFiltered : result∈savedRawRows.filter\n"+
          "      (fun entry => terminal16ExactPrefixPossible entry.1 6 entry.2.1) :=\n"+
          "    List.mem_filter.mpr ⟨saved_raw_coverage result hResult,hTerminal⟩\n"+
          "  rw [saved_terminal_filter] at hFiltered\n  exact hFiltered\n\n";
        names.push("saved_terminal_filter","saved_query"+queryIndex+"_coverage");
      }
    }
    text+=footer(ns,names);
    subjects.push({module,namespace:ns,text,bodies:names,nodes:inventory});
  }
  return {schema:"p196-b537-generated-complete-original-sources/v1",subjects,
    input_identity:plan.input,new_cells:plan.fresh.length,reused_cells:plan.reused.length,
    invocations:{inverse:0,checker:0,terminal_predicate:0,native:0,lean:0},
    qualification:"Source generation from literal saved node equations and decoded recorded paths only."};
}