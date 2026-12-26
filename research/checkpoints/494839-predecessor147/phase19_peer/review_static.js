function phase19SourceIdentity(I,H) {
  const checks=[];
  const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const declarations=(text)=>{
    const rx=/^(?:(?:private|protected|noncomputable)\s+)*(def|theorem|lemma|structure|abbrev|inductive)\s+([A-Za-z_0-9.']+)/gm;
    const starts=[...text.matchAll(rx)];
    return starts.map((m,i)=>{
      const end=starts[i+1]?.index??text.length;
      let full=text.slice(m.index,end);
      const stops=[...full.matchAll(/^(?:\/--|\/-!|#print\b|end\b|namespace\b|open\b|set_option\b|elab\b|macro\b)/gm)];
      if(stops.length) full=full.slice(0,stops[0].index);
      return {name:m[2],kind:m[1],full:full.trimEnd()};
    });
  };
  const verify=(label,r,text)=>{
    const matches=declarations(text).filter(x=>x.name===r.name);
    check(label+"/unique",matches.length===1);
    check(label+"/whole-source",matches.length===1&&matches[0].full===r.full);
    check(label+"/kind",matches[0]?.kind===r.kind);
    for(const k of ["full","type","body"])
      if(typeof r[k]==="string") check(label+"/"+k+"-pin",same(H.pin(r[k]),r[k+"_pin"]));
    check(label+"/type-prefix",r.full.startsWith(r.type));
    if(typeof r.body==="string") {
      const mid=r.full.slice(r.type.length,r.full.length-r.body.length);
      check(label+"/complete-type-body-partition",r.full.endsWith(r.body)&&/^\s*(?::=)?\s*$/.test(mid),{separator:mid});
    } else check(label+"/structure-full-type",r.full===r.type);
  };
  const current=I.files[0],ds=I.files[2].value.records,apis=I.files[1].value.records;
  check("current-source-pin",same(H.pin(current.text),current.pin));
  check("declaration-names",same(declarations(current.text).map(x=>x.name),ds.map(x=>x.name)));
  ds.forEach((r,i)=>verify("subject/"+i+"/"+r.name,r,current.text));
  apis.forEach((r,i)=>{
    const src=I.sources[r.source.git_blob];
    check("api/"+i+"/source-available",!!src);
    if(src) {
      check("api/"+i+"/source-pin",same(H.pin(src.text),r.source));
      verify("api/"+i+"/"+r.name,r,src.text);
    }
  });
  check("4-declarations",ds.length===4);
  check("23-called-apis",apis.length===23);
  const assembly=I.files[5].value;
  check("assembly-concatenation",assembly.parts.map(x=>x.text).join("")===current.text);
  assembly.parts.forEach((p,i)=>check("assembly/"+i+"/pin",same(H.pin(p.text),p.pin)));

  const source=current.text,imports=[...source.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
  check("two-direct-imports",same(imports,["P196.W20ScalarT240.Terminal20TwelveForwardPrefix","P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport"]));
  check("explicit-carry-namespace",source.includes("open ExceptionalPrefix PrefixWindow45 JointChargeSupport"));
  check("explicit-public-helper-namespace",source.includes("open Terminal20ThreeFiveFourteenLowCoreSupport"));
  const prints=[...source.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]);
  check("three-print-commands",same(prints,ds.filter(x=>x.kind==="theorem").map(x=>x.name)));
  const header=t=>t.slice(t.indexOf("\n")+1,t.indexOf(" :\n    let Q"));
  const wrapper=ds.find(x=>x.name==="caps_phase20_low_twelve_phase19_tail");
  const reference=apis.find(x=>x.name==="caps_phase20_three_three_low_next_ninth_twelve");
  const forward=apis.find(x=>x.name==="caps_phase20_low_twelve_forward_tenth");
  const beforeHeader=header(reference.type),afterHeader=header(wrapper.type);
  check("whole-original-premise-header",afterHeader===beforeHeader.replace("(hw11 : 11≤width)","(hw13 : 13≤width)"));
  check("two-independent-original-headers",beforeHeader===header(forward.type));
  const binders=[...afterHeader.matchAll(/\((\w+)\s*:/g)].map(x=>x[1]);
  check("fourteen-original-binders",same(binders,["width","rows","hc","b","hb","hw13","h20","hA","hB","hC","hD","h18","hN","h21"]));
  check("no-later-premise",!/\bh27\b|\bh36\b/.test(wrapper.type));
  const graph=I.files[3].value,oldMap=new Map(I.basis.foundation_bundle.selected.concat(I.basis.original_objects).map(x=>[x.module,x]));
  const inherited=new Map(I.inherited.original_records.map(x=>[x.module,x]));
  check("graph-counts",same(graph.counts,{nodes:84,retained_original_records:83,new_sources:1}));
  const all=new Map([...graph.original_records,...graph.source_records].map(x=>[x.module,x]));
  check("unique-graph-nodes",all.size===84);
  graph.original_records.forEach((r,i)=>{
    check("original/"+i+"/whole-basis-record",same(r.record,oldMap.get(r.module)));
    check("original/"+i+"/basis-import-list",same(r.imports,I.basis.imports[r.module]));
    check("original/"+i+"/retained-graph-record",same(r.record,inherited.get(r.module)?.record));
  });
  check("new-import-list",same(graph.source_records[0].imports,imports));
  check("new-source-record",same(graph.source_records[0].source,current.pin)&&graph.source_records[0].status==="NOT_INVOKED");
  const toolchain=new Set(graph.toolchain_imports),seen=new Set(),visiting=new Set();
  function visit(m){
    if(toolchain.has(m)) return;
    check("reachable/"+m,all.has(m)&&!visiting.has(m));
    if(seen.has(m)||!all.has(m)||visiting.has(m))return;
    visiting.add(m); all.get(m).imports.forEach(visit); visiting.delete(m);seen.add(m);
  }
  visit(graph.root);
  check("complete-reachable-graph",seen.size===84&&[...all.keys()].every(x=>seen.has(x)));
  check("no-phase27-or-phase36-dependent-adapter",[...all.keys()].every(x=>!/(Phase27Guard|Phase36Split|Phase36FifteenForced|Phase36CarryBranches)$/.test(x)));
  apis.forEach((r,i)=>{
    const owner=all.get(r.module)?.record;
    check("api/"+i+"/original-owner-source",!!owner&&(owner.source?.sha256??owner.source_sha256)===r.source.sha256);
  });

  I.index.files.forEach((p,i)=>{
    const f=I.files[i];
    check("packet/"+i+"/whole-pin",same(H.pin(f.text),{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}));
  });
  check("24-indexed-files",I.index.count===24&&I.index.files.length===24);
  check("23-manifest-siblings",I.manifest.count===23&&same(I.manifest.files,I.index.files.slice(0,23)));
  check("manifest-source",same(I.manifest.source,current.pin));
  check("manifest-descriptor",same(I.index.manifest,I.files[23].pin));
  const status=I.files[6].value;
  check("not-invoked",status.status==="NOT_INVOKED"&&status.compiler_invocations===0&&status.model_invocations===0&&status.original_payload_actions===0&&status.new_object===null&&status.new_execution===null&&status.observed_axioms===null);
  check("status-three-prints",status.axiom_print_commands===3&&same(status.public_theorems,prints));
  const proofFragments=[
    ["actual-rows","let Q := rows.getD (b+19) []\n  let R := rows.getD (b+20) []"],
    ["actual-inward-carry","let c := highCarry (b+19) Q 13"],
    ["source-length","(caps_head_data width rows hc (b+19) ht).source_length"],
    ["actual-depth13-edge","19 (by decide) 13 (by decide) hw13"],
    ["same-edge-bounds","have bounds := partial_bounds 19 _ _ _ edge"],
    ["high12","high_carry_step (b+19) Q 12 (by omega)"],
    ["high11","high_carry_step (b+19) Q 11 (by omega)"],
    ["high10","high_carry_step (b+19) Q 10 (by omega)"],
    ["high12-substitution","rw [carry12] at carry11"],
    ["high11-substitution","rw [carry11] at carry10"],
    ["stationary-output","stationary_output 19 _ _ _ (by decide) edge"],
    ["same-E-history","exact ⟨nine.1,p19,nine.2.2.1,p20thirteen,old.1,history⟩"],
    ["output10-alias","[p20ten,X,a,List.cons_append,List.nil_append]"],
    ["output11-alias","[p20eleven,Y,a,List.cons_append,List.nil_append]"],
    ["output12-alias","[p20twelve,Z,a,List.cons_append,List.nil_append]"]
  ];
  proofFragments.forEach(([name,fragment])=>check("proof-source/"+name,source.includes(fragment)));
  [10,11,12].forEach(i=>check("actual-target-crop/"+i,source.includes("List.getElem?_take_of_lt (by decide : "+i+"<13)")));
  check("no-proof-bypass",!/\bsorry\b|\badmit\b|\baxiom\s|\bnative_decide\b/.test(source));
  const failures=checks.filter(x=>!x.pass);
  return {
    schema:"p196-independent-phase19-three-column-full-comparison-v1",
    source:current.pin,checks,counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length,declarations:ds.length,called_apis:apis.length,original_records:graph.original_records.length,import_nodes:all.size,packet_files:I.index.files.length,axiom_prints:prints.length},
    failures,complete_declarations:ds,complete_called_apis:apis,
    original_public_header_comparison:{old:beforeHeader,current:afterHeader,exact_replacement:["(hw11 : 11≤width)","(hw13 : 13≤width)"]},
    exact_original_records:graph.original_records,exact_source_records:graph.source_records,
    source_assembly:assembly,author_packet_files:I.index.files,
    qualification:"Independent source/API/text/metadata comparison only. No Lean, model, formula, original payload, archive, native fixture or proof replay. NOT_INVOKED remains unchanged."
  };
}
