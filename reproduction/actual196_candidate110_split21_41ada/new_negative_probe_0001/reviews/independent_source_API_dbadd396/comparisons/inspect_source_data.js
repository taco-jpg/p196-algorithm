function inspectNewNegativeSource(input, pinText) {
  "use strict";
  const checks = [];
  const check = (id, pass, actual, expected) => checks.push({id, pass: pass === true, actual, expected});
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const pinEq = (a,b) => a.bytes === b.bytes && a.sha256 === b.sha256 && a.git_blob === b.git_blob;
  const raw = input.raw;
  for (const [name, expected] of Object.entries(input.pins)) {
    check("identity." + name, pinEq(pinText(raw[name]), expected), pinText(raw[name]), expected);
  }
  const source = raw.source, probe = JSON.parse(raw.probe_result), prep = JSON.parse(raw.source_preparation);
  const request = JSON.parse(raw.request), base = JSON.parse(raw.base_corpus), native = JSON.parse(raw.native_literals);
  const data = JSON.parse(raw.literal_data), oldProbes = JSON.parse(raw.old_probe);
  const key = w => JSON.stringify([w.pairs, w.center]);
  const edgeKey = e => key(e.input) + "->" + key(e.output);
  const word = w => "⟨[" + w.pairs.join(", ") + "], " + (w.center === null ? "none" : "some " + w.center) + "⟩";
  const decls = [...source.matchAll(/^(?:(private) )?(def|theorem|lemma)\s+([A-Za-z0-9_]+)/gm)].map(m=>({at:m.index,private:!!m[1],kind:m[2],name:m[3]}));
  const block = name => {const i=decls.findIndex(x=>x.name===name);return i<0?"":source.slice(decls[i].at,decls[i+1]?.at??source.length);};
  const neg = probe.records.filter(x=>x.outcome === "NEW_FINITE_BAD_CHAIN_FOUND");
  const bounded = probe.records.filter(x=>x.outcome === "BOUND_REACHED_NOT_A_SAFETY_PROOF");
  const stopped = probe.records.filter(x=>x.outcome === "REACHED_RETAINED_WORD_NO_REPLAY");
  check("structure.direct_import", eq([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]), ["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]), [...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]), request.direct_imports);
  check("structure.namespace", source.includes("namespace Agent104.DFASafety.NativeRefinements.NewNegativeConstraints0001\n") && source.endsWith("end Agent104.DFASafety.NativeRefinements.NewNegativeConstraints0001\n"), true, true);
  check("structure.no_unjustified_construct", !/\b(?:sorry|admit|axiom|opaque|unsafe|native_decide|sorryAx)\b/.test(source), null, "none");
  const names = ["physicalEdges","physical_edges_checked","edge_valid","badEndpoints","bad_endpoints_checked","endpoint_bad",...Array.from({length:22},(_,i)=>"rejects_"+String(i).padStart(3,"0")),"negativeWords","new_negative_words_rejected","unresolvedPrefixes","bounded_prefixes_nonbad"];
  check("structure.declarations", eq(decls.map(x=>x.name),names), decls.map(x=>x.name), names);
  check("structure.four_literal_definitions",eq(decls.filter(x=>x.kind==="def").map(x=>x.name),["physicalEdges","badEndpoints","negativeWords","unresolvedPrefixes"]),decls.filter(x=>x.kind==="def").map(x=>x.name),["physicalEdges","badEndpoints","negativeWords","unresolvedPrefixes"]);
  check("structure.only_two_private_projections",eq(decls.filter(x=>x.private).map(x=>x.name),["edge_valid","endpoint_bad"]),decls.filter(x=>x.private).map(x=>x.name),["edge_valid","endpoint_bad"]);
  check("request.source",pinEq(pinText(source),request.source),pinText(source),request.source);
  check("preparation.source",pinEq(pinText(source),prep.source),pinText(source),prep.source);
  check("pending.compile_object",request.compiled_object===null,request.compiled_object,null);
  check("pending.full",request.full_kernel_acceptance===false,request.full_kernel_acceptance,false);
  check("pending.source_uncompiled",prep.status==="UNCOMPILED_NEW_CONCRETE_LEAN_SOURCE",prep.status,"UNCOMPILED_NEW_CONCRETE_LEAN_SOURCE");
  check("pending.p196",request.p196==="UNRESOLVED"&&prep.p196==="UNRESOLVED",[request.p196,prep.p196],["UNRESOLVED","UNRESOLVED"]);
  check("policy.strict_limits",eq(request.compile_policy,{seconds:60,memory_bytes:8589934592,threads:1,stack:262144,fatal_warnings:true,owner:"Root",agent_compiler_calls:0}),request.compile_policy,{seconds:60,memory_bytes:8589934592,threads:1,stack:262144,fatal_warnings:true,owner:"Root",agent_compiler_calls:0});
  check("observations.22_rejections",neg.length===22,neg.length,22);
  check("observations.8_bounded",bounded.length===8,bounded.length,8);
  check("observations.2_retained_stops",stopped.length===2,stopped.length,2);
  check("observations.32_records",probe.records.length===32,probe.records.length,32);
  check("observations.no_cycle",probe.records.every(x=>x.outcome!=="NEW_WORD_CYCLE_NOT_A_SAFETY_PROOF"),true,true);
  const newEdges=[],newEdgeSet=new Set();
  for(let ri=0;ri<probe.records.length;ri++){
    const r=probe.records[ri];
    check("record."+ri+".step_count",r.steps===r.words.length-1,r.steps,r.words.length-1);
    check("record."+ri+".entry",key(r.start)===key(r.words[0]),r.start,r.words[0]);
    for(let j=0;j+1<r.words.length;j++){
      const e={input:r.words[j],output:r.words[j+1]},k=edgeKey(e);
      if(!newEdgeSet.has(k)){newEdgeSet.add(k);newEdges.push(e);}
    }
  }
  check("literals.601_unique_pairs",newEdges.length===601,newEdges.length,601);
  const expectedEdges="def physicalEdges : List (Word × Word) := [\n"+newEdges.map(e=>"  ("+word(e.input)+", "+word(e.output)+")").join(",\n")+"\n]\n\n";
  check("literals.physical_table_exact_order",block("physicalEdges")===expectedEdges,pinText(block("physicalEdges")),pinText(expectedEdges));
  const checkedEdges="theorem physical_edges_checked :\n    physicalEdges.all (fun e => decide (Ready e.1) &&\n      decide (stepWord e.1 = e.2)) = true := by\n  decide +kernel\n\n";
  check("proof.physical_check_once",block("physical_edges_checked")===checkedEdges,pinText(block("physical_edges_checked")),pinText(checkedEdges));
  const edgeValid="private theorem edge_valid (a b : Word) (hm : (a, b) ∈ physicalEdges) :\n    Ready a ∧ stepWord a = b := by\n  have h := List.all_eq_true.mp physical_edges_checked (a, b) hm\n  have hp := Bool.and_eq_true.mp h\n  exact ⟨of_decide_eq_true hp.1, of_decide_eq_true hp.2⟩\n\n";
  check("proof.edge_projection",block("edge_valid")===edgeValid,pinText(block("edge_valid")),pinText(edgeValid));
  const expectedBad="def badEndpoints : List Word := [\n"+neg.map(r=>"  "+word(r.words.at(-1))).join(",\n")+"\n]\n\n";
  check("literals.bad_endpoint_table_exact",block("badEndpoints")===expectedBad,pinText(block("badEndpoints")),pinText(expectedBad));
  check("literals.bad_endpoints_distinct",new Set(neg.map(r=>key(r.words.at(-1)))).size===22,new Set(neg.map(r=>key(r.words.at(-1)))).size,22);
  const checkedBad="theorem bad_endpoints_checked :\n    badEndpoints.all (fun w => decide (Ready w) && decide (FiniteBad w)) = true := by\n  decide +kernel\n\n";
  check("proof.bad_endpoint_check_once",block("bad_endpoints_checked")===checkedBad,pinText(block("bad_endpoints_checked")),pinText(checkedBad));
  const endpointBad="private theorem endpoint_bad (w : Word) (hm : w ∈ badEndpoints) :\n    Ready w ∧ FiniteBad w := by\n  have h := List.all_eq_true.mp bad_endpoints_checked w hm\n  have hp := Bool.and_eq_true.mp h\n  exact ⟨of_decide_eq_true hp.1, of_decide_eq_true hp.2⟩\n\n";
  check("proof.bad_endpoint_projection",block("endpoint_bad")===endpointBad,pinText(block("endpoint_bad")),pinText(endpointBad));
  let edgeOccurrences=0;
  for(let i=0;i<neg.length;i++){
    const r=neg[i],name="rejects_"+String(i).padStart(3,"0");
    let b="theorem "+name+" {N : Nat} (M : DFA N)\n    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)\n    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M) :\n    ¬ M.accepts "+word(r.start)+" := by\n  intro h0\n";
    for(let j=0;j<r.steps;j++){
      const a=r.words[j],z=r.words[j+1];edgeOccurrences++;
      b+="  have e"+j+" := edge_valid "+word(a)+" "+word(z)+" (by decide +kernel)\n";
      b+="  have h"+(j+1)+" : M.accepts "+word(z)+" := by\n    rw [← e"+j+".2]\n    exact ready_step_accepted M hc e"+j+".1 h"+j+"\n";
      check("chain."+i+".edge."+j+".listed",newEdgeSet.has(edgeKey({input:a,output:z})),true,true);
    }
    b+="  have hb := endpoint_bad "+word(r.words.at(-1))+" (by decide +kernel)\n  exact ready_bad_rejected M hs hb.1 hb.2 h"+r.steps+"\n\n";
    check("chain."+i+".complete_body",block(name)===b,pinText(block(name)),pinText(b));
    const expectedMeta={theorem:name,start:r.start,steps:r.steps,end:r.words.at(-1)};
    check("chain."+i+".metadata",eq(prep.negative_chains[i],expectedMeta),prep.negative_chains[i],expectedMeta);
  }
  const expectedHeads="def negativeWords : List Word := [\n"+neg.map(r=>"  "+word(r.start)).join(",\n")+"\n]\n\n";
  check("literals.heads_exact_order",block("negativeWords")===expectedHeads,pinText(block("negativeWords")),pinText(expectedHeads));
  check("literals.22_distinct_heads",new Set(neg.map(r=>key(r.start))).size===22,new Set(neg.map(r=>key(r.start))).size,22);
  let aggregate="theorem new_negative_words_rejected {N : Nat} (M : DFA N)\n    (hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)\n    (hs : Agent104.DFASafety.FinitePrefixCertificate.Safe M) :\n    ∀ w ∈ negativeWords, ¬ M.accepts w := by\n  intro w hw\n  simp only [negativeWords, List.mem_cons, List.mem_singleton] at hw\n  rcases hw with "+Array(22).fill("rfl").join(" | ")+"\n";
  for(let i=0;i<22;i++)aggregate+="  · exact rejects_"+String(i).padStart(3,"0")+" M hc hs\n";
  aggregate+="\n";
  check("proof.aggregate_exact",block("new_negative_words_rejected")===aggregate,pinText(block("new_negative_words_rejected")),pinText(aggregate));
  const expectedBounded="def unresolvedPrefixes : List (List Word) := [\n"+bounded.map(r=>"  ["+r.words.map(word).join(", ")+"]").join(",\n")+"\n]\n\n/-- Only the saved finite prefixes; no statement beyond their literal ends. -/\n";
  check("literals.bounded_prefixes_exact",block("unresolvedPrefixes")===expectedBounded,pinText(block("unresolvedPrefixes")),pinText(expectedBounded));
  for(let i=0;i<bounded.length;i++)check("bounded."+i+".finite_depth",bounded[i].steps===64&&bounded[i].words.length===65,{steps:bounded[i].steps,words:bounded[i].words.length},{steps:64,words:65});
  const expectedTail="theorem bounded_prefixes_nonbad :\n    unresolvedPrefixes.all (fun ws => ws.all (fun w => !(decide (FiniteBad w)))) = true := by\n  decide +kernel\n\n#print axioms physical_edges_checked\n#print axioms new_negative_words_rejected\n#print axioms bounded_prefixes_nonbad\nend Agent104.DFASafety.NativeRefinements.NewNegativeConstraints0001\n";
  check("proof.bounded_finite_scope",block("bounded_prefixes_nonbad")===expectedTail,pinText(block("bounded_prefixes_nonbad")),pinText(expectedTail));
  check("proof.only_three_computation_blocks",(source.match(/^  decide \+kernel$/gm)||[]).length===3,(source.match(/^  decide \+kernel$/gm)||[]).length,3);
  check("proof.membership_only_deciders",(source.match(/\(by decide \+kernel\)/g)||[]).length===edgeOccurrences+22,(source.match(/\(by decide \+kernel\)/g)||[]).length,edgeOccurrences+22);
  const coreAPI=[
    "theorem ready_step_accepted {N : Nat} (M : DFA N) (hc : Closed M)\n    {w : Word} (hr : Ready w) (ha : M.accepts w) :\n    M.accepts (stepWord w) := by",
    "theorem ready_bad_rejected {N : Nat} (M : DFA N) (hs : Safe M)\n    {w : Word} (hr : Ready w) (hb : FiniteBad w) :\n    ¬ M.accepts w := by"
  ];
  for(let i=0;i<coreAPI.length;i++)check("dependency.core_api."+i,raw.Core.includes(coreAPI[i]),true,true);
  check("dependency.Core_source_pin",pinEq(pinText(raw.Core),input.core_row.source_identity),pinText(raw.Core),input.core_row.source_identity);
  check("dependency.Core_object_pin",input.core_row.object_bytes===280296&&input.core_row.object_sha256==="ef1b6bf39f119f41f6d870ebdfd48ff4f3f57b5cce51a339391ec04eb1708b63",{bytes:input.core_row.object_bytes,sha256:input.core_row.object_sha256},{bytes:280296,sha256:"ef1b6bf39f119f41f6d870ebdfd48ff4f3f57b5cce51a339391ec04eb1708b63"});
  check("dependency.only13",input.accepted_dependency_rows.length===13,input.accepted_dependency_rows.length,13);
  const oldEdges=new Map();
  for(const e of native.edges)oldEdges.set(edgeKey(e),{input:e.input,output:e.output});
  for(const e of base.implications)oldEdges.set(edgeKey(e),{input:e.input,output:e.output});
  for(const p of oldProbes)for(let i=0;i+1<p.words.length;i++){const e={input:p.words[i],output:p.words[i+1]};oldEdges.set(edgeKey(e),e);}
  check("novelty.old_union_1002",oldEdges.size===1002,oldEdges.size,1002);
  const overlap=newEdges.filter(e=>oldEdges.has(edgeKey(e)));
  check("novelty.no_old_physical_overlap",overlap.length===0,overlap,[]);
  const oldWords=new Map(),record=w=>{oldWords.set(key(w),{pairs:w.pairs,center:w.center});};
  for(const w of data.allOldWords)record(w);
  for(const w of native.negatives)record(w);
  for(const d of input.negative_source_descriptors){
    const text=input.negative_sources[d.path];
    check("negative_source_pin."+d.path,pinEq(pinText(text),d),pinText(text),{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
    for(const m of text.matchAll(/⟨(\[[^\]]*\]), (none|some \d+)⟩/g))record({pairs:JSON.parse(m[1]),center:m[2]==="none"?null:Number(m[2].slice(5))});
  }
  for(const w of base.positives.concat(base.negatives))record(w);
  for(const e of base.implications){record(e.input);record(e.output);}
  for(const p of oldProbes)for(const w of p.words)record(w);
  check("novelty.exclusion3588",oldWords.size===3588,oldWords.size,3588);
  for(let i=0;i<neg.length;i++){
    const found=neg[i].words.filter(w=>oldWords.has(key(w)));
    check("novelty.negative_chain."+i+".no_old_literal",found.length===0,found,[]);
  }
  for(let i=0;i<bounded.length;i++)check("novelty.bounded_prefix."+i+".no_old_literal",bounded[i].words.every(w=>!oldWords.has(key(w))),true,true);
  for(let i=0;i<stopped.length;i++)check("novelty.retained_stop."+i,oldWords.has(key(stopped[i].words.at(-1)))&&stopped[i].words.slice(0,-1).every(w=>!oldWords.has(key(w))),true,true);
  check("reported.no_replay",probe.old_physical_or_negative_proof_replays===0&&probe.old_probe_replays===0&&prep.old_proof_replays===0,[probe.old_physical_or_negative_proof_replays,probe.old_probe_replays,prep.old_proof_replays],[0,0,0]);
  return {
    schema:"independent-new-negative-source-comparisons-v1",
    status:checks.every(x=>x.pass)?"PASS_SOURCE_DATA_COMPARISONS_ONLY":"FINDINGS",
    checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
    counts:{physical_edges:newEdges.length,rejection_heads:neg.length,negative_chain_edge_occurrences:edgeOccurrences,bounded_prefixes:bounded.length,old_union:oldEdges.size,old_literal_exclusion:oldWords.size},
    new_physical_edges:newEdges,retained_edge_union:[...oldEdges.values()],retained_literal_exclusion:[...oldWords.values()],
    boundary:{source_only:true,physical_predicate_evaluations:0,old_proof_replays:0,Lean_compiler_calls:0,decoder_calls:0,original_calls:0,source_execution_calls:0,
      statement:"Only JSON identities, exact source text and literal set membership were compared. Ready, stepWord, FiniteBad, the probe program and the Lean source were not evaluated."}
  };
}
