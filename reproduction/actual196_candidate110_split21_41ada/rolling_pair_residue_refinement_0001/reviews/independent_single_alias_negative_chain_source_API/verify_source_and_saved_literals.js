function reviewCollisionSource(I) {
  const out=[], parse=k=>JSON.parse(I[k].raw), s=I.source.raw, old=I.old_literal_source.raw, d=parse("source_delta"),r=parse("request"),w=parse("rejected_result").witness;
  const equal=(id,a,b)=>out.push({id,pass:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b});
  const need=(id,pass,evidence)=>out.push({id,pass:!!pass,evidence});
  equal("identity/source",I.source.pin,r.source);
  equal("identity/core",I.core.pin,r.accepted_Core);
  equal("identity/old_source",I.old_literal_source.pin,d.old);
  equal("identity/current_delta",I.source.pin,d.current);
  const ops=[
    {from:d.header_change.before,to:d.header_change.after},
    {from:"open Agent107.FoldedTransducer\n",to:"open Agent107.FoldedTransducer\nopen Agent104.DFASafety.FinitePrefixCertificate\n"},
    {from:"set_option Elab.async false\n",to:"set_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\n"},
    {from:d.insertion_anchor,to:d.inserted_source+d.insertion_anchor}
  ];
  let forward=old;for(let i=0;i<ops.length;i++){equal("delta/"+i+"/unique_forward",forward.split(ops[i].from).length-1,1);forward=forward.replace(ops[i].from,ops[i].to);}
  equal("delta/forward_exact",forward,s);
  let inverse=s;for(let i=ops.length-1;i>=0;i--){equal("delta/"+i+"/unique_inverse",inverse.split(ops[i].to).length-1,1);inverse=inverse.replace(ops[i].to,ops[i].from);}
  equal("delta/inverse_exact",inverse,old);
  const literalBody=x=>x.slice(x.indexOf("def acceptedSide"),x.indexOf("#print axioms rightmost_mod8_distinguishes")+"#print axioms rightmost_mod8_distinguishes".length);
  equal("old_literal_bodies/byte_exact",literalBody(s),literalBody(old));
  const words=text=>[...text.matchAll(/⟨\[([0-9, ]*)\], (none|some [0-9]+)⟩/g)].map(x=>({pairs:x[1].trim()?x[1].split(",").map(z=>Number(z.trim())):[],center:x[2]==="none"?null:Number(x[2].slice(5))}));
  const def=n=>s.slice(s.indexOf("def "+n+" "),s.indexOf("\n\n",s.indexOf("def "+n+" ")));
  const left=words(def("acceptedSide"))[0],negative=words(def("negativeInput"))[0],anchor=words(def("positiveAnchor"))[0];
  const positive=words(def("savedPositiveTail")),tail=words(def("negativeTail"));
  equal("witness/alias_count",w.aliasLinks.length,1);
  equal("witness/split",w.aliasLinks[0].beforeImplication,10);
  equal("witness/length",w.chain.length,16);
  equal("source/positive_count",positive.length,10);
  equal("source/negative_count",tail.length,6);
  equal("source/accepted_side",left,w.aliasLinks[0].acceptedWord);
  equal("source/negative_input",negative,w.aliasLinks[0].physicalInput);
  equal("source/anchor",anchor,w.rootWord);
  equal("source/positive_first_input",anchor,w.chain[0].input);
  for(let i=0;i<10;i++){
    equal("positive/"+i+"/saved_output",positive[i],w.chain[i].output);
    if(i>0)equal("positive/"+i+"/saved_input",positive[i-1],w.chain[i].input);
  }
  equal("positive/last_is_accepted_side",positive.at(-1),left);
  equal("negative/first_input",negative,w.chain[10].input);
  for(let i=0;i<6;i++){
    equal("negative/"+i+"/saved_output",tail[i],w.chain[10+i].output);
    if(i>0)equal("negative/"+i+"/saved_input",tail[i-1],w.chain[10+i].input);
  }
  equal("negative/terminal_word",tail.at(-1),w.terminalWord);
  equal("source/direct_import",s.split("\n").filter(x=>x.startsWith("import ")),["import "+r.direct_import]);
  equal("source/old_printed_endpoints",[...old.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),["same_complete_mod4_word","every_mod4_only_summary_agrees","rightmost_mod8_distinguishes"]);
  const prints=[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  equal("source/new_printed_endpoints",prints.slice(3),r.new_endpoints);
  equal("source/total_printed_endpoints",prints.length,7);
  need("source/new_negative_obligation_exact",s.includes("theorem negative_chain_checked :\n    checkBadChain negativeInput negativeTail = true := by\n  decide +kernel"),"New obligation remains uncompiled");
  need("source/no_positive_check_discharge",s.includes("(hprefix : checkForwardChain positiveAnchor savedPositiveTail = true)")&&!/theorem\s+\w+\s*:\s*\n?\s*checkForwardChain positiveAnchor/.test(s),"Positive physical predicates remain a premise");
  need("source/anchor_explicit",s.includes("(hanchor : M.accepts positiveAnchor)"),"No quotient-alias-to-seed-reachability inference");
  need("source/accepted_side_explicit",s.includes("(hp : M.accepts acceptedSide)"),"Necessary separation requires positive acceptance");
  need("source/negative_API_exact",s.includes("badChain_rejected M hc hs negativeInput negativeTail negative_chain_checked"),I.core.pin);
  need("source/separation_API_exact",s.includes("common_suffix_distinguishes M acceptedSide.pairs negativeInput.pairs []\n    (some 8)"),"Empty suffix, identical center 8");
  need("source/forward_API_exact",s.includes("forwardChain_accepted M hc positiveAnchor savedPositiveTail hprefix hanchor\n    acceptedSide (by decide +kernel)"),"Only finite list-membership discharge is new here");
  need("Core/negative_terminal_requires_Ready_and_FiniteBad",I.core.raw.includes("| [] => decide (Ready w) && decide (FiniteBad w)"),"No singleton rejection shortcut");
  need("Core/negative_cons_requires_Ready_and_step",I.core.raw.includes("| v :: vs => decide (Ready w) && decide (stepWord w = v) &&\n      checkBadChain v vs"),"Six new physical edges await compilation");
  need("Core/rejection_requires_Closed_and_Safe",I.core.raw.includes("(hc : Closed M) (hs : Safe M) (w : Word) (ws : List Word)"),"Conditional rejection");
  need("source/no_holes",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(s.replace(/^#print axioms.*$/gm,"")),"No proof placeholders");
  equal("scope/UNCOMPILED",r.Lean_status,"UNCOMPILED");
  equal("scope/no_full_acceptance",r.full_kernel_acceptance,false);
  equal("scope/prior_source_uncompiled",d.old_source_compiler_invocations,0);
  equal("scope/current_source_uncompiled",d.new_source_compiler_invocations,0);
  equal("scope/source_lookup_status",parse("supplier_lookup").status,"NO_EXISTING_COMPILED_SUPPLIER_IDENTIFIED_IN_BOUNDED_SCOPE");
  equal("scope/saved_witness_not_physical_seed_trajectory",w.physicalSeedTrajectory,false);
  return {schema:"P196_ROLLING_COLLISION_INDEPENDENT_SOURCE_DATA_CHECKS_V1",scope:"Literal and API comparison only; no physical/checker execution",passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,checks:out,endpoint_order:prints,source_derivative_operations:ops};
}