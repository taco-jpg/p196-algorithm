function inspect(I) {
 const {H,U}=new Function(I.hashAndParser+";return{H,U};")();
 const p=H.textPin(I.source.raw);
 if(["bytes","sha256","git_blob"].some(k=>p[k]!==I.source.pin[k]))throw Error("Source identity");
 const sig=U.signature(I.source.raw,"actual196_incoming_clock00111_two_rank_refined");
 const names="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" ");
 if(JSON.stringify(sig.names)!==JSON.stringify(names))throw Error("Original24 signature");
 const line=I.source.raw.split("\n").find(x=>x.startsWith("def retainedQuadruples :"));
 if(!line)throw Error("Literal retainedQuadruples definition");
 const rows=[...line.matchAll(/\(\[([0-9,]+)\],\[([0-9,]+)\],\[([0-9,]+)\],\[([0-9,]+)\]\)/g)]
  .map(m=>m.slice(1).map(x=>x.split(",").map(Number)));
 if(rows.length!==11)throw Error("Literal row extraction");
 return {
 schema:"p196-original24-r-seven-eight-existing-correlation-inspection-v1",
 status:"BOUNDED_READ_ONLY_API_AND_LITERAL_TABLE_PROJECTION",
 source:p,module:"P196.Direct196Nongrowth.ActualElevenTwoRankRefinedClock00111",
 endpoint:"actual196_incoming_clock00111_two_rank_refined",arity:24,completePublicType:sig.source_type,
 qCall:"tau q.c q.b q.f q.a q.e q.d q.C q.B q.U q.V q.W q.L q.r q.hc q.hb q.hf q.ha q.he q.hd q.hL q.hr0 q.hr1 q.hcurrent",
 projectionLedger:[
  {path:"h.1",meaning:"complete retained parent result"},
  {path:"h.1.1.2.1",meaning:"wordPrefix (columnSum q.a q.V) 5 = [9,16,11,9,q.r+7]"},
  {path:"h.2.1",meaning:"correlated F/B/C retainedTriples membership"},
  {path:"h.2.2.1",meaning:"correlated A/F/B/C retainedQuadruples membership"},
  {path:"h.2.2.2.1",meaning:"columnSum q.f q.U 3 = 5"},
  {path:"h.2.2.2.2",meaning:"F second/third pair (7,4) or (16,13)"},
  {path:"h.1.2.2.1",meaning:"q.L = q.C + 3"},
  {path:"h.1.2.2.2.1",meaning:"same C/B/F/A/E whole-width carry pattern [0,0,1,1,1]"}
 ],
 literalDefinition:line,literalRows:rows,
 r7:{condition:"q.r = 7, so A fifth = 14",correlatedAFBC:rows.filter(x=>x[0][4]===14)},
 r8:{condition:"q.r = 8, so A fifth = 15",correlatedAFBC:rows.filter(x=>x[0][4]===15)},
 consequences:[
  "For r=7: three retained alternatives; F fifth is 9 or 18.",
  "For r=8: two retained alternatives; F fifth is 9.",
  "For r=7 and F fifth18, the only displayed retained row has C prefix [4,14,2,16,8].",
  "All selected rows retain F fourth5 and F second/third pair (7,4) or (16,13).",
  "All r=5..8 occur in this projection; this is not an unconditional r=6 export."
 ],
 provenance:"Only exact existing source/type and literal list entries were read. No checked_filter, checked_triple_filter, checked_fourth_and_pair, theorem proof, classifier, or native suite was executed. These correlations are under the entire Original24 public domain. No actual witness existence follows from a table entry.",
 native:"NOT_INSPECTED_OR_PROMOTED",oldProofReplay:0,newLeanProofs:0
 };
}