function checkAuthorPacket(I,H) {
 const checks=[];
 const check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 check("complete subject bytes",same(H.pin(I.subject.text),I.subject.pin));
 const S=new Map(I.sources.map(s=>[s.module,s]));
 for(const s of I.sources)check("source bytes "+s.module,same(H.pin(s.text),s.pin));
 for(const d of I.api.own_declarations){
  check("own full segment "+d.name,I.subject.text.slice(d.source_offset,d.source_offset+d.full.length)===d.full);
  check("own complete split "+d.name,d.type+d.separator+d.body===d.full);
  for(const k of ["full","type","body"])check("own "+k+" pin "+d.name,same(H.pin(d[k]),d[k+"_pin"]));
 }
 for(const d of I.api.called_project_declarations){
  const s=S.get(d.module);
  check("called source pin "+d.name,!!s&&same(d.source,s.pin));
  check("called full segment "+d.name,s.text.slice(d.source_offset,d.source_offset+d.full.length)===d.full);
  check("called complete split "+d.name,d.type+d.separator+d.body===d.full);
  for(const k of ["full","type","body"])check("called "+k+" pin "+d.name,same(H.pin(d[k]),d[k+"_pin"]));
 }
 const text=I.subject.text;
 check("six complete declarations",I.api.own_declarations.length===6);
 check("three exact prints",same(text.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>"W20ScalarT240.ThreeColumnFiveRowCarrySupport."+l.slice(14)),I.api.printed_declarations)&&I.api.printed_declarations.length===3);
 const wrapper=I.api.own_declarations.find(d=>d.name==="caps_phase20_low_twelve_three_column_correlated_carries");
 check("original fifteen binder text exact",wrapper.type.includes("\n"+I.original_contract+" :\n    15≤width →"));
 check("explicit conditional width15",wrapper.type.includes("15≤width →"));
 check("no extra preimage or future premise",!/[(:]\s*(?:preimage|future|saved|witness|code)[^\n]*:/.test(wrapper.type));
 check("no forbidden proof escape",!(/\b(?:sorry|admit|unsafe|native_decide|by_contra)\b|^axiom\s/m.test(text)));
 check("no new finite tree checker or transport",!/^def\s+(?:fiveRowStepClaim|treeStepClaim)|^theorem\s+caps_five_row_tagged_tree_forward_mem/m.test(text));
 for(const s of [21,22,23,24,25]){
  const n=s===25?11:12;
  check("actual row facts "+s,text.includes("have f"+s+" : RowFacts (b+"+s+") (Q "+s+") "+n));
  check("existing projection call "+s,text.includes("caps_three_column_row_facts width rows hc b hb "+s+" (by decide) "+n));
  check("actual projected carry rewrite "+s,text.includes("f"+s+".projected_eq"));
 }
 for(const s of [21,22,23,24]){
  check("short edge call "+s,text.includes("have e"+s+" := caps_window_partial_edge width rows hc b hb "+s));
  check("extended edge call "+s,text.includes("have a"+s+" := caps_window_partial_edge width rows hc b hb "+s));
  const target=s===24?11:12,extendedTarget=s===24?14:15;
  check("short source target schedule "+s,text.includes("partialEdgeB "+s+" ((Q "+s+").take 12) ((Q "+(s+1)+").take "+target+")"));
  check("extended source target schedule "+s,text.includes("partialEdgeB "+s+" ((Q "+s+").take 15) ((Q "+(s+1)+").take "+extendedTarget+")"));
 }
 check("future code order explicit",text.includes("c22+2*c23+4*c24="));
 check("actual low carry identity",text.includes("lowOffset.symm.trans lowAbsolute"));
 check("existing closed cell theorem only",text.includes("have compatible := caps_closedCellB_eq_false"));
 check("actual original incoming theorem reused",text.includes("Terminal21IncomingTwelfth.caps_phase21_incoming_twelfth"));
 check("existing extended predicate used",text.includes("hw15 extendedCellB extended_cell_closed"));
 const records=I.closure.records,map=new Map(records.map(r=>[r.module,r]));
 for(const r of records){
  check("unique reachable module "+r.module,records.filter(x=>x.module===r.module).length===1);
  for(const dep of r.imports)if(dep.startsWith("P196."))check("resolved import "+r.module+" -> "+dep,map.has(dep));
 }
 check("no 195 outcome promoted",records.filter(r=>r.status==="NATIVE195_ORIGINAL_OUTCOME_UNOBSERVED").length===4);
 check("existing unknown history retained",map.get("P196.W20ScalarT240.Terminal21IncomingTwelfth").prior_native103_outcome==="UNKNOWN");
 check("four direct imports exact",same(text.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim()),map.get(I.closure.root).imports));
 check("all execution counters zero",Object.values(I.execution).every(v=>v===0));
 return {schema:"p196-three-column-five-row-author-comparison-v1",status:"AUTHOR_STATIC_CHECKS_PASS_NOT_INDEPENDENT_PEER",subject:I.subject.pin,checks,summary:{checks:checks.length,passed:checks.filter(x=>x.pass).length,own_declarations:I.api.own_declarations.length,called_apis:I.api.called_project_declarations.length,imports:I.closure.counts},execution:I.execution};
}
