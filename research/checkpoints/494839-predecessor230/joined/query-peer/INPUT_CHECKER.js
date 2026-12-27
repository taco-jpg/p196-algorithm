function checkSharedWordInputs(x,H){
 const checks=[],q=(id,p)=>checks.push({id,pass:!!p}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 q("prior_whole",pin(H.pin(x.priorText),x.input.prior_graph));q("prior_input",pin(H.pin(x.priorInputText),x.input.prior_input));
 q("prior_parsed",eq(JSON.parse(x.priorText),x.prior));q("prior_counts",x.prior.states.length===640&&x.prior.transitions.length===12160&&x.prior.first_transitions.length===2);
 q("input_bases",eq(x.input.incoming_bases,x.priorInput.bases));q("input_cases",eq(x.input.cases,x.priorInput.cases));
 q("outgoing_derivation",eq(x.input.outgoing_bases,x.derivation.bases));
 const left=x.spec.match(/def leftRows : List \(List Nat\) := (\[[\s\S]*?\n\])/);
 q("left_rows",!!left&&eq(JSON.parse(left[1]),x.derivation.leftRows));
 q("scalar_list",x.spec.includes("([8,16,14,10,2,4] : List Nat)")&&eq(x.derivation.scalarList,[8,16,14,10,2,4]));
 q("derivation_source",pin(H.pin(x.spec),x.derivation.source));
 for(const b of x.input.outgoing_bases){
  const ib=x.input.incoming_bases.find(v=>v.base===b.base),id="base"+b.base;
  q(id+":shared_ports",b.initial[0]===ib.low_inlets[2]&&b.initial[1]===ib.high_exits[2]);
  q(id+":shared_scalar",b.scalar_tails[0]===ib.scalar_tails[2]&&b.scalar_carries[0]===ib.scalar_carries[2]);
  q(id+":phases",eq(b.phases,[73,74,75,76].map(t=>b.base+t)));
  q(id+":bounded",b.initial.length===9&&b.initial.slice(0,8).every(v=>v===0||v===1)&&b.initial[8]>=0&&b.initial[8]<=9);
  const es=x.prior.base_endings.find(v=>v.base===b.base).terminal_edges;
  q(id+":unique_end_edges",es.length===40&&new Set(es.map(e=>e.edge)).size===40);
  q(id+":saved_scalar",es.every(e=>e.closure.last_C===b.scalar_tails[0]));
 }
 for(let i=0;i<48;i++){
  const c=x.input.cases[i],a=i%16<8?4:8;
  q("case"+i+":id_base",c.id===i&&c.base===80*Math.floor(i/16));
  q("case"+i+":A",eq(c.prefixA,[13,6,a]));q("case"+i+":B",eq(c.prefixB,[7,13,a===4?8:17]));
  q("case"+i+":C",eq(c.prefixC,[11,12,11+i%8]));q("case"+i+":H3",c.actual_highA_after3===(a===4?0:1));
 }
 const keys=x.input.cases.map(c=>{const b=x.input.outgoing_bases.find(v=>v.base===c.base),ib=x.input.incoming_bases.find(v=>v.base===c.base);return JSON.stringify([c.prefixA,c.prefixB,c.prefixC,b.initial,ib.low_inlets,ib.high_exits]);});
 q("family16",new Set(keys).size===16);q("shared_state_bound",640*2560/4===x.input.limits.max_product_states);
 q("scope",x.input.minimum_width===23&&x.input.invocations===0&&x.input.cases.length===48);
 q("limits",eq(x.input.limits,{wall_ms:45000,max_product_states:409600,max_product_edges:2000000,max_candidate_checks:70000000,max_retained_json_bytes:67108864,witness_min_width:23,max_graph_traversals:70000000,max_retained_units:4000000}));
 for(const [n,p] of Object.entries(x.input.sources))q("source:"+n,typeof x.sourceBindings[n]==="string"&&pin(H.pin(x.sourceBindings[n]),p));
 const anchors=[
 'const key=code*38+a*2+ha;',
 'require(s[4]===t[0]&&s[5]===t[1],"SHARED_CUT_MISMATCH");',
 'require(n[4]===ob.initial[0]&&n[5]===ob.initial[1],"FIRST_NO_EMISSION");',
 'for(let i=1;i<4;i++)',
 'outgoingBranches(p.outgoingState,e[4],n[5])',
 's[0]!==n[4]||s[1]!==n[5]',
 'for(let id=0;id<result.nodes.length;id++)',
 'const oldMap=new Map(oldEnd.terminal_edges.map(x=>[x.edge,x.closure]))',
 'outgoingBranches(oo,cl.last_C,ob.scalar_carries[0])',
 'o.letters.some((x,j)=>x!==ob.scalar_tails[j+1])',
 's.slice(0,8).every((x,j)=>x===c[Math.floor(j/2)])',
 'd[1]+s[8]===t[2]',
 'for(let width=5;width<=22;width++)',
 'for(let j=0;j<queue.length;j++)',
 'const end=accepting.find(e=>reached.has(e.from));',
 'incomingRecords.slice(1).map(e=>e[4]).concat([ending.last_C])',
 'outCodes.length===W+1',
 'require(W>=input.minimum_width,"WITNESS_TOO_SHORT");',
 'result.status="PARTIAL_BOUND_OR_ERROR_PRESERVED";'
 ];anchors.forEach((s,i)=>q("program_mapping"+i,x.program.includes(s)));
 q("driver_inverse_old",x.driverInverse.old_source===x.driverOld);q("driver_inverse_new",x.driverInverse.new_source===x.driver);
 q("driver_old_pin",pin(H.pin(x.driverOld),x.driverInverse.before));q("driver_new_pin",pin(H.pin(x.driver),x.driverInverse.after));
 const ds=[
 'markStarted(start);','const result=fn(input,prior);','retainRaw(result);',
 'const text=JSON.stringify(result)+"\\n";','const pin=H.pin(text);',
 'pin.bytes<=input.limits.max_retained_json_bytes',
 'elapsed<=input.limits.wall_ms',
 'completeness_adopted:within&&withinWall&&result.status==="COMPLETE_EXACT_FINITE_RELATION_ANALYSIS"',
 'RAW_RESULT_RETAINED_FINALIZATION_FAILED_NO_ADOPTION'
 ];ds.forEach((s,i)=>q("driver_mapping"+i,x.driver.includes(s)));
 q("driver_order",x.driver.indexOf("markStarted(start)")<x.driver.indexOf("fn(input,prior)")&&x.driver.indexOf("retainRaw(result)")<x.driver.indexOf("JSON.stringify(result)")&&x.driver.indexOf("H.pin(text)")<x.driver.indexOf("finished=Date.now()"));
 q("single_call",x.driver.split("fn(input,prior)").length===2);
 q("hashes_pinned",x.driver.includes(JSON.stringify(H.pin(x.program)))&&x.driver.includes(JSON.stringify(H.pin(x.inputText)))&&x.driver.includes(JSON.stringify(H.pin(x.priorText))));
 return{schema:"p196-shared-word-product-input-control-independent-check-v1",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),operations:{subject_invocations:0,prior_graph_regeneration:0,physical:0,native:0}};
}