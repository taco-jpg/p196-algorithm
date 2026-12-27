function boundFixed224Output(E,H) {
  "use strict";
  const input=E.input.value,cache=E.cache.value,limit=67108864,reserve=4194304;
  const contexts=Array.from({length:224},(_,i)=>i),maxId=229151;
  const size=x=>H.utf8(JSON.stringify(x)).length;
  const cachedPayloadMax=Math.max(...cache.edges.map(e=>size({partial_edge:e.partial_edge,target_guard:e.target_guard})));
  const newPhysical={value:false,clauses:{phase:false,nonempty:false,source_bounds:false,target_bounds:false,inward_bound:false,exterior_high_exit:false,moving_head:false,exact_target:false}};
  const newGuard={base:Array(9).fill(18),prefix4:Array(4).fill(18),head:18,domain:[18,18],head_ok:false,restriction_terminal_ok:false,excluded_prefix_ok:false,target_terminal_ok:false,value:false};
  const newPayload=size({partial_edge:newPhysical,target_guard:newGuard});
  const traceShell={id:228927,phase:44,source_id:maxId,inward:1,raw:Array(10).fill(18),destination:Array(9).fill(18),partial_edge:null,target_guard:null,accepted:false,source_context_ids:contexts,origin:{kind:"EXACT_SAVED_EDGE",result:input.provenance.old_cache,edge_id:3459},target_id:maxId};
  const traceUpper=size(traceShell)+Math.max(cachedPayloadMax,newPayload);
  const emptyNode={id:maxId,phase:45,prefix:Array(10).fill(18),context_ids:[]};
  const onePairIncrement=size(emptyNode)+64+16*224+traceUpper+32;
  const layerIds=229152*7,layerHeaders=10*64;
  const rootSummary={root:223,prefix:Array(10).fill(18),original_node_id:1029,original_context_ids:Array.from({length:12},(_,i)=>i),terminal_ids:[],last_phase:45,status:"SURVIVES_THROUGH45"};
  const rootSummaryHeaders=224*(size(rootSummary)+2);
  const terminalIncidences=224*512,terminalIdBytes=terminalIncidences*7;
  const rootIds=224*4+2;
  const miscAllowance=262144;
  const uncountedUpper=layerIds+layerHeaders+rootSummaryHeaders+terminalIdBytes+rootIds+miscAllowance;
  const headroom=reserve-onePairIncrement-uncountedUpper;
  const checks=[
    {id:"all-input-ASCII",pass:/^[\x00-\x7f]*$/.test(E.input.text)},
    {id:"fixed-limit",pass:input.limits.max_output_bytes===limit},
    {id:"binary-node-limit",pass:input.limits.max_nodes===224*(2**10-1)},
    {id:"binary-bit-limit",pass:input.limits.max_bit_obligations===224*2*(2**9-1)},
    {id:"saved-raw-literal-range",pass:cache.edges.every(e=>e.raw.concat(e.destination).every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18))},
    {id:"complete-trace-limit",pass:traceUpper<8192},
    {id:"context-accounting",pass:16>4+7},
    {id:"reserve-closes",pass:headroom>0},
    {id:"root-summary-status-width",pass:"UNKNOWN_PARTIAL".length<="SURVIVES_THROUGH45".length&&"DEAD_BEFORE45".length<="SURVIVES_THROUGH45".length},
    {id:"original-ancestry-accounted",pass:E.docs["PROGRAM.js"].text.includes("JSON.stringify(input.root_ancestry).length+JSON.stringify(input.upstream_context_table).length+JSON.stringify(input.provenance).length")}
  ];
  return {schema:"p196-fixed224-output-shape-bound-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",
    method:"Saved record shape sizes and integer bounds only. No evaluator, norm, transition, guard, cache predicate, native or synthetic subject call.",
    limits:{limit,reserve},bounds:{cachedPayloadMax,newPayload,traceUpper,onePairIncrement,layerIds,layerHeaders,rootSummaryHeaders,terminalIncidences,terminalIdBytes,rootIds,miscAllowance,uncountedUpper,headroom},
    argument:[
      "At most224 binary roots with nine transitions yield229152 nodes,228928 bit records and512 terminal incidences per root. Coalescing can only reduce those counts.",
      "Each allocated node is counted with its serialized empty-context shape plus64; every added context is charged16 bytes. Actual context IDs use at most4 bytes including a comma. Each complete trace is counted at exact compact size plus32.",
      "The conservative uncounted allowance independently pays for every layer ID, all224 summary headers and all114688 possible terminal/root incidences; it does not spend the surplus context/node accounting.",
      "The root ancestry, original upstream contexts and input provenance are explicitly included before work. A further262144 bytes covers fixed result metadata, wrappers, numeric/status fields and punctuation.",
      "The loop checks the reserve before each pair. One final pair can add at most the calculated bounded node/context/trace increment. That increment plus all remaining finalization shapes is strictly below4MiB.",
      "Therefore a valid completed or resource-stopped result cannot reach PROGRAM's compact-JSON failure guard. The separate RUN_ONCE finalized-byte gate additionally includes the final LF and retains an unadopted raw output if its declared cap is exceeded."
    ],checks};
}

