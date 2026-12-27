function checkForced24Preparation(B,H){
 const out=[],check=(id,pass,detail)=>out.push({id,pass:!!pass,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const I=B.input.value,P=B.projection.value,C=B.boundary.value,api=B.prior_api.value,T=B.trees.value;
 for(const [n,p]of Object.entries(C.bindings)){const f=B[n];check("binding:"+n,!!f&&eq(H.pin(f.text),p),p);}
 check("source-pin",eq(B.source.pin,C.exact_source),C.exact_source);
 const start=B.source.text.indexOf("def forced24_0Tree :"),end=B.source.text.indexOf("\ndef forced24_0At :",start),segment=B.source.text.slice(start,end);
 const rows=[...segment.matchAll(/\[(\d+(?:,\d+)*)\]/g)].map(m=>m[1].split(",").map(Number));
 check("source-segment",start>=0&&end>start&&B.source.text.includes("def forced24_0At : List (List Nat) :=\n  members forced24_0Tree"),{start,end});
 check("all-4504",rows.length===4504&&I.source_rows.length===4504&&P.rows.length===4504,{source:rows.length,input:I.source_rows.length,projection:P.rows.length});
 for(let j=0;j<rows.length;j++)check("source-row:"+j,eq(rows[j],I.source_rows[j])&&eq(rows[j],P.rows[j])&&rows[j].length===15&&rows[j].every(n=>Number.isInteger(n)&&0<=n&&n<=18),null);
 check("unique-source",new Set(rows.map(JSON.stringify)).size===4504,null);
 const oldRecord=api.records.find(r=>r.name==="residual24Rows"),oldRows=[...oldRecord.body.matchAll(/\[(\d+(?:,\d+)*)\]/g)].map(m=>m[1].split(",").map(Number)),set=new Set(rows.map(JSON.stringify));
 check("old54-disjoint",oldRows.length===54&&oldRows.every(q=>!set.has(JSON.stringify(q))),{old_rows:oldRows.length});
 check("scope-input-boundary",eq(I.scope,C.scope),C.scope);
 check("source-definition",eq(I.source_definition,C.exact_source)&&I.source_definition_name==="W20ScalarT240.Terminal22Selected16Fresh.forced24_0At",null);
 let forward=B.old_program.text;for(const [j,[a,b]]of B.inverse.value.substitutions.entries()){check("delta-old-unique:"+j,forward.split(a).length-1===1,{old:a,current:b});forward=forward.replace(a,b);}
 check("whole-forward",forward===B.evaluator.text,B.evaluator.pin);
 let reverse=B.evaluator.text;for(const [j,[a,b]]of [...B.inverse.value.substitutions].reverse().entries()){check("delta-current-unique:"+j,reverse.split(b).length-1===1,{current:b});reverse=reverse.replace(b,a);}
 check("whole-inverse",reverse===B.old_program.text,B.old_program.pin);
 const a=B.old_program.text.indexOf("  const getD="),b=B.old_program.text.indexOf("  let outcome="),aa=B.evaluator.text.indexOf("  const getD="),bb=B.evaluator.text.indexOf("  let outcome=");
 check("entire-physical-gate-guard-tree-block",B.old_program.text.slice(a,b)===B.evaluator.text.slice(aa,bb),{old_start:a,new_start:aa,bytes:H.utf8(B.evaluator.text.slice(aa,bb)).length});
 check("exact-target-ast-pin",eq(B.trees.pin,B.inverse.value.exact_target_ast)&&eq(I.forest_order,T.forest_order),B.trees.pin);
 for(const r of api.records){for(const k of ["full","type","body"])check("retained-api-pin:"+r.qualified_name+":"+k,eq(H.pin(r[k]),r[k+"_pin"]),null);check("retained-api-assembly:"+r.qualified_name,r.type+r.separator+r.body===r.full,null);}
 function parseTree(text){const ts=text.match(/\(|\)|\.node|\.empty|\[(?:\d+(?:,\d+)*)?\]/g)||[];let i=0;function go(){const t=ts[i++];if(t===".empty")return null;if(t==="("){const n=go();if(ts[i++]!==")")throw Error("tree close");return n;}if(t!==".node")throw Error("tree token "+t);const l=go(),q=JSON.parse(ts[i++]),r=go();return[l,q,r];}const tree=go();if(i!==ts.length)throw Error("tree trailing");return tree;}
 for(const [name,t]of Object.entries(T.trees)){const r=api.records.find(x=>x.qualified_name===t.declaration.qualified_name);check("target-declaration:"+name,!!r&&eq(r.source,t.declaration.source)&&eq(r.full_pin,t.declaration.full_pin),t.declaration);if(r)check("target-ast-literal:"+name,eq(parseTree(r.body),t.ast),{full_pin:r.full_pin});}
 const spec=api.records.find(r=>r.name==="leftRows");const left=JSON.parse(spec.body.trim());check("leftRows-exact",eq(left,I.left_rows),spec.full_pin);
 const old=B.old_conditional.text,current=B.conditional_actual_source.text;
 const oldProof=old.slice(old.indexOf(" := by\n",old.indexOf("theorem caps_step24_of_certificate"))),newProof=current.slice(current.indexOf(" := by\n",current.indexOf("theorem caps_step24_of_certificate")));
 check("actual-proof-exact-source-substitution",newProof.replaceAll("Terminal22Selected16Fresh.forced24_0At","Terminal22Selected16FreshPhase23Code1Residual.residual24Rows").replaceAll("Terminal22Selected16FreshForced24Code0Step","Terminal22Selected16FreshResidual24Step")===oldProof,null);
 check("actual-full-code-condition",current.includes("(hremaining : code.val/4=0)")&&current.includes("(code : Fin 8)")&&current.includes("code.val=\n      highCarry")&&current.includes("gates.2.2.2.2")&&current.includes("guards.2.2.1"),null);
 check("actual-same-row-target-depths",current.includes("24 (by decide) 15 (by decide) hw15")&&[12,13,14].every(n=>current.includes("(rows.getD (b+25) []).take "+n)),null);
 check("oneGuard-imported",B.earlier_tree25.text.includes("import P196.W20ScalarT240.Terminal22Preimage171EarlierGuards"),B.earlier_tree25.pin);
 const e=B.evaluator.text,d=B.driver.text;
 check("both-inlets",e.includes("for(const inward of [0,1])"),null);
 check("bounded-loop",e.includes("sourceIndex<input.source_rows.length")&&e.includes("counts.obligations<limits.max_obligations"),null);
 check("full-antecedent",e.includes("const antecedent=gate.value&&edge.value&&guard;")&&e.includes("const implication=!antecedent||covered;"),null);
 check("missing-complete-trace-reference",e.includes("traces.push(trace)")&&e.includes("missing_target_ordinals:missing.map(trace=>trace.ordinal)"),null);
 check("source-only-domain",eq(C.scope.original_packed_codes,[0,1,2,3])&&C.scope.complete_obligations===9008&&C.scope.source_rows===4504&&C.scope.phase===24&&C.scope.target_phase===25,null);
 check("literal-limits",C.limits.max_obligations===9008&&C.limits.wall_ms===15000&&C.limits.max_output_bytes===33554432&&C.retry_allowed===false,C.limits);
 check("trace-bound-reserve",e.includes("traceBytes>=limits.max_output_bytes-131072")&&e.includes("traceLength<65536"),null);
 const latch=d.indexOf('store("cp208_forced24_execution_latch",consumed)'),retain=d.indexOf('await retain("CONSUMED.json"'),evaluate=d.indexOf("result=evaluate(");
 check("latch-and-remote-consumed-before-only-evaluation",latch>=0&&latch<retain&&retain<evaluate&&(d.match(/result=evaluate\(/g)||[]).length===1,{latch,retain,evaluate});
 check("attempt-no-retry",d.includes('require(!load("cp208_forced24_execution_latch")')&&d.includes("release.value.retry_allowed===false"),null);
 check("release-boundary-binding",d.includes('release.value.status==="RELEASED_SINGLE_FIXED_EVALUATION"')&&d.includes("JSON.stringify(release.value.boundary)===JSON.stringify(boundary.pin)"),null);
 check("all-text-bindings-before-evaluate",d.indexOf("JSON.stringify(H.pin(a.text))")<latch,null);
 check("original-before-output-retention",d.indexOf('store("cp208_forced24_original_result_value",result)')<d.indexOf('await retain("RESULT.part"'),null);
 check("full-chunked-retention",d.includes("offset<text.length;offset+=250000")&&d.includes('await retain("RESULT_TRANSPORT.json"')&&d.includes('await retain("EXECUTION.json"'),null);
 check("receipt-limits-and-failure",d.includes("within_output_bound:pin.bytes<=boundary.value.limits.max_output_bytes")&&d.includes("within_wall_bound:evaluatorElapsed<=boundary.value.limits.wall_ms")&&d.includes('outcome:"EXCEPTION_NO_RETRY"'),null);
 check("no-subject-escape",!/(^|\W)(sorry|admit|native_decide)(\W|$)/.test(current),null);
 return {schema:"p196-forced24-code0-preparation-independent-comparison-v1",status:out.every(x=>x.pass)?"PASS_SOURCE_INPUT_CONTROL_NOT_INVOKED":"REVIEWER_OR_SOURCE_FAILURE",counts:{checks:out.length,failed:out.filter(x=>!x.pass).length,source_rows:rows.length,both_bit_obligations:9008,retained_api:api.records.length,target_trees:Object.keys(T.trees).length},checks:out,qualifications:["The finite implication is not evaluated and no Certificate instance is asserted.","Acceptance requires the original complete result and both receipt bounds; missing targets must remain explicit.","The old54 attempt and old4238 attempt/result are untouched."]};
}