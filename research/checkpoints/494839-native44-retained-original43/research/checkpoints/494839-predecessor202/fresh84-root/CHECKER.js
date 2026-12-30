function reviewFresh84(C,H){
 const rec=[],ck=(name,pass,detail=null)=>rec.push({name,pass:!!pass,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pe=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const G=n=>C.files[n],I=G("INPUT.json").value,A=G("COMPLETE_API.json").value,L=G("LITERAL_BINDINGS.json").value,B=G("BOUNDARY.json").value;
 for(const [n,f]of Object.entries(C.files))ck("whole "+n,pe(H.pin(f.text),f.pin));
 const source=new Map(A.whole_sources.map(s=>[s.pin.git_blob,s]));
 ck("41 API records and17 whole sources",A.records.length===41&&source.size===17);
 for(const s of A.whole_sources){const f=Object.values(C.files).find(x=>x.pin.git_blob===s.pin.git_blob);ck("whole source "+s.module,pe(H.pin(s.text),s.pin)&&f&&f.text===s.text);}
 for(const r of A.records){const s=source.get(r.source.git_blob);ck("record full body "+r.qualified_name,s&&r.type+r.separator+r.body===r.full&&pe(H.pin(r.full),r.full_pin)&&pe(H.pin(r.type),r.type_pin)&&pe(H.pin(r.body),r.body_pin));
   ck("record exact UTF8 interval "+r.qualified_name,s&&eq(H.utf8(s.text).slice(r.start_byte,r.end_byte),H.utf8(r.full)));
 }
 function inverse(label,base,current,pinName,n){const inv=G(pinName).value;ck(label+" baseline",pe(H.pin(G(base).text),inv.baseline));ck(label+" current",pe(H.pin(G(current).text),inv.current));ck(label+" operations",inv.operations.length===n);let s=G(base).text;for(const [i,x]of inv.operations.entries()){ck(label+" unique before"+i,s.split(x.before).length===2);s=s.replace(x.before,x.after);}ck(label+" whole forward",s===G(current).text);for(const [i,x]of [...inv.operations].reverse().entries()){ck(label+" unique after"+i,s.split(x.after).length===2);s=s.replace(x.after,x.before);}ck(label+" whole inverse",s===G(base).text);}
 inverse("program","history/PRIOR_PROGRAM.js","PROGRAM.js","PROGRAM_INVERSE.json",8);
 inverse("driver","history/PRIOR_RUN_ONCE.js","RUN_ONCE.js","DRIVER_INVERSE.json",3);
 ck("scope",I.phase===45&&I.depth===7&&I.query_rows.length===84&&I.query_count===84&&I.query_bindings.length===84);
 ck("providers",eq(I.provider_groups.map(g=>[g.group_id,g.count,g.rows.length]),[["earlier_one45",135,135],["pending_third45",93,93]]));
 ck("fixed bounds",eq(I.limits,{wall_ms:10000,output_utf8_bytes:262144,max_row_pairs:19152})&&eq(I.limits,B.limits));
 ck("boundary bindings",pe(B.input,G("INPUT.json").pin)&&pe(B.program,G("PROGRAM.js").pin)&&pe(B.complete_api,G("COMPLETE_API.json").pin));
 const prior=G("history/PRIOR_INPUT.json").value;
 ck("provider135 original ordered input",eq(I.provider_groups[0].rows,prior.provider_rows));
 ck("provider93 original ordered input",eq(I.provider_groups[1].rows,prior.query_rows));
 for(const [j,g]of I.provider_groups.entries())ck("provider unique Nat7 "+j,new Set(g.rows.map(r=>r.join(","))).size===g.count&&g.rows.every(r=>r.length===7&&r.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)));
 ck("query unique Nat7",new Set(I.query_rows.map(r=>r.join(","))).size===84&&I.query_rows.every(r=>r.length===7&&r.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)));
 const parsedComponents=[];
 for(const c of L.components){const s=source.get(c.source.git_blob),r=A.records.find(r=>r.namespace===c.namespace&&r.name===c.declaration);
   ck("component full"+c.index,r&&r.full===c.full_declaration&&s&&eq(H.utf8(s.text).slice(c.start_byte,c.end_byte),H.utf8(c.full_declaration)));
   const rows=C.literalTree(c.full_declaration.split(":=").slice(1).join(":=").trim());ck("component rows"+c.index,eq(rows,c.rows));parsedComponents.push(...rows);}
 ck("six components complete ordered135",L.components.length===6&&eq(L.components.map(c=>c.rows.length),[0,0,0,30,105,0])&&eq(parsedComponents,I.provider_groups[0].rows));
 ck("fresh literal rows45",eq(JSON.parse(L.query_declaration.body),I.query_rows));
 const old93=L.retained93_full_declaration.full;
 ck("pending full93 literal",eq(JSON.parse(old93.slice(old93.indexOf(":=")+2).trim()),I.provider_groups[1].rows));
 ck("binding complete exact",eq(I.query_bindings,L.query_bindings));
 const V=C.original.value,N=new Map(V.nodes.map(x=>[x.id,x])),contexts=new Map(V.context_table.map(c=>[c.id,c]));
 let count=0;const terminal=V.nodes.filter(x=>x.phase===45).map(x=>x.id).sort((a,b)=>a-b);
 ck("original full identity",pe(I.provenance.original_result,C.original.pin));
 ck("all84 terminal identities",eq(I.query_bindings.map(x=>x.original_terminal45_node_id).sort((a,b)=>a-b),terminal));
 for(let i=0;i<84;i++){const b=I.query_bindings[i],n=N.get(b.original_terminal45_node_id);ck("query actual"+i,b.query_index===i&&b.literal_row_index===i&&n?.phase===45&&eq(I.query_rows[i],n.prefix)&&eq(b.source_root_ids,n.context_ids));
 const wanted=n.context_ids.map(id=>{const c=contexts.get(id);return{root_id:id,original55_query_index:c.original_query_index,original575116_node_id:c.original_node_id,original_phase27_context_ids:c.original_context_ids};});
 ck("all contextual identities"+i,eq(b.source_context_identities,wanted)&&eq(b.original55_query_ids,wanted.map(x=>x.original55_query_index))&&eq(b.original575116_node_ids,wanted.map(x=>x.original575116_node_id))&&eq(b.original_phase27_context_ids,[...new Set(wanted.flatMap(x=>x.original_phase27_context_ids))].sort((a,b)=>a-b)));count+=wanted.length;}
 ck("all220 incidence",count===220);
 const P=G("PROGRAM.js").text,D=G("RUN_ONCE.js").text;
 for(const token of ["row.every((x,i)=>x===other[i])","provider_group_index<input.provider_groups.length","provider_index<group.rows.length","matches.push({provider_group_index,provider_group:group.group_id,provider_index})","records.push({query_index,row,query_identity:input.query_bindings[query_index],matches,covered:matches.length>0})",'if(row_pairs!==19152)throw Error("complete row pair count")','if(JSON.stringify(result).length>input.limits.output_utf8_bytes)throw Error("output limit")','if(Date.now()-started>input.limits.wall_ms)throw Error("final wall limit")'])ck("program "+token,P.includes(token));
 ck("no physical or early-match operation",!/(?:partialRaw|partialEdgeB|norm|headGuard|oneGuard|fetch|eval)\s*\(/.test(P)&&!P.includes("break")&&!P.includes("find(")&&!P.includes("findIndex("));
 const expected=JSON.parse(D.slice(D.indexOf("const expected=")+15,D.indexOf(";\n  const samePin")));
 ck("driver exact3 pins",eq(expected,{boundary:G("BOUNDARY.json").pin,program:G("PROGRAM.js").pin,input:G("INPUT.json").pin}));
 const at=D.indexOf("const evaluator=(0,eval)");
 for(const token of ["BOUNDARY_PIN","PROGRAM_PIN","INPUT_PIN","ACTIVATION_IDENTITY","CONSUMED_IDENTITY","DRIVER_IDENTITY","REMOTE_MARKERS_REQUIRED","PARENT_RELEASE_REQUIRED","CONSUMED_MARKER_REQUIRED","CONSUMED_RELEASE","RELEASE_DRIVER","SINGLE_CALL_ONLY"])ck("preentry "+token,D.indexOf(token)>=0&&D.indexOf(token)<at);
 ck("single call and retained failure",D.includes('boundary.attempt==="fresh84-phase45-membership-01"')&&(D.match(/const outcome=evaluator\(/g)||[]).length===1&&D.includes("bundle.calls_before===0 && bundle.retries===0")&&D.includes('status:"FAILED_NO_AUTOMATIC_RETRY"')&&D.includes('retain({stage:"FINAL_OUTCOME",outcome})'));
 ck("ASCII output bound",/^[\x00-\x7f]*$/.test(G("INPUT.json").text)&&G("INPUT.json").pin.bytes+84*512+8192<262144);
 const earlier=A.records.find(r=>r.name==="caps_earlier_one45_excluded"),pending=A.records.find(r=>r.name==="caps_full45_cover"),current=A.records.find(r=>r.name==="caps_residual24_endpoint45");
 for(const [n,r]of [["earlier",earlier],["pending",pending]])ck("arbitrary actual provider "+n,r&&r.type.includes("15≤width")&&r.type.includes("(h27")&&r.type.includes("(h36")&&!r.type.includes("(hcode")&&r.type.includes("(hentry"));
 ck("query same actual code interface",current&&current.type.includes("code : Fin 8")&&current.type.includes("code.val/2=1")&&current.type.includes("2*highCarry")&&current.type.includes("4*highCarry")&&current.type.includes("residual24"));
 return{schema:"p196-fresh84-independent-root-review-v1",status:rec.every(x=>x.pass)?"CLOSED_SOURCE_INPUT_CONTROL_LOOKUP_NOT_INVOKED":"FAILED",checks:rec.length,failures:rec.filter(x=>!x.pass),records:rec,scope:{queries:84,providers:[135,93],row_pairs:19152,incidences:count},actions:{lookup:0,physical:0,guard:0,native:0,old_query_replays:0}};
}