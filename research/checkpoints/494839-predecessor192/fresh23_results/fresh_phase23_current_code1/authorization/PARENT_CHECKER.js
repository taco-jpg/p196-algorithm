function reviewFresh23(H,A,I,T,V,C,B,source,driver,evaluator,getSource){
 const checks=[];function ck(label,ok){checks.push({label,pass:!!ok});if(!ok)throw Error(label)}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const s of A.source_map){const text=getSource(s.pin.git_blob);ck("source pin "+s.module,eq(H.pin(text),s.pin));ck("imports "+s.module,eq([...text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),s.imports))}
 for(const r of A.records){const bytes=H.utf8(getSource(r.source.git_blob)),full=H.utf8(r.full);ck("range "+r.qualified_name,eq(Array.from(bytes.slice(r.start_byte,r.end_byte)),Array.from(full)));ck("full "+r.qualified_name,eq(H.pin(r.full),r.full_pin));ck("type "+r.qualified_name,eq(H.pin(r.type),r.type_pin));ck("body "+r.qualified_name,eq(H.pin(r.body),r.body_pin));ck("assembly "+r.qualified_name,r.type+r.separator+r.body===r.full)}
 function parseTree(record){const body=record.body.trim();const ts=body.match(/\.node|\.empty|\d+|[()[\],]/g)||[];ck("tree lexical "+record.qualified_name,ts.join("")===body.replace(/\s/g,""));let k=0;function take(x){if(ts[k++]!==x)throw Error("tree token "+x)}function tree(){if(ts[k]==="("){k++;const z=tree();take(")");return z}if(ts[k]===".empty"){k++;return null}take(".node");const l=tree();take("[");const v=[];if(ts[k]!=="]"){while(true){if(!/^\d+$/.test(ts[k]))throw Error("nat");v.push(Number(ts[k++]));if(ts[k]!==",")break;k++}}take("]");const r=tree();return [l,v,r]}const ast=tree();ck("tree consumed "+record.qualified_name,k===ts.length);return ast}
 function rows(n){return n===null?[]:[...rows(n[0]),n[1],...rows(n[2])]}
 const projected={};for(const [name,t]of Object.entries(T.trees)){const r=A.records.find(r=>r.qualified_name===t.declaration.qualified_name);ck("tree declaration "+name,!!r);const ast=parseTree(r);ck("tree AST "+name,eq(ast,t.ast));projected[name]=rows(ast);ck("tree nodes "+name,projected[name].length===t.node_count)}
 ck("source order",eq(projected.source,I.source_rows));ck("source count",I.source_rows.length===1483);ck("Fresh target order",eq(projected.fresh_target,I.target_three_rows));ck("Fresh target count",I.target_three_rows.length===4504);
 for(const side of ["one","two","three"]){const rs=T.forest_order[side].flatMap(n=>projected[n]);ck("forest literals "+side,eq(rs,I["target_"+side+"_rows"]));}
 ck("forest order metadata",eq(T.forest_order,I.forest_order));ck("left rows",eq(JSON.parse(A.records.find(r=>r.name==="leftRows").body.trim()),I.left_rows));
 let f=V.whole_before;ck("inverse before pin",eq(H.pin(f),V.before));ck("inverse after pin",eq(H.pin(V.whole_after),V.after));
 for(const [i,op]of V.operations.entries()){ck("inverse count "+i,f.split(op.old_text).length-1===op.occurrences);f=f.split(op.old_text).join(op.new_text)}ck("forward inverse",f===evaluator&&f===V.whole_after);
 let back=V.whole_after;for(const [i,op]of V.operations.slice().reverse().entries()){ck("reverse count "+i,back.split(op.new_text).length-1===op.occurrences);back=back.split(op.new_text).join(op.old_text)}ck("reverse inverse",back===V.whole_before);
 for(const h of C.whole_helpers){ck("helper unchanged "+h.name,h.before===h.after&&V.whole_before.includes(h.before)&&evaluator.includes(h.after));ck("helper pin "+h.name,eq(H.pin(h.after),h.pin))}
 ck("scope",eq(B.scope,I.scope)&&B.scope.complete_obligations===2966&&B.scope.current_remaining_code===1);
 ck("limit",B.limits.max_obligations===2966&&B.limits.wall_ms===15000&&B.limits.max_output_bytes===4194304);
 ck("conditional certificate",source.includes("(hcertificate : Certificate)")&&!source.includes("theorem certificate :"));
 ck("same actual full code",source.includes("code.val/2=1")&&source.includes("4*highCarry (b+24)")&&source.includes("hsrc : (rows.getD (b+23) []).take 15"));
 ck("reuse preceding source",source.includes("Terminal22Selected16FreshCode3Actual.caps_step22_to_fresh23"));
 ck("no placeholders",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|^axiom\s)/m.test(source));
 ck("guard phase24",source.includes("hsrc hgate guards.2.1 hcertificate"));
 ck("one consumed marker before invocation",driver.indexOf("await publish(\"fresh_phase23_current_code1/CONSUMED.json\"")<driver.indexOf("result=evaluate("));
 ck("driver requires exact parent",driver.includes("PARENT_RELEASED_SINGLE_FIXED_EVALUATION")&&driver.includes("activation.value.boundary")&&driver.includes("retry_allowed===false"));
 ck("all bindings driver",["evaluator","input","trees","driver","complete_api","conditional_actual_source"].every(n=>driver.includes("[\""+n+"\"")));
 return {schema:"p196-root-fresh23-independent-preactivation-review-v1",checks,counts:{checks:checks.length,failures:checks.filter(c=>!c.pass).length,own:A.records.filter(r=>r.role==="own").length,called:A.records.filter(r=>r.role==="called").length,whole_sources:A.source_map.length,helper_blocks:C.whole_helpers.length,source_rows:I.source_rows.length,obligations:2966},status:"SOURCE_AND_CONTROL_REVIEW_ONLY_NOT_INVOKED",predicate_evaluations:0,native_invocations:0};
}