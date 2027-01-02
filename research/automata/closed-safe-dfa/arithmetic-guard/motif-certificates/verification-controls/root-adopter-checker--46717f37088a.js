function reviewNative16Adopter(source,I,V,oldPeer,docs,H){
const checks=[];const c=(label,pass)=>checks.push({label,pass:!!pass});
c("whole current helper",H.equal(H.textPin(source),I.subject.helper));
c("whole inverse current endpoint",H.equal(V.after,I.subject.helper)&&V.after_utf8===source);
c("whole inverse inherited endpoint",H.equal(H.textPin(V.before_utf8),V.before)&&H.equal(V.before,oldPeer.helper));
c("inherited independent peer closed",oldPeer.status==="CLOSED_DATA_ONLY_ADOPTER_FOR_EXACT_ACTUAL_OBSERVATION"&&oldPeer.findings.length===0);
let s=V.before_utf8;for(let i=0;i<V.ordered_edits.length;i++){const e=V.ordered_edits[i];c("forward region "+i,s.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before);s=s.slice(0,e.at_utf16)+e.after+s.slice(e.at_utf16+e.before.length);}c("whole forward equality",s===source);
for(let i=V.ordered_edits.length-1;i>=0;i--){const e=V.ordered_edits[i];c("reverse region "+i,s.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after);s=s.slice(0,e.at_utf16)+e.before+s.slice(e.at_utf16+e.after.length);}c("whole inverse equality",s===V.before_utf8);
const allowed={"138":"140","NATIVE15":"NATIVE16","Native15":"Native16","native15":"native16","76907488":"77433688","1044":"1048","Native14":"Native15","135":"138","native14":"native15"};
for(let i=0;i<71;i++){const e=V.ordered_edits[i];c("identity-only region "+i,e.label==="Current batch and prior authority "+e.before&&allowed[e.before]===e.after);}
c("complete binding replacement",V.ordered_edits[71].label==="Complete actual Native16 immutable bindings"&&V.ordered_edits[71].after==="const NATIVE16_ADOPTION_BINDINGS="+JSON.stringify(I.fixed_bindings)+";");
c("current history reader insertion",V.ordered_edits[72].label==="Exact preserved unawaited-observer history reader"&&V.ordered_edits[72].after.startsWith(V.ordered_edits[72].before)&&V.ordered_edits[72].after.includes('require(!equal(observerHistory.invalid_serialization,D.observation.pin)')&&V.ordered_edits[72].after.includes('[2,1,1]'));
c("truthful execution fields insertion",V.ordered_edits[73].label==="Truthful two invocations and one retained complete result"&&V.ordered_edits[73].after.startsWith(V.ordered_edits[73].before)&&V.ordered_edits[73].after.includes('observer_error_history:D.observer_error_history.pin'));
c("complete edit census",V.ordered_edits.length===74);
const line=source.split("\n").find(x=>x.startsWith("const NATIVE16_ADOPTION_BINDINGS="));const B=JSON.parse(line.slice("const NATIVE16_ADOPTION_BINDINGS=".length,-1));c("complete exact interface binding",H.equal(B,I.fixed_bindings));c("no unbound evidence",I.unbound_fields.length===0);
for(const[name,d]of Object.entries(docs)){c("whole input "+name,H.equal(H.textPin(d.raw),d.pin));c("frozen input "+name,H.equal(d.pin,I.input.documents[name].pin));}
c("pure data helper",!/\b(?:fetch|require|import|process|tools|eval)\s*\(/.test(source.replace(/\brequire\(/g,"gate("))&&!/\b(?:globalThis|XMLHttpRequest|WebSocket|setTimeout)\b/.test(source));
c("eight exact inputs",H.equal(Object.keys(docs).sort(),Object.keys(I.input.documents).sort())&&Object.keys(docs).length===8);
c("exact current baseline count",JSON.parse(docs.prior_providers.raw).providers.length===140&&JSON.parse(docs.prior_consumption.raw).count===1048);
c("actual observer execution history",B.observer_execution.actual_observer_invocations===2&&B.observer_execution.complete_results===1&&B.observer_execution.original_job_log_requests===1&&B.observer_execution.first_invocation_completion==="NOT_ASSERTED");
c("only complete retained observation",docs.observation.pin.git_blob==="c3385d0d457f3556ba036fcec99f566839d50c08"&&JSON.parse(docs.observation.raw).findings.length===0);
return{schema:"P196_FINITE196_NATIVE16_ROOT_ADOPTER_CHECKS_V1",checks,comparisons:checks.length,findings:checks.filter(x=>!x.pass)};
}