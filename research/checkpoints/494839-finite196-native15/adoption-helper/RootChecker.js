function reviewNative15Adopter(source,I,V,oldPeer,docs,H){
const checks=[];const c=(label,pass)=>checks.push({label,pass:!!pass});
c("whole current helper",H.equal(H.textPin(source),I.subject.helper));
c("whole inverse current endpoint",H.equal(V.after,I.subject.helper)&&V.after_utf8===source);
c("whole inverse inherited endpoint",H.equal(H.textPin(V.before_utf8),V.before)&&H.equal(V.before,oldPeer.helper));
c("inherited independent peer closed",oldPeer.status==="CLOSED_DATA_ONLY_ADOPTER_FOR_EXACT_ACTUAL_OBSERVATION"&&oldPeer.findings.length===0);
let s=V.before_utf8;for(let i=0;i<V.ordered_edits.length;i++){const e=V.ordered_edits[i];c("forward region "+i,s.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before);s=s.slice(0,e.at_utf16)+e.after+s.slice(e.at_utf16+e.before.length);}c("whole forward equality",s===source);
for(let i=V.ordered_edits.length-1;i>=0;i--){const e=V.ordered_edits[i];c("reverse region "+i,s.slice(e.at_utf16,e.at_utf16+e.after.length)===e.after);s=s.slice(0,e.at_utf16)+e.before+s.slice(e.at_utf16+e.after.length);}c("whole inverse equality",s===V.before_utf8);
const allowed={"Current schema and binding identifier":["NATIVE14","NATIVE15"],"Current function and scope labels":["Native14","Native15"],"Current output property labels":["native14","native15"],"Exact copied138 provider baseline":["135","138"],"Exact current1044 consumed baseline":["1041","1044"],"Exact copied original object bytes":["75146040","76907488"],"Retained previous actual135 authority":["130","135"],"Previous closed Native14 adoption description":["Native13","Native14"],"Previous closed Native14 adoption selector":["native13","native14"]};
for(let i=1;i<V.ordered_edits.length-1;i++){const e=V.ordered_edits[i];if(allowed[e.label])c("scope of region "+i,H.equal([e.before,e.after],allowed[e.label]));else c("held BaseSafety direct field "+i,e.label==="Separate held BaseSafety adoption direct selector"&&e.before==='exact(priorAdoption.prior_adoption,B.prior_held_base_safety_adoption,"prior Native14 retained held admission");'&&e.after==='exact(priorAdoption.prior_held_base_safety_adoption,B.prior_held_base_safety_adoption,"prior Native14 retained held admission");');}
const line=source.split("\n").find(x=>x.startsWith("const NATIVE15_ADOPTION_BINDINGS="));const B=JSON.parse(line.slice("const NATIVE15_ADOPTION_BINDINGS=".length,-1));c("complete exact interface binding",H.equal(B,I.fixed_bindings));
c("no unbound evidence",I.unbound_fields.length===0);
for(const[name,d]of Object.entries(docs)){c("whole input "+name,H.equal(H.textPin(d.raw),d.pin));c("frozen input "+name,H.equal(d.pin,I.input.documents[name].pin));}
c("pure data helper",!/\b(?:fetch|require|import|process|tools|eval)\s*\(/.test(source.replace(/\brequire\(/g,"gate("))&&!/\b(?:globalThis|XMLHttpRequest|WebSocket|setTimeout)\b/.test(source));
c("seven exact inputs",H.equal(Object.keys(docs).sort(),Object.keys(I.input.documents).sort()));
c("exact current baseline count",JSON.parse(docs.prior_providers.raw).providers.length===138&&JSON.parse(docs.prior_consumption.raw).count===1044);
return{schema:"P196_FINITE196_NATIVE15_ROOT_ADOPTER_CHECKS_V1",checks,comparisons:checks.length,findings:checks.filter(x=>!x.pass)};
}