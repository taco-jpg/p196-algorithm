return function replaySupplementalSource(H,sourceText,predecessorText){
 const need=(x,m)=>{if(!x)throw Error(m);},same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a?.[k]===b?.[k]);
 const p=JSON.parse(sourceText),rs=Object.fromEntries(p.records.map(r=>[r.path,r]));
 need(p.inline_record_count===p.records.length&&p.required_complete_external_records.length===1,"Exact packet record domain");
 for(const r of p.records)need(same(H.pin(r.complete_utf8),r.identity),"Whole packet record "+r.path);
 need(same(H.pin(predecessorText),p.required_complete_external_records[0].identity),"Whole exact predecessor SOURCE");
 const get=path=>{need(rs[path],"Required record "+path);return rs[path].complete_utf8;};
 const closed=get("history/closed-original-intake.json"),intent=get("history/closed-original-intent.json"),producer=get("history/native-producer-Root-SOURCE.json"),index=get("history/accepted-predecessor-INDEX.json");
 const executableBuilder=get("author/build-executables.js"),metadataBuilder=get("author/build-supplemental-metadata.js");
 const b=new Function(executableBuilder)()(H,predecessorText,closed,intent,producer);
 const oldDocs=Object.fromEntries(["contract.json","instantiation-recipe.json","source-manifest.json","rendering-contract.json","activation-race-proof.json","full-role-expectations.json"].map(path=>[path,JSON.parse(b.before[path].complete_utf8)]));
 const m=new Function(metadataBuilder)()(H,b,oldDocs,closed,H.pin(index));
 for(const [path,r]of Object.entries(m.after))need(rs[path].complete_utf8===r.complete_utf8&&same(rs[path].identity,r.identity),"Current deterministic afterimage "+path);
 const I={predecessor:predecessorText,predecessorIndex:index,closed,intent,producer,built:b,metadata:m,correspondence:JSON.parse(get("correspondence/complete-source-pairs.json")),executableBuilder,metadataBuilder,
 inputs:[["predecessor",predecessorText,p.required_complete_external_records[0].identity],["predecessorIndex",index,rs["history/accepted-predecessor-INDEX.json"].identity],["closed",closed,rs["history/closed-original-intake.json"].identity],["intent",intent,rs["history/closed-original-intent.json"].identity],["producer",producer,rs["history/native-producer-Root-SOURCE.json"].identity]]};
 const actual=new Function(get("author/check-supplemental-transfer.js"))()(H,I),expected=JSON.parse(get("author/checks.json"));
 for(const key of Object.keys(actual))need(JSON.stringify(actual[key])===JSON.stringify(expected[key]),"Exact author-check reproduction "+key);
 return {status:"PASS_STATIC_SOURCE_ONLY",checks:actual.checks_count,qualified_JS_models:actual.qualified_JS_models.length,current_afterimages:Object.entries(m.after).map(([path,r])=>({path,identity:r.identity})),complete_pairs:actual.pairs,forward_spans:actual.forward_spans,inverse_spans:actual.inverse_spans,terminal_render_spans:actual.terminal_render_spans,actual_Python:null,original_requests:0,authority:null,activation:null};
};