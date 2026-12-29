return function reproduce(H,source_utf8,external_by_git){
const source=JSON.parse(source_utf8),canon=v=>JSON.stringify(v),records=new Map(source.records.map(r=>[r.path,r]));
function same(a,b){return a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;}
function exact(pin,inline){const raw=inline===undefined?external_by_git[pin.git_blob]:inline;if(typeof raw!=="string"||!same(H.pin(raw),pin))throw Error("Missing or changed complete body "+pin.git_blob);return raw;}
for(const r of source.records)exact(r.identity,r.complete_utf8);
const input={};for(const[k,r]of Object.entries(source.completion_inputs))input[k]=r.inline_record?exact(r.identity,records.get(r.inline_record).complete_utf8):exact(r.identity);
const result=new Function(records.get("completion/build.js").complete_utf8)()(H,input);
for(const[role,key]of [["current/consumer/SOURCE.json","consumer_SOURCE"],["current/final11/SOURCE.json","Final11_SOURCE"],["current/fixture-interface.json","fixture_interface"]])if(result[key].complete_utf8!==records.get(role).complete_utf8)throw Error("Current package mismatch "+role);
const index=JSON.parse(records.get("completion/correspondence-index.json").complete_utf8);let all="";
for(const p of index.parts){if(p.offset_utf16!==all.length)throw Error("Part coordinate");all+=exact(p.identity);if(p.end_utf16!==all.length)throw Error("Part end");}
exact(index.whole,all);if(all!==JSON.stringify(result.correspondence,null,2)+"\n")throw Error("Whole correspondence mismatch");
const checks=new Function(records.get("completion/check.js").complete_utf8)()(H,input,result);
if(JSON.stringify(checks,null,2)+"\n"!==records.get("completion/checks.json").complete_utf8)throw Error("Complete check result mismatch");
return {status:"PASS_PURE_JS_SOURCE_REPRODUCTION",consumer:result.consumer_SOURCE.identity,Final11:result.Final11_SOURCE.identity,interface:result.fixture_interface.identity,checks:checks.totals,actual_Python:null,actual_fixture_results:null,actual_authority:null};
};