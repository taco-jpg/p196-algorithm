return function reproduceFixture50(H, packet, externalBodies) {
const same=(a,b)=>a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
const records=Object.fromEntries(packet.records.map(r=>[r.path,r]));
function body(path){const r=records[path];if(!r||!same(H.pin(r.complete_utf8),r.identity))throw Error("Complete record "+path);return r.complete_utf8;}
const index=JSON.parse(body("correspondence/INDEX.json"));
let joined="",offset=0;for(const p of index.parts){const raw=externalBodies[p.identity.git_blob];if(typeof raw!=="string"||!same(H.pin(raw),p.identity)||p.offset_bytes!==offset||p.offset_utf16!==joined.length)throw Error("Complete correspondence part");joined+=raw;offset+=p.identity.bytes;}
if(!same(H.pin(joined),index.whole))throw Error("Complete correspondence");
const correspondence=JSON.parse(joined),selection=JSON.parse(body("inputs/exact-selection.json"));
const input={...selection.source_pins,before:Object.fromEntries(correspondence.pairs.map(p=>[p.path,p.before.complete_utf8])),files:JSON.parse(body("controller/subjects.json")).files,fixture_interface_utf8:body("inputs/current-fixture-interface.json")};
const built=new Function(body("reproduction/build-current50.js"))()(H,input);
for(const r of built.records)if(body(r.path)!==r.complete_utf8)throw Error("Reproduced complete current "+r.path);
if(JSON.stringify(built.correspondence,null,2)+"\n"!==joined)throw Error("Reproduced whole correspondence");
const checks=new Function(body("author/check-current50.js"))()(H,input,built);
if(JSON.stringify(checks,null,2)+"\n"!==body("author/checks.json"))throw Error("Exact complete author check replay");
return {status:"REPRODUCED_SOURCE_ONLY",records:built.records.map(r=>({path:r.path,identity:r.identity})),checks:checks.totals,actual_Python:null,actual_authority:null,actual_controller:null};
};