function verifyClosure(I,H,G){
const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),checks=[];
const ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
const M=I.manifest.json,C=I.custody.json,P=I.packet.json,A=I.author.json,W=I.whole.json,V=I.inverse.json,API=I.api.json,R=I.required.json,S=I.scope.json;
const p=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
const expected=[...P.complete_payload_inventory_before_packet,{path:P.checkpoint+"/SOURCE_PACKET.json",...I.packet.pin},{path:P.checkpoint+"/closure/AUTHOR_REVIEW.json",...I.author.pin},{path:P.checkpoint+"/closure/WHOLE_CANDIDATE.json",...I.whole.pin}];
ck("manifest:exact32paths",M.payloads.length===32&&new Set(M.payloads.map(x=>x.path)).size===32&&eq(M.payloads.map(x=>x.path).sort(),expected.map(x=>x.path).sort()));
for(const x of M.payloads){const y=expected.find(y=>y.path===x.path),r=I.readbacks.find(y=>y.path===x.path);ck("manifest:"+x.path,!!y&&eq(p(x),p(y))&&!!r&&eq(p(x),p(r))&&r.full_readback===true);}
ck("manifest:sum-bytes",M.total_bytes===4109768&&M.payloads.reduce((s,x)=>s+x.bytes,0)===M.total_bytes&&C.total_primary_bytes===M.total_bytes);
ck("manifest:unique-blobs",new Set(M.payloads.map(x=>x.git_blob)).size===32&&M.distinct_blob_count===32);
ck("closure:subject",M.candidate.commit===I.config.candidate&&M.candidate.tree===I.config.tree&&M.candidate.parent===I.config.parent&&eq(C.candidate,A.candidate)&&C.candidate.commit===I.config.candidate&&C.candidate.parent_tree===I.config.parent_tree);
for(const [key,artifact]of [["packet",I.packet],["publisher",I.publisher],["workflow",I.workflow],["author",I.author],["whole",I.whole],["inventory",I.manifest]])ck("custody:pin:"+key,eq(p(C[key]),artifact.pin));
ck("closure:author-packet-and-checks",eq(p(A.packet),I.packet.pin)&&A.static.pass===389&&A.static.fail===0&&A.whole.pass===83&&A.whole.fail===0);
ck("closure:author-whole-counts",W.counts.additions===30&&W.counts.changed_nodes===10&&W.counts.overwrite===0&&W.counts.deletion===0&&W.counts.unlisted_change===0);
ck("closure:original-state",eq(C.originals,P.selected_originals)&&eq(C.original_order,P.download_order)&&C.producer_log==="CONSUMED_FOREVER_NEVER_RETRY"&&Object.values(C.actual_source).every(x=>x===null));
ck("inverse:source-pins",eq(p(V.current.publisher),I.publisher.pin)&&eq(p(V.current.workflow),I.workflow.pin)&&eq(p(V.baseline.publisher),I.baseline_publisher.pin)&&eq(p(V.baseline.workflow),I.baseline_workflow.pin));
ck("inverse:generic-and-region-metadata",V.unchanged_generic_declarations===8&&eq(V.unchanged_nested_and_archive_regions,API.complete_unchanged_nested_and_archive_regions));
const direct=[...I.source.text.matchAll(/^import (P196\.\S+)$/gm)].map(m=>m[1]);
ck("source:exact-direct-imports",eq(direct,S.target.imports)&&direct.length===2);
const seen=new Set(),missing=[];
function walk(n){if(seen.has(n))return;const r=R.records[n];if(!r){missing.push(n);return;}seen.add(n);for(const x of r.imports||[])if(x.startsWith("P196."))walk(x);}
for(const n of direct)walk(n);
ck("source:independently-derived-complete101",missing.length===0&&seen.size===101&&eq([...seen].sort(),Object.keys(R.records).sort()),{count:seen.size,missing});
for(const[n,r]of Object.entries(R.records))ck("accepted-imports:"+n,(r.imports||[]).filter(x=>x.startsWith("P196.")).every(x=>!!R.records[x]));
ck("source:no-sibling-or-other-joint-target-import",direct.every(x=>!!R.records[x])&&!direct.includes(S.target.module));
return{schema:"p196.prefixclock-first-collector-independent-custody-scope-checks.v1",checks,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,fail_count:checks.filter(x=>!x.pass).length};
}
