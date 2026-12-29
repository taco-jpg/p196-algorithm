return function(evidence,source,rootInstantiation){
const parsed=JSON.parse(source.text), R=JSON.parse(rootInstantiation.text);
const records=Object.fromEntries(parsed.records.map(r=>[r.path,{identity:r.identity,text:r.complete_utf8}]));
const p=Object.fromEntries(evidence.fresh_Git_JSON_providers.map(r=>[r.key,JSON.parse(r.complete_utf8)]));
return{
 root_receipt:R,root_receipt_text:rootInstantiation.text,root_receipt_identity:rootInstantiation.identity,
 source,source_review:evidence.complete_reused_Root_SOURCE_review,source_evidence:evidence.complete_reused_Root_SOURCE_evidence,
 grant:JSON.parse(evidence.genuine_grant.text),grant_text:evidence.genuine_grant.text,grant_identity:evidence.genuine_grant.identity,
 commit:p.commit,parent:p.parent,parent_tree:p["parent-tree"],
 trees:{"":p.root,".github":p[".github"],".github/workflows":p[".github/workflows"],controls:p.controls},
 leaves:Object.fromEntries(evidence.six_fresh_complete_leaves.map(r=>[r.path,{identity:r.identity,text:r.complete_utf8}])),
 records,producer_source:records["history/native-producer-Root-SOURCE.json"]
};
};