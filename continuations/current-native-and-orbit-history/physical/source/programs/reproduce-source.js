return async function reproduceMain35(selectedRecords,readRawGit,optionalBodyCache){
 const rowByName=new Map(selectedRecords.map(x=>[x.name,x]));
 const hashRow=rowByName.get("programs/hashes.js");if(!hashRow||typeof hashRow.complete_utf8!=="string")throw Error("Complete retained hash implementation required");
 const H=new Function(hashRow.complete_utf8)();
 function assertPin(raw,p,label){const q=H.pin(raw);if(q.bytes!==p.bytes||q.sha256!==p.sha256||q.git_blob!==p.git_blob)throw Error("Complete identity mismatch "+label);}
 const cache=new Map();
 async function raw(name){if(cache.has(name))return cache.get(name);const r=rowByName.get(name);if(!r||!r.required)throw Error("Missing required selected record "+name);const s=typeof r.complete_utf8==="string"?r.complete_utf8:await readRawGit(r.identity.git_blob);if(typeof s!=="string")throw Error("Missing whole body "+name);assertPin(s,r.identity,name);cache.set(name,s);return s;}
 async function json(name){return JSON.parse(await raw(name));}
 async function blob(p){const s=await readRawGit(p.git_blob);if(typeof s!=="string")throw Error("Missing whole pinned body "+p.git_blob);assertPin(s,p,p.git_blob);return s;}
 async function join(parts,p){const ss=[];for(const x of parts)ss.push(await blob(x.identity||x));const all=ss.join("");assertPin(all,p,"complete raw part concatenation");return all;}
 for(const r of selectedRecords)if(r.name!=="programs/hashes.js")await raw(r.name);
 assertPin(hashRow.complete_utf8,hashRow.identity,"retained hash source");
 const hidx=await json("inputs/original-history-parts.json"),G=JSON.parse(await join(hidx.parts,hidx.whole));
 const B=await json("inputs/body-custody-index.json"),R=await json("sources/origin-map.json"),O=await json("sources/typed-overlay.json"),base=await json("inputs/canonical-base-context.json"),paths=await json("inputs/canonical-selected-paths.json"),priorRouting=await json("inputs/prior-main34-routing.json"),semantic=await json("inputs/semantic-navigation.json");
 const body=new Map(optionalBodyCache?Object.entries(optionalBodyCache):[]);
 if(!optionalBodyCache){
  const capsules=B.early_recovered_capsules.map(x=>({parts:x.ordered_fragments,identity:x.complete_capsule})).concat(B.recovered_batches.map(x=>({parts:x.doc.fragments,identity:x.doc.complete_capsule})));
  for(const c of capsules){const parsed=JSON.parse(await join(c.parts,c.identity));if(!Array.isArray(parsed.records))throw Error("Complete capsule records required");for(const r of parsed.records){if(!r.identity||typeof r.complete_utf8!=="string")throw Error("Invalid original body record");assertPin(r.complete_utf8,r.identity,"original "+r.identity.git_blob);const old=body.get(r.identity.git_blob);if(old!==undefined&&old!==r.complete_utf8)throw Error("Conflicting original body");body.set(r.identity.git_blob,r.complete_utf8);}}
 }
 const newIds=B.complete_record_catalog.filter(x=>x.custody.kind!=="accepted-Main34-complete-body-reuse");
 for(const r of newIds){const s=body.get(r.identity.git_blob);if(typeof s!=="string")throw Error("Missing new original "+r.identity.git_blob);assertPin(s,r.identity,"complete original");}
 if(newIds.length!==646)throw Error("Selected body domain");
 const A=JSON.parse(await raw("originals/acceptance-through015.json")),J=JSON.parse(await raw("originals/pending-native017-config.json"));
 const T=new Function(await raw("programs/raw-tree-hash.js"))();
 const routingBuilder=await raw("programs/build-main35-routing.js"),authoredBuilder=await raw("programs/build-authored-navigation.js"),overlayBuilder=await raw("programs/build-typed-overlay.js");
 const recreatedR=new Function(routingBuilder)()(H,G,priorRouting,semantic.sourceInfo,semantic.analysis,A,J,paths.entries);
 if(JSON.stringify(recreatedR)!==JSON.stringify(R))throw Error("Routing replay");
 const authored=new Function(authoredBuilder)()(H,R,base.prior_readme);
 for(const [key,name]of[["guide","canonical/CONTINUATION.md"],["readme","canonical/README.md"]])if(authored[key].complete_utf8!==await raw(name))throw Error("Whole authored navigation replay");
 if(JSON.stringify(authored.pair,null,2)+"\n"!==await raw("correspondence/subject-guide.json"))throw Error("Full navigation pair replay");
 const compose=new Function(await raw("programs/compose-overlay.js"))();
 const overlay=await compose(H,T,new Function(overlayBuilder)(),R,authored,base.cache);
 if(JSON.stringify(overlay,null,2)+"\n"!==await raw("sources/typed-overlay.json"))throw Error("Full overlay replay");
 const hc=new Function(await raw("programs/verify-history.js"))()(H,T,G);
 const sc=await new Function(await raw("programs/verify-source.js"))()(H,T,{G,R,O,B,base,priorRouting,A,J,authored,knownLeaves:paths.entries,semantic,routingBuilder,authoredBuilder,overlayBuilder},sha=>body.get(sha));
 if(hc.failures.length||sc.failures.length)throw Error("SOURCE checker failures "+JSON.stringify({history:hc.failures,source:sc.failures}));
 const eidx=await json("evidence/complete-author-index.json"),expected=JSON.parse(await join(eidx.parts,eidx.whole));
 if(JSON.stringify(hc)!==JSON.stringify(expected.history)||JSON.stringify(sc)!==JSON.stringify(expected.canonical_source))throw Error("Complete published evidence differs");
 return {schema:"p196.Main35.full-reproduction-result.v1",history_checks:hc.total,source_checks:sc.total,all_checks:hc.total+sc.total,failures:0,computed_tree:overlay.after_tree,operations:overlay.operations.length,raw_directory_pairs:overlay.raw_pairs.length,unchanged_boundaries:overlay.unchanged_boundaries.length,body_count:646,prior_exact_reuses:68,links:sc.link_proofs.length,actual_candidate:null,python_or_native_executed:false,qualification:"Complete source reproduction only. All original custody comes from saved Git or an exact previously authenticated body cache."};
}