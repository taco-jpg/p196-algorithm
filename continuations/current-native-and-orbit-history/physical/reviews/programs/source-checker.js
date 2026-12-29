return function(H,C,X){
const {eq,pin,tuple,typed,order,normal,tree,resolve,apply}=C;
const {S,N,G,R,O,B,BASE,PRIOR,LEAVES,A,J,PAIR,REC,MATH}=X,checks=[],failures=[],links=[];
const ck=(n,v,d)=>{checks.push({name:n,pass:!!v});if(!v)failures.push({name:n,detail:d});};
ck("32 exact whole records",S.records.length===32&&N.records.length===32&&Object.keys(REC).length===32);
ck("23 inline9 external",S.records.filter(r=>r.complete_inline).length===23&&S.records.filter(r=>!r.complete_inline).length===9);
ck("SOURCE INDEX binding",pin(N.SOURCE,H.pin(X.source_text)));
for(const d of S.records){ck("whole record "+d.name,pin(H.pin(REC[d.name].text),d.identity));const i=N.records.find(x=>x.name===d.name);ck("index row "+d.name,i&&pin(i.identity,d.identity));if(d.complete_inline)ck("literal inline "+d.name,d.complete_utf8===REC[d.name].text);}
const originals=new Map(G.raw_trees.map(x=>[x.sha,x.entries])),commits=new Map(G.commits.map(x=>[x.sha,JSON.parse(x.complete_provider_utf8)]));
const catalog=new Map(B.complete_record_catalog.map(x=>[x.mode+"|"+x.identity.git_blob,x])),custody=new Map(G.body_custody.map(x=>[x.mode+"|"+x.identity.git_blob,x]));
const old=new Map(Object.entries(BASE.cache).map(([k,v])=>[k,v.doc.tree])),cur=new Map(old),known=new Map(LEAVES.entries.map(x=>[x.path,x]));
for(const p of O.raw_pairs)cur.set(p.after,p.after_entries);
const baseResolve=p=>{const v=resolve(old,O.before_tree,p);return v?.unresolved?(known.get(p)||v):v;};
const ops=new Map(O.operations.map(x=>[x.path,x])),paths=new Set(),gits=new Set();let aliases=0,bytes=0,newBytes=0,newCount=0,reuses=0;
ck("accepted Main34 selectors",BASE.canonical_commit===G.scope.canonical_base&&BASE.canonical_tree===G.scope.canonical_tree&&R.base.commit===BASE.canonical_commit&&R.base.tree===BASE.canonical_tree);
ck("genuine Main34 adoption",pin(H.pin(BASE.Root_adoption.raw),BASE.Root_adoption.pin)&&BASE.Root_adoption.doc.commit===BASE.canonical_commit&&BASE.Root_adoption.doc.tree===BASE.canonical_tree);
for(const [sha,es]of old)ck("adopted base raw "+sha,tree(es)===sha);
const heads=new Map();for(const o of G.net.operations.filter(x=>!x.path.startsWith("docs/"))){if(!heads.has(o.after.sha))heads.set(o.after.sha,[]);heads.get(o.after.sha).push(o.path);}
for(const r of R.rows){
const k=r.mode+"|"+r.identity.git_blob,b=catalog.get(k),g=custody.get(k);paths.add(r.canonical_path);gits.add(k);aliases+=r.original_path_versions.length;bytes+=r.identity.bytes;
ck("safe inert route "+r.canonical_path,r.canonical_path.startsWith("research/")&&!r.canonical_path.split("/").some(x=>!x||x==="."||x==="..")&&!r.canonical_path.includes("\\")&&!/(?:agent|serotine|researcher)[-]?\d+/i.test(r.canonical_path)&&!/\.(lean|py|sh|js|ya?ml)$/.test(r.canonical_path));
ck("complete identity and aliases "+r.identity.git_blob,b&&g&&pin(r.identity,b.identity)&&pin(r.identity,g.identity)&&eq(r.original_path_versions,g.roles)&&eq(r.original_path_versions,b.roles)&&eq(r.body_custody,b.custody));
ck("literal role head aliases "+r.identity.git_blob,r.unchanged_complete_bytes===true&&eq(r.head_original_paths.slice().sort(),(heads.get(r.identity.git_blob)||[]).slice().sort()));
const v=resolve(originals,r.selected_origin.tree,r.selected_origin.path);ck("exact original commit/path "+r.identity.git_blob,commits.get(r.selected_origin.commit)?.tree.sha===r.selected_origin.tree&&v&&!v.unresolved&&typed(v,{...r.identity,mode:r.mode}));
if(r.reuse){reuses++;const p=PRIOR.rows.find(x=>x.canonical_path===r.canonical_path);ck("literal prior reuse/no-op "+r.canonical_path,p&&pin(p.identity,r.identity)&&p.mode===r.mode&&typed(baseResolve(r.canonical_path),{...r.identity,mode:r.mode})&&!ops.has(r.canonical_path)&&r.body_custody.kind==="accepted-Main34-complete-body-reuse");}
else{newCount++;newBytes+=r.identity.bytes;const o=ops.get(r.canonical_path);ck("literal addition "+r.canonical_path,o&&o.kind==="ADD"&&o.before===null&&pin(o.after,r.identity)&&o.after.mode===r.mode);ck("complete original and inverse policy "+r.identity.git_blob,o&&eq(o.origin,{...r.selected_origin,mode:r.mode,...r.identity})&&eq(o.original_path_versions,r.original_path_versions)&&o.historical===true&&o.immutable===true&&eq(o.source_to_current,[]));ck("absence at exact base "+r.canonical_path,resolve(old,O.before_tree,r.canonical_path)===null);}
}

ck("714 unique routes987aliases",R.rows.length===714&&paths.size===714&&gits.size===714&&aliases===987);
ck("646new68reuse exact byte algebra",newCount===646&&reuses===68&&bytes===55703893&&newBytes===50602560&&B.records===646&&B.reuse_records===68&&B.original_bytes===newBytes&&B.reuse_bytes===bytes-newBytes);
ck("3 exact origin context cuts",eq([...new Set(R.rows.filter(r=>!r.reuse).map(r=>r.selected_origin.commit))].sort(),R.selected_physical_origin_contexts)&&R.selected_physical_origin_contexts.length===3);
ck("generated7 ancestry-only",R.generated_document_disposition.length===7&&R.generated_document_disposition.every(x=>x.whole_payload_sha256_here===null&&G.generated_document_versions.some(y=>eq(x,y))));
ck("whole README pair",pin(H.pin(PAIR.before.complete_utf8),PAIR.before.identity)&&pin(H.pin(PAIR.after.complete_utf8),PAIR.after.identity)&&PAIR.before.complete_utf8===REC["inputs/prior-subject-guide.md"].text&&PAIR.after.complete_utf8===REC["canonical/README.md"].text);
ck("single413-byte append and inverse",PAIR.forward_spans.length===1&&PAIR.inverse_spans.length===1&&PAIR.after.identity.bytes-PAIR.before.identity.bytes===413&&eq(apply(PAIR.before.complete_utf8,PAIR.forward_spans),Array.from(H.utf8(PAIR.after.complete_utf8)))&&eq(apply(PAIR.after.complete_utf8,PAIR.inverse_spans),Array.from(H.utf8(PAIR.before.complete_utf8))));
for(const [suffix,name]of[["CONTINUATION.md","canonical/CONTINUATION.md"],["CONTINUATION_ORIGIN_MAP.json","sources/origin-map.json"],["README.md","canonical/README.md"]])ck("authored afterimage "+suffix,pin(ops.get(R.subject_root+"/"+suffix)?.after,REC[name].identity));
const accepted=new Map(R.original_acceptance_through015.map(x=>[x.key,x])),all=new Map(PRIOR.rows.concat(R.rows).map(r=>[r.canonical_path,r.identity])),orig=x=>({git_blob:x.blob,bytes:x.bytes,sha256:x.sha256});
ck("68 historical pairs339 exports",A.accepted.length===68&&accepted.size===68&&A.accepted_pair_count===68&&A.accepted_export_count===339&&A.accepted.reduce((s,a)=>s+a.public_export_count,0)===339);
for(const a of A.accepted){const r=accepted.get(a.key);ck("historical literal status "+a.key,r&&["key","module","attempt","status"].every(k=>r[k]===a[k])&&r.exports===a.public_export_count&&r.historical_cache_recovery===!!a.historical_cache_recovery);for(const [out,src]of[["source","source"],["result","original_result"],["object_transport","exact_object_transport"]])ck("historical accepted triple "+a.key+"/"+out,r&&eq(r["original_"+out],a[src])&&pin(all.get(r["canonical_"+out]),orig(a[src])));}
ck("new/cache/compatibility counts",A.newly_checked_modules===67&&A.newly_checked_export_entries===335&&A.historical_cache_modules===1&&A.historical_cache_public_exports===4&&A.historical_compatibility_modules_with_zero_mathematical_credit===2&&A.additional_historical_public_interfaces_with_zero_mathematical_credit===8);
ck("12finite blocks6144/global open",A.finite_checkpoint_blocks===12&&A.finite_certified_through===6144&&A.actual196_resolved===false&&A.global_actual_first_hit_k1_resolved===false);
ck("old acceptance schema unchanged",A.schema==="p196.checkpoint162.native-acceptance-through007.v1"&&A.freeze.includes("015"));
ck("pending15/68",J.targets.length===15&&J.counts.targets===15&&J.counts.new_candidate_exports===68&&R.latest_original_candidates.length===15);
for(const t of J.targets){const r=R.latest_original_candidates.find(x=>x.key===t.key);ck("pending source/status/null object "+t.key,r&&r.module===t.module&&r.status===J.status&&eq(r.source,t.source)&&t.expected_object===null&&pin(all.get(r.canonical_source),orig(t.source)));}
ck("stale016 pending label literal",J.status==="SOURCE_ONLY_CANDIDATES_PENDING_SERIAL_NATIVE016");
const guide=REC["canonical/CONTINUATION.md"].text;
ck("count conflict disclosed",commits.get(G.scope.original_head).message.includes("63")&&commits.get(G.scope.original_head).message.includes("313")&&R.original_count_conflict.commit_message.checked_pairs===63&&R.original_count_conflict.commit_message.newly_checked_exports===313&&R.original_count_conflict.complete_manifest_and_acceptance.accepted_pairs===68&&R.original_count_conflict.complete_manifest_and_acceptance.accepted_exports===339&&["63","313","68","339","no silent reconciliation"].every(s=>guide.toLowerCase().includes(s)));
ck("earlier007/008-010 boundary",R.prior_frozen_acceptance_boundary.includes("through007")&&R.prior_frozen_acceptance_boundary.includes("008")&&R.prior_frozen_acceptance_boundary.includes("010"));
for(const n of["014","016","017","185","10","234","229","SOURCE_ONLY_CANDIDATES_PENDING_SERIAL_NATIVE016","docs/OPEN_PROBLEMS.md#authoritative-obligation-table"])ck("guide scope "+n,guide.includes(n));

function normalize(p){const s=[];for(const x of p.split("/")){if(!x||x===".")continue;if(x===".."){if(!s.length)throw Error("Outside root");s.pop();}else s.push(x);}return s.join("/");}
for(const name of["canonical/CONTINUATION.md","canonical/README.md"])for(const m of REC[name].text.matchAll(/\[[^\]]*\]\(([^)]+)\)/g)){const h=m[1];if(/^(?:https?:|mailto:|#)/.test(h))continue;const p=normalize(R.subject_root+"/"+decodeURIComponent(h.split("#")[0])),r=resolve(cur,O.after_tree,p),v=r?.unresolved?known.get(p):r;ck("current guide target "+name+" "+h,!!v&&!v.unresolved);links.push({document:name,href:h,path:p,entry:v?tuple(v):null});}
ck("all309 current guide links",links.length===309);
for(const x of MATH){ck("own whole selected body "+x.purpose,pin(H.pin(x.text),x.identity));ck("selected current or prior route "+x.purpose,pin(all.get(x.path),x.identity));}
ck("SOURCE actuals remain unbound",["actual_candidate","Root_adoption","final_accounting","authority","native_acceptance"].every(k=>R[k]===null)&&O.actual_commit===null&&O.actual_trees_created===false&&S.actuals.actual_Main35_commit===null&&S.actuals.authority===null&&S.actuals.Lean===null);
return {schema:"p196.Main35.independent-source-checks.v1",checks,failures,total:checks.length,passed:checks.length-failures.length,links,own_complete_records:32,own_selected_math_status_bodies:MATH.length,Root_full646_payload_custody_reused:true,python:false,native:false};
};