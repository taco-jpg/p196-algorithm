function checkNextEightDataIndependent(I,H){
 const checks=[],models=[],add=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
 const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
 const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b)),clone=v=>JSON.parse(JSON.stringify(v)),require=(x,m)=>{if(!x)throw Error(m);};
 const F=I.files,J=p=>JSON.parse(F[p]),tree=new Map(I.tree.tree.map(e=>[e.path,e])),targets=I.currentTargets;
 const pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),pinned=(s,p)=>same(H(s),pin(p));
 add("actual DATA metadata and sole installer parent",I.metadata.sha===I.core&&I.core==="a94168d7bf8fda62605a324cb2e4726adacd4607"&&I.metadata.parents.length===1&&I.metadata.parents[0].sha==="52f2097c419d68c8b7719eb357ba611c780779bf");
 add("complete nontruncated actual preparation tree",I.tree.truncated===false&&I.tree.tree.length===1198);
 add("current complete ordinary text manifest cardinality",I.dataManifest.files.length===116&&I.dataManifest.self==="data_assembly/DATA_FILE_MANIFEST.json");
 for(const e of I.dataManifest.files){const leaf=tree.get(e.path);add("complete current ordinary file "+e.path,typeof F[e.path]==="string"&&pinned(F[e.path],e)&&leaf?.mode==="100644"&&leaf.type==="blob"&&leaf.sha===e.git_blob&&leaf.size===e.bytes);}
 const M=J("GIT_ORIGIN_CACHE_MANIFEST.json"),oldM=I.baselineManifest,by=new Map(),cacheLeaves=I.tree.tree.filter(e=>e.path.startsWith("origin-cache/")&&e.type==="blob");
 add("current cache declaration and exact 346/57/36",M.schema==="p196-git-origin-cache-v1"&&M.entries.length===346&&Object.keys(M.original_api_commits).length===57&&M.scope.opaque_binary_entries===36&&M.scope.utf8_entries===310&&M.scope.total_bytes===84183502);
 add("snapshot origin stays externally unbound in DATA",M.snapshot_commit===null&&M.parent_commit===I.metadata.parents[0].sha&&M.parent_tree=== "08596b8c0ad8ce158baef5c3a27fb98d7ce7d794");
 add("actual cache subtree",tree.get("origin-cache")?.sha==="4ec6da11151a5c05e1ecd2f9b72dc0d4c03ae1a6"&&cacheLeaves.length===346);
 let opaque=0,total=0;
 const safe=p=>typeof p==="string"&&p.length>0&&!/[\0\\:\r\n]/.test(p)&&!p.startsWith("/")&&p.split("/").every(x=>x&&x!=="."&&x!==".."&&x!==".git");
 for(const e of M.entries){
  const key=e.original_commit+":"+e.original_path,parts=e.original_path.split("/"),api=M.original_api_commits[e.original_commit];
  let connected=!!api&&api.sha===e.original_commit&&api.tree.sha===e.original_root_tree&&e.original_path_chain.length===parts.length,root=e.original_root_tree;
  for(let n=0;n<parts.length;n++){const c=e.original_path_chain[n];if(!c){connected=false;continue;}
   connected=connected&&c.parent_tree_sha===root&&c.path===parts[n];
   if(n+1<parts.length){connected=connected&&c.mode==="040000"&&c.type==="tree"&&/^[0-9a-f]{40}$/.test(c.sha);root=c.sha;}
   else connected=connected&&c.mode==="100644"&&c.type==="blob"&&c.sha===e.expected.git_blob_sha1&&c.size===e.expected.bytes&&["path","mode","type","sha","size"].every(k=>c[k]===e.original_leaf[k]);
  }
  const local=e.cache_path.slice(I.prefix.length+1),leaf=tree.get(local);
  add("actual cache mapping and complete original API chain "+key,
   !by.has(key)&&safe(e.original_path)&&safe(e.cache_path)&&/^[0-9a-f]{40}$/.test(e.original_commit)&&connected&&
   e.cache_path===I.prefix+"/origin-cache/"+e.original_commit+"/"+e.original_path&&
   Number.isInteger(e.expected.bytes)&&e.expected.bytes>=0&&/^[0-9a-f]{64}$/.test(e.expected.sha256)&&
   e.expected.mode==="100644"&&e.expected.type==="blob"&&leaf?.mode==="100644"&&leaf.type==="blob"&&leaf.sha===e.expected.git_blob_sha1&&leaf.size===e.expected.bytes&&
   ["utf8","opaque_binary"].includes(e.content_kind));
  by.set(key,e);total+=e.expected.bytes;opaque+=e.content_kind==="opaque_binary"?1:0;
 }
 add("exact actual cache set counts and original commit coverage",by.size===346&&total===M.scope.total_bytes&&opaque===36&&same([...new Set(M.entries.map(e=>e.original_commit))].sort(),Object.keys(M.original_api_commits).sort()));
 for(const e of oldM.entries){const x=by.get(e.original_commit+":"+e.original_path);add("literal inherited cache authority "+e.original_commit+":"+e.original_path,!!x&&["expected","original_root_tree","original_path_chain","original_leaf","content_kind"].every(k=>same(x[k],e[k])));}
 add("254 inherited / 92 added address boundary",oldM.entries.length===254&&M.scope.inherited_addresses===254&&M.scope.new_addresses===92&&M.scope.unread_saved_log_entries===16);
 for(const [sha,api]of Object.entries(oldM.original_api_commits))add("literal inherited original API metadata "+sha,same(api,M.original_api_commits[sha]));
 for(const r of I.cacheOriginalChecks){const e=by.get(r.origin.commit+":"+r.origin.path),b=r.actual;
  add("independently fetched current origin binding "+r.origin.commit+":"+r.origin.path,!!e&&!!b&&r.metadata.sha===r.origin.commit&&same(r.metadata,M.original_api_commits[r.origin.commit])&&same(b.path_chain,e.original_path_chain)&&same(Object.fromEntries(Object.keys(e.original_leaf).map(k=>[k,b.leaf[k]])),e.original_leaf)&&e.expected.git_blob_sha1===r.origin.git_blob&&e.expected.sha256===r.origin.sha256&&e.expected.bytes===r.origin.bytes);
 }
 const P=J("PROJECT_CLOSURE.json"),U=J("PROVIDER_UNION114.json"),S=J("scope.json"),V=J("FULL_TYPE_INVENTORY.json"),schemas=J("SOURCE_REVIEW_SCHEMA_ALLOWLIST.json");
 add("fixed eight source order preserved",targets.length===8&&same(targets.map(t=>t.module),I.expectedTargets.targets.map(t=>t.module)));
 add("fixed114/8/11/24/122 and no old builds",U.provider_count===114&&U.source_object_files===228&&U.providers.length===114&&P.old_module_count===114&&P.new_module_count===8&&P.new_endpoint_count===11&&P.new_native_stages===24&&P.project_order.length===122&&P.native_reexecution_of_old===0&&targets.reduce((n,t)=>n+t.endpoints.length,0)===11);
 add("old104 exact full provider tuples and order",same(U.providers.slice(0,104),I.baseline104.providers)&&same(U.order.slice(0,104),I.baseline104.order));
 const unionNames=["PROVIDER_UNION104.json","PROVIDER_UNION110.json","PROVIDER_UNION111.json","PROVIDER_UNION114.json"],sizes=[104,110,111,114];
 for(let n=0;n<unionNames.length;n++){const u=J(unionNames[n]);add("exact restoration phase "+sizes[n],u.provider_count===sizes[n]&&u.source_object_files===2*sizes[n]&&u.providers.length===sizes[n]&&u.order.length===sizes[n]&&same(u.providers.map(r=>r.module),u.order)&&(n===0||same(u.providers.slice(0,sizes[n-1]),J(unionNames[n-1]).providers)));}
 const seen=new Set();for(const row of [...P.old_modules,...P.new_modules]){const deps=row.imports.filter(x=>x.startsWith("P196."));add("current topological imports "+row.module,!seen.has(row.module)&&deps.every(x=>seen.has(x))&&same(P.project_edges[row.module],deps));seen.add(row.module);}
 add("exact disjoint current/old module sets",seen.size===122&&targets.every(t=>!U.order.includes(t.module))&&same(P.project_order,[...U.order,...targets.map(t=>t.module)]));
 add("inactive source/control/base identities",S.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review","actual_data_snapshot","actual_data_binding"].every(k=>S[k]===null)&&S.origin_cache_snapshot_binding_pending===true);
 add("all actual restoration dependencies ready while execution unbound",["received_history6_restoration_binding_pending","received174_restoration_binding_pending","existing_history3_restoration_binding_pending"].every(k=>S[k]===false)&&S.received_output_final==="75b303366313f99cd533b6fbcbe182faac18ab41"&&S.portable_provider_ready_count===114);
 add("zero proof/original/ref boundary",Object.values(I.readBoundary).every(v=>v===0)&&["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>S[k]===0));
 add("full inventory exact8/11",V.new_module_count===8&&V.new_endpoint_count===11&&V.modules.length===8);
 const STANDARD="p196-independent-source-api-review-v1",OLDEST="p196-root95-oldest-forward-r1-genuine-review-v1";
 function arrayFor(value,names){if(Array.isArray(value)){require(value.length===names.length,"array arity");return value;}require(value&&typeof value==="object"&&same(Object.keys(value).sort(),[...names].sort()),"map endpoint keys");return names.map(n=>value[n]);}
 function types(t,body,audit){const got={};for(const m of body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const n=t.module+"."+m[1],end=body.indexOf(":=",m.index+m[0].length);require(!(n in got)&&end>=0,"public declaration");got[n]=body.slice(m.index+m[0].length,end);}require(same(Object.keys(got).sort(),[...t.endpoints].sort()),"public names");const examples=[...audit.matchAll(/^example\b/gm)];require(examples.length===t.endpoints.length,"imported examples");const raw=t.endpoints.map(n=>got[n]),expanded=examples.map(m=>audit.slice(m.index+m[0].length,audit.indexOf(":=",m.index+m[0].length)));require(same(raw.map(s=>s.trim()),expanded.map(s=>s.trim())),"full type");return{raw,expanded};}
 function currentContract(r,t,body,audit){
  require(r.schema===t.source_review_schema&&schemas.per_module[t.module]===r.schema&&[STANDARD,OLDEST].includes(r.schema),"selected schema");
  require(r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.native_acceptance===false&&r.module===t.module&&same(r.endpoints,t.endpoints),"genuine status");
  for(const role of ["source","audit"]){const aliases=role==="source"?["source_origin_commit","source_snapshot","reviewed_commit","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"],entry=r[role],values=aliases.filter(k=>k in r).map(k=>r[k]);if("commit"in entry)values.push(entry.commit);require(values.length>0&&values.every(v=>v===t[role+"_origin_commit"]),"all origins");
   require(entry.path===t[role+"_origin_path"]&&entry.bytes===t[role+"_bytes"]&&entry.sha256===t[role+"_sha256"],"file identity");const g=["git_blob","git_blob_sha1"].filter(k=>k in entry).map(k=>entry[k]);require(g.length>0&&g.every(v=>v===t[role+"_git_blob"]),"all Git aliases");}
  const x=types(t,body,audit),rep=t.source_review_representation;require(schemas.representation_per_module[t.module]===rep,"type representation");
  if(r.schema===STANDARD){require(same(r.blockers,[])&&r.reviewed_commit===t.source_origin_commit&&r.full_expanded_audit_matches_public_type_byte_for_byte===true,"standard review");if(rep==="standard-endpoint-maps-trimmed"){require(!Array.isArray(r.full_public_types)&&!Array.isArray(r.full_expanded_types),"explicit map");require(same(arrayFor(r.full_public_types,t.endpoints),x.raw.map(s=>s.trim()))&&same(arrayFor(r.full_expanded_types,t.endpoints),x.expanded.map(s=>s.trim())),"full maps");}else{require(rep==="standard-ordered-arrays-raw"&&t.module.endsWith(".TwoFourteenFourteenZeroBranchFourthSelection")&&t.source_origin_commit==="81fc0ce40ebdbf4450a8ea74998ed9d75c5dde3b"&&r.original_proof_source_commit==="eddb3b8dfcc7004a0b9c8c253ab1491905cf2479","v0 current authority");require(Array.isArray(r.full_public_types)&&Array.isArray(r.full_expanded_types)&&same(r.full_public_types,x.raw)&&same(r.full_expanded_types,x.expanded),"ordered raw");}}
  else{require(rep==="root95-ordered-raw-arrays"&&t.module.endsWith(".SixteenNineSmallOldestForwardFourthProfile")&&r.source_origin==="022d85857048f262d44f2b8a0b7b8725d32cbab0"&&r.audit_origin==="ad5db125199cc76cdb6b39a98677882a50ea2f46"&&r.checks_passed===100&&r.original_requests===0&&r.accepted_replays===0,"custom current report");require(same(r.raw_public_types,x.raw)&&same(r.raw_expanded_types,x.expanded)&&r.full_type_count===1,"custom raw");}
  for(const [key,expected]of [["raw_public_types",x.raw],["raw_expanded_types",x.expanded]])if(key in r)require(same(arrayFor(r[key],t.endpoints),expected),"declared raw alias");
  const form=schemas.explicit_imported_types_representation_per_module[t.module];if(form==="exact-count")require(Number.isInteger(r.explicit_imported_types)&&r.explicit_imported_types===t.endpoints.length,"exact count");else if(form==="true-flag-with-explicit-full-count")require(r.explicit_imported_types===true&&Number.isInteger(r.full_type_count)&&r.full_type_count===t.endpoints.length,"flag/count");else require(form==="absent-with-full-type-count"&&r.schema===OLDEST&&!("explicit_imported_types"in r),"custom absent");
  for(const k of ["full_type_count","full_endpoint_count"])if(k in r)require(Number.isInteger(r[k])&&r[k]===t.endpoints.length,"declared full count");
  if("explicit_argument_counts"in r)require(same(arrayFor(r.explicit_argument_counts,t.endpoints),t.endpoints.map(n=>t.explicit_argument_counts[n])),"caller counts");
  if("argument_order"in r)require(same(arrayFor(r.argument_order,t.endpoints).map(v=>typeof v==="string"?v.trim().split(/\s+/):v),t.endpoints.map(n=>t.argument_order[n])),"caller order");
  return x;
 }
 const authorModel=Function(I.author_model+"\nreturn validateSourceReviewModel;")();
 for(const [index,t]of targets.entries()){
  const body=F[t.source_path.slice(I.prefix.length+1)],audit=F[t.audit_path.slice(I.prefix.length+1)],text=F[t.original_source_review.local_file],r=JSON.parse(text),x=currentContract(r,t,body,audit),v=V.modules[index];
  add("current original source/audit/review complete bytes "+t.module,pinned(body,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob})&&pinned(audit,{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob})&&pinned(text,t.original_source_review));
  for(const role of ["source","audit"]){const e=by.get(t[role+"_origin_commit"]+":"+t[role+"_origin_path"]);add("current target cache source authority "+t.module+"/"+role,!!e&&e.expected.bytes===t[role+"_bytes"]&&e.expected.sha256===t[role+"_sha256"]&&e.expected.git_blob_sha1===t[role+"_git_blob"]);}
  const re=by.get(t.original_source_review.commit+":"+t.original_source_review.path);add("current genuine report original cache authority "+t.module,!!re&&re.expected.git_blob_sha1===t.original_source_review.git_blob&&re.expected.sha256===t.original_source_review.sha256);
  add("current full imported types and caller vectors "+t.module,v.module===t.module&&same(v.endpoints,t.endpoints)&&same(t.endpoints.map(n=>v.full_public_types[n]),x.raw.map(s=>s.trim()))&&same(t.endpoints.map(n=>v.full_expanded_types[n]),x.expanded.map(s=>s.trim()))&&same(v.argument_order,t.argument_order)&&same(v.explicit_argument_counts,t.explicit_argument_counts));
  const positive=authorModel(r,t,body,audit,schemas);add("independent/author current representation agree "+t.module,positive.native_acceptance===false&&same(t.endpoints.map(n=>positive.full_public_types[n]),x.raw.map(s=>s.trim())));
  const mutants=[
   ["missing all source aliases",q=>{for(const k of ["source_origin_commit","source_snapshot","reviewed_commit","source_origin"])delete q[k];delete q.source.commit;}],
   ["conflicting source alias",q=>q.source_snapshot="0".repeat(40)],
   ["missing audit Git aliases",q=>{delete q.audit.git_blob;delete q.audit.git_blob_sha1;}],
   ["conflicting audit Git alias",q=>q.audit.git_blob_sha1="1".repeat(40)],
   ["wrong audit origin",q=>q.audit_origin="2".repeat(40)],
   ["wrong complete imported count form",q=>q.explicit_imported_types=typeof q.explicit_imported_types==="boolean"?1:true],
   ["wrong current full type alias",q=>q.raw_public_types=x.raw.map((s,n)=>n?s:s+" ")],
   ["truncated full endpoint count",q=>q.full_type_count=t.endpoints.length-1],
   ["wrong declared caller vector",q=>q.argument_order=t.endpoints.map(()=>[])],
   ["invented native acceptance",q=>q.native_acceptance=true]
  ];
  for(const [label,mutate]of mutants){const q=clone(r);mutate(q);let own=false,author=false;try{currentContract(q,t,body,audit);}catch{own=true;}try{authorModel(q,t,body,audit,schemas);}catch{author=true;}models.push({module:t.module,label,independent_rejected:own,author_model_rejected:author});add("reject exact representation mutation "+t.module+"/"+label,own&&author);}
 }
 const grafts=J("ORIGINAL_GIT_BINDINGS.json").grafts;add("exact inherited111 graft count",grafts.length===111);
 for(const g of grafts){const e=tree.get(g.path);add("actual inherited graft leaf "+g.path,e?.mode==="100644"&&e.type==="blob"&&e.sha===g.git_blob&&e.size===g.bytes);}
 const py=I.schemaPython;
 add("Python exact scalar types avoid bool/int conflation",py.includes('type(reviewed["explicit_imported_types"]) is int')&&py.includes('reviewed["explicit_imported_types"] is True')&&py.includes('type(reviewed["full_type_count"]) is int'));
 add("Python rejects every declared origin/Git alias",py.includes("values and all(value == expected_commit for value in values)")&&py.includes('blobs and all(value == target[role + "_git_blob"] for value in blobs)'));
 add("Python current v0 and custom original identities literal",py.includes("81fc0ce40ebdbf4450a8ea74998ed9d75c5dde3b")&&py.includes("eddb3b8dfcc7004a0b9c8c253ab1491905cf2479")&&py.includes("022d85857048f262d44f2b8a0b7b8725d32cbab0")&&py.includes("ad5db125199cc76cdb6b39a98677882a50ea2f46"));
 return{schema:"p196-r134-next8-data-independent-inspection-v1",reviewed_data_commit:I.core,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,boundary_models:models.length,models,scope:{new_modules:8,full_endpoints:11,new_stages:24,old_providers:114,dag_nodes:122},qualification:"Independent source/data/interface checks. JavaScript boundary models do not claim Python execution, Lean acceptance, original access, or proof replay.",operations:I.readBoundary};
}