function reviewTransport(X,H) {
 const checks=[],facts={},pubtypes={};
 const ok=(name,condition,detail=null)=>checks.push({name,pass:!!condition,...(detail===null?{}:{detail})});
 const stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
 const same=(a,b)=>stable(a)===stable(b), pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.git_blob_sha1});
 const F=X.files,I=X.author_input,BF=X.binding_files,MD=X.metadata;
 const core="ca6730ce5106da7b5cf28682618ba716590b0a78",parent="f0a5fd86f06aff758793cd5719859bb605ce89ba",snapshot="9bfe9973d15882efeefdb9322686894cca171ef8",bound="f99522b34e0ce637f77878ac694b60ca3327f33c",final="56e3ba76d0f0dea53defb3a3ea73faa8c9ed125e";
 const P=I.prefix,S=JSON.parse(F["scope.json"]),D=JSON.parse(F["CONTROL_DELTA.json"]),FB=JSON.parse(F["FUNCTION_BINDINGS.json"]),M=JSON.parse(F["GIT_ORIGIN_CACHE_MANIFEST.json"]),B=JSON.parse(F["ORIGIN_CACHE_BINDING.json"]),CT=JSON.parse(BF["CONTROL_REVIEW_CONTRACT.json"]);
 const corePaths=new Map(X.core_paths.map(r=>[r.path,r]));
 function pathMatches(binding,sha,bytes) {
  if(!binding||binding.entry.type!=="blob"||binding.entry.mode!=="100644"||binding.entry.sha!==sha||binding.entry.size!==bytes)return false;
  let tree=MD["commits/"+binding.commit]?.tree.sha; const names=binding.path.split("/");
  if(binding.parents.length!==names.length)return false;
  return binding.parents.every((r,i)=>{const good=r.tree===tree&&r.entry.path===names[i];tree=r.entry.sha;return good;});
 }
 ok("67 complete runtime packet files",Object.keys(F).length===67&&X.inventory.files.length===67);
 for(const r of X.inventory.files){const p=H(F[r.path]);ok("Complete packet bytes and actual core path: "+r.path,same(p,r.pin)&&pathMatches(corePaths.get(P+"/"+r.path),p.git_blob,p.bytes));}
 const manifest=JSON.parse(F["transport_revision/INPUTS_MANIFEST.json"]),parts=manifest.parts.map(p=>F["transport_revision/"+p.path]).join("");
 ok("35 complete serialized author input parts",manifest.parts.length===35&&same(H(parts),pin(manifest.complete_input))&&same(JSON.parse(parts),I));
 const beforeScope=JSON.parse(I.before["scope.json"].text),frozen=["status","source_commit","activation_base","root_control_review","independent_control_review"];
 const reduced=o=>Object.fromEntries(Object.entries(o).filter(([k])=>!frozen.includes(k)));
 ok("Scope outside five freeze fields unchanged",same(reduced(S),reduced(beforeScope)));
 ok("Current scope inactive and four identities unset",S.status==="PREPARED_INACTIVE"&&frozen.slice(1).every(k=>S[k]===null));
 ok("Exact 9/full9/27/91/old6/111 scope",S.targets.length===9&&S.new_module_count===9&&S.new_endpoint_count===9&&S.new_native_stages===27&&S.old_module_count===91&&S.legacy_module_count===6&&S.legacy_graft_count===111);
 ok("No old proof, new tools, trace, ledger or original receiving action",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>S[k]===0)&&S.canonical_verifier_invoked===false);
 ok("Current target descriptor exact",H(stable(S.targets)).sha256===CT.target_descriptor_sha256);
 const fileGroups={};for(const f of D.frames)(fileGroups[f.file]??=[]).push(f);
 ok("19 exact transport frames in three existing Python files",D.frames.length===19&&same(Object.keys(fileGroups).sort(),["prepare_nine_union91_gate.py","restore_original_members.py","restore_union91.py"]));
 for(const [file,frames]of Object.entries(fileGroups)){
  let forward=I.before[file].text;
  for(const f of frames){const at=forward.indexOf(f.before);ok("Unique whole forward frame: "+f.label,f.count===1&&at>=0&&forward.indexOf(f.before,at+f.before.length)<0);if(at<0)continue;forward=forward.slice(0,at)+f.after+forward.slice(at+f.before.length);}
  ok("Complete forward runtime equality: "+file,forward===F[file]);
  let inverse=F[file];
  for(const f of [...frames].reverse()){const at=inverse.indexOf(f.after);ok("Unique whole inverse frame: "+f.label,at>=0&&inverse.indexOf(f.after,at+f.after.length)<0);if(at<0)continue;inverse=inverse.slice(0,at)+f.before+inverse.slice(at+f.after.length);}
  ok("Complete inverse runtime equality: "+file,inverse===I.before[file].text);
 }
 function blocks(t){const q=[...t.matchAll(/^(?:def|class) ([A-Za-z_]\w*)\b[^\n]*\n/gm)];return {preamble:t.slice(0,q[0]?.index||0),map:new Map(q.map((m,i)=>[m[1],t.slice(m.index,i+1<q.length?q[i+1].index:t.length)]))};}
 const blockMaps={};
 for(const [file,v]of Object.entries(FB.files)){
  const a=blocks(I.before[file].text),b=blocks(F[file]);blockMaps[file]={a,b};
  ok("Complete Python preambles: "+file,a.preamble===v.preamble_before&&b.preamble===v.preamble_after);
  ok("Complete top-level declaration name set: "+file,same([...new Set([...a.map.keys(),...b.map.keys()])].sort(),v.callable_frames.map(x=>x.name).sort()));
  for(const f of v.callable_frames)ok("Whole callable binding: "+file+"::"+f.name,(a.map.get(f.name)??null)===(f.before??null)&&(b.map.get(f.name)??null)===(f.after??null)&&f.unchanged===((f.before??null)===(f.after??null)));
 }
 const cb=blockMaps["prepare_nine_union91_gate.py"],ub=blockMaps["restore_union91.py"],lb=blockMaps["restore_original_members.py"];
 for(const name of ["NativeGate","native_limits","child_limits","observed_axioms","execute","collect","restore_original_imports","load_scope"])ok("Untouched controller guard body: "+name,cb.a.map.get(name)===cb.b.map.get(name));
 for(const name of ["BoundedReader","validate_authorities","assemble_archive","restore_carrier","receiving_ready","restore"])ok("Untouched union restoration body: "+name,ub.a.map.get(name)===ub.b.map.get(name));
 for(const name of ["checked_member","stored_original_members","restore_additional_module","restore"])ok("Untouched legacy authority body: "+name,lb.a.map.get(name)===lb.b.map.get(name));
 const reader=F["git_origin_cache.py"],controller=F["prepare_nine_union91_gate.py"];
 const readerGuards={
  duplicate_json:'object_pairs_hook=no_duplicates',
  canonical_path:'not path.is_absolute() and str(path) == value',
  no_symlink:'path.is_file() and not path.is_symlink()',
  metadata_cap:'0 <= expected["bytes"] <= MAX_METADATA_BYTES',
  full_metadata_pins:'pins(data) == {key: expected[key] for key in ("bytes", "sha256", "git_blob")}',
  snapshot_identity:'snapshot_metadata["tree"]["sha"] == self.snapshot_tree',
  original_path_chain:'item["parent_tree_sha"] == tree and item["path"] == segment',
  exact_address_map:'cache_path == CACHE_PREFIX + "/" + commit + "/" + path',
  cache_subtree:'cache_tree == self.snapshot_cache_tree',
  exact_cache_set:'set(actual) == set(self.cache_paths)',
  caller_cap:'0 <= origin["bytes"] <= maximum',
  exact_caller_pins:'{key: origin[key] for key in ("bytes", "sha256", "git_blob")} == selected',
  current_size:'int(git(self.root, "cat-file", "-s", target)) == selected["bytes"]',
  complete_payload_pin:'pins(data) == selected',
  no_origin_claim:'"historical_local_git_existence_claimed": False'
 };
 for(const [name,fragment]of Object.entries(readerGuards))ok("Mapped reader guard: "+name,reader.includes(fragment));
 ok("Reader has no historical fetch or direct remote acquisition",!/\bfetch\b/.test(reader.split('"""').slice(2).join('"""'))&&!/urlopen|requests\.|urllib|curl|wget|git.*clone/.test(reader));
 ok("Reader returns original raw bytes without format substitution",reader.includes('data = git(self.root, "show", target)')&&reader.includes("return data"));
 ok("Fresh control reads remain current Git",cb.b.map.get("review_bytes").includes('if historical else git("show",origin)')&&cb.b.map.get("review_bytes").includes('git("show",')&&cb.b.map.get("preflight").includes('scope["activation_base"]'));
 ok("Only original source reviews request historical mode",(controller.match(/review_bytes\([^\n]*historical=True/g)||[]).length===1&&controller.includes('review_bytes(target["original_source_review"],historical=True)'));
 ok("No historical fetch survives in two restorers",!/["']fetch["']/.test(F["restore_original_members.py"]+F["restore_union91.py"])&&!F["restore_original_members.py"].includes("def fetch_commit")&&!F["restore_union91.py"].includes("def ensure_commit"));
 ok("Adapter injection reaches both restoration modules",cb.b.map.get("union_module").includes("ORIGIN_CACHE=origin_cache()")&&cb.b.map.get("prepare").includes("ORIGIN_CACHE=origin_cache()"));
 for(const [file,role]of [["git_origin_cache.py","origin_cache_adapter"],["ORIGIN_CACHE_BINDING.json","origin_cache_binding"],["GIT_ORIGIN_CACHE_MANIFEST.json","origin_cache_manifest"]])ok("Reader loader binds complete current file: "+file,controller.includes(H(F[file]).sha256)&&controller.includes(H(F[file]).git_blob)&&same(H(F[file]),pin(CT.roles[role])));
 const roles=X.roles;
 ok("20 distinct current control roles",Object.keys(CT.roles).length===20&&roles.length===20);
 for(const [role,p]of Object.entries(CT.roles)){const f=p.path.slice(P.length+1),text=F[f]??I.before[f]?.text;ok("Full current role body and actual core path: "+role,typeof text==="string"&&same(H(text),pin(p))&&pathMatches(roles.find(x=>x.role===role)?.binding,p.git_blob,p.bytes));}
 ok("All 17 old roles keep paths and 14 retain whole bytes",Object.keys(I.contract.roles).length===17&&Object.entries(I.contract.roles).every(([r,p])=>CT.roles[r].path===p.path)&&Object.entries(I.contract.roles).filter(([r,p])=>same(pin(p),pin(CT.roles[r]))).length===14);

 const actualCache=X.cache_tree;ok("Full cache tree enumerated without truncation",actualCache.sha===B.snapshot_cache_tree&&actualCache.truncated===false);
 const leaves=actualCache.tree.filter(x=>x.type==="blob"),leafMap=new Map(leaves.map(x=>[B.cache_prefix+"/"+x.path,x]));
 ok("153 exact cache leaves and 14 opaque entries",leaves.length===153&&M.entries.length===153&&M.entries.filter(x=>x.content_kind==="opaque_binary").length===14);
 ok("Original metadata has exactly 28 commits",Object.keys(M.original_api_commits).length===28&&I.original_metadata.commits.length===28);
 for(const [id,old]of Object.entries(M.original_api_commits)){const current=MD["commits/"+id];ok("Fresh original API identity: "+id,current?.sha===id&&current.tree.sha===old.tree.sha&&same(current.parents.map(x=>x.sha),old.parents.map(x=>x.sha)));}
 for(const e of M.entries){
  const key=e.original_commit+":"+e.original_path;let tree=MD["commits/"+e.original_commit]?.tree.sha;
  let valid=e.original_root_tree===tree,parts=e.original_path.split("/");
  valid&&=e.original_path_chain.length===parts.length;
  for(let i=0;i<e.original_path_chain.length;i++){
   const q=e.original_path_chain[i],a=MD["trees/"+q.parent_tree_sha]?.tree?.find(x=>x.path===parts[i]);
   valid&&=q.parent_tree_sha===tree&&!!a&&["path","mode","type","sha"].every(k=>a[k]===q[k])&&(a.type!=="blob"||a.size===q.size);tree=q.sha;
  }
  const l=leafMap.get(e.cache_path),p=e.expected,last=e.original_path_chain.at(-1);
  ok("Fresh complete origin path and exact cache leaf: "+key,valid&&e.cache_path===B.cache_prefix+"/"+e.original_commit+"/"+e.original_path&&l?.mode==="100644"&&l.type==="blob"&&l.sha===p.git_blob_sha1&&l.size===p.bytes&&last.sha===p.git_blob_sha1&&last.size===p.bytes&&["path","mode","type","sha","size"].every(k=>e.original_leaf[k]===last[k]));
 }
 ok("Cache path set exactly equals original address map",same(leaves.map(x=>B.cache_prefix+"/"+x.path).sort(),M.entries.map(x=>x.cache_path).sort()));
 const expectedCalls=new Map();
 function add(p,cap,label){const key=p.commit+":"+p.path,record={commit:p.commit,path:p.path,...pin(p)};const old=expectedCalls.get(key);if(old&&!same(old.pin,record))throw Error("Conflicting original pin "+key);if(!old)expectedCalls.set(key,{pin:record,caps:[],labels:[]});expectedCalls.get(key).caps.push(cap);expectedCalls.get(key).labels.push(label);}
 for(const t of S.targets){for(const role of ["source","audit"])add({commit:t[role+"_origin_commit"],path:t[role+"_origin_path"],bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]},t[role+"_bytes"],role+":"+t.module);add(t.original_source_review,t.original_source_review.bytes,"source_review:"+t.module);}
 const legacy=JSON.parse(I.before["ADDITIONAL_ORIGINAL_IMPORTS.json"].text);
 for(const m of legacy.modules)for(const p of [m.intake_review,m.file_manifest,m.transport_receipt,...m.members])add(p,p.bytes,"legacy");
 const carrier=JSON.parse(I.before["CARRIER85_MANIFEST.json"].text);
 for(const p of carrier.parts)add(p,carrier.max_part_bytes,"carrier_part");
 add({commit:carrier.commit,path:carrier.original_parts_manifest.path,bytes:carrier.original_parts_manifest.bytes,sha256:carrier.original_parts_manifest.sha256,git_blob:carrier.original_parts_manifest.blob},16384,"carrier_manifest");
 const receiveBinding=JSON.parse(I.before["RECEIVING_BINDING.json"].text),received=JSON.parse(I.before["RECEIVED_1912.json"].text);
 add(receiveBinding.descriptor_origin,1048576,"received_descriptor");
 for(const [role,p]of Object.entries(received.carrier.members))add(p,["source","object","audit"].includes(role)?4194304:1048576,"received_"+role);
 ok("Independent runtime traversal covers exact 153 historical addresses",expectedCalls.size===153&&same([...expectedCalls.keys()].sort(),M.entries.map(e=>e.original_commit+":"+e.original_path).sort()));
 for(const e of M.entries){const key=e.original_commit+":"+e.original_path,r=expectedCalls.get(key),inventory=I.read_addresses.entries.find(x=>x.original_commit===e.original_commit&&x.original_path===e.original_path);ok("Unchanged call pins and every caller cap: "+key,!!r&&same(pin(r.pin),pin(e.expected))&&r.caps.every(c=>e.expected.bytes<=c)&&inventory?.bytes===e.expected.bytes&&inventory.sha256===e.expected.sha256&&inventory.git_blob_sha1===e.expected.git_blob_sha1&&inventory.read_roles.every(q=>r.caps.includes(q.maximum_bytes)));}
 const provider=JSON.parse(I.before["PROVIDER_UNION.json"].text),byModule=new Map(provider.providers.map(r=>[r.module,r])),seen=new Set();
 ok("Unchanged provider union partition and Foundation overlap",provider.providers.length===91&&byModule.size===91&&provider.providers.filter(x=>x.restoration==="carrier85").length===85&&provider.providers.filter(x=>x.restoration==="old6").length===5&&provider.providers.filter(x=>x.restoration==="received1912").length===1&&provider.additional_carrier_provider_count===84);
 for(const m of provider.order){const r=byModule.get(m);ok("Accepted provider topological imports: "+m,!!r&&r.imports.every(x=>x==="Std"||seen.has(x))&&!seen.has(m));seen.add(m);}
 ok("Exact provider order covers 91",seen.size===91&&provider.order.length===91);
 const targetReads=new Map(X.targets.map(x=>[x.module+":"+x.kind,x]));
 for(const t of S.targets){
  const src=targetReads.get(t.module+":source"),au=targetReads.get(t.module+":audit"),rr=targetReads.get(t.module+":source_review"),review=JSON.parse(rr.content),ep=t.endpoints[0],short=ep.slice(ep.lastIndexOf(".")+1);
  ok("Target full source/audit/genuine bytes and actual paths: "+t.module,["source","audit"].every(role=>{const x=role==="source"?src:au;return same(H(x.content),{bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]})&&pathMatches(x.binding,t[role+"_git_blob"],t[role+"_bytes"]);})&&same(H(rr.content),pin(t.original_source_review))&&pathMatches(rr.binding,t.original_source_review.git_blob,t.original_source_review.bytes));
  ok("Genuine source report exact current identities: "+t.module,review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.checks_failed===0&&review.checks_passed>0&&same(review.blockers,[])&&review.module===t.module&&same(review.endpoints,t.endpoints)&&review.reviewed_commit===t.source_origin_commit&&same(pin(review.source),{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob})&&same(pin(review.audit),{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));
  const start=src.content.search(new RegExp("^theorem "+short+"\\b","m")),nameEnd=start+("theorem "+short).length,cut=src.content.indexOf(":=",nameEnd),raw=src.content.slice(nameEnd,cut);
  const examples=[...au.content.matchAll(/^example\b/gm)],astart=examples[0]?.index+7,acut=au.content.indexOf(":=",astart),araw=au.content.slice(astart,acut);
  ok("Complete raw public and imported audit type: "+t.module,start>=0&&cut>nameEnd&&examples.length===1&&raw===araw&&raw===review.raw_public_types[ep]&&araw===review.raw_expanded_types[ep]&&raw.trim()===review.full_public_types[ep]&&araw.trim()===review.full_expanded_types[ep]);
  const body=au.content.slice(acut+2).split(/\n#print/)[0].trim().replace(/^by\s+exact\s+/,"").replace(/\s+/g," ");
  ok("All explicit audit callers in exact order: "+t.module,body===ep+" "+review.argument_order[ep].join(" ")&&review.argument_order[ep].length===review.explicit_argument_counts[ep]&&review.explicit_imported_types===1);
  ok("Standalone importer context and strict options: "+t.module,au.content.includes("import "+t.module+"\n")&&au.content.split("\n").some(l=>/^open\s/.test(l)&&l.split(/\s+/).includes("DecimalDigits")&&l.split(/\s+/).includes("Lychrel196"))&&(!/\b(?:Admissible|carry|nextWidth|nextColumns)\b/.test(raw)||au.content.includes("FoldedDecimal"))&&au.content.includes("set_option autoImplicit false")&&controller.includes('"-DElab.async=false"')&&!au.content.includes("set_option Elab.async true")&&au.content.includes("#print axioms "+ep));
  const imports=[...src.content.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  ok("New target uses only earlier accepted providers or new predecessors: "+t.module,same(imports,t.imports)&&imports.every(x=>x==="Std"||seen.has(x))&&!seen.has(t.module));seen.add(t.module);
  pubtypes[ep]={raw_type:raw,trimmed_type:raw.trim(),callers:review.argument_order[ep],source_origin:{commit:t.source_origin_commit,path:t.source_origin_path,bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob},audit_origin:{commit:t.audit_origin_commit,path:t.audit_origin_path,bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob},genuine:t.original_source_review};
 }

 const chain=[[parent,snapshot],[core,parent],[bound,core],[final,bound]];
 for(const [child,par]of chain)ok("Actual linear documentary parent: "+child,MD["commits/"+child]?.parents.length===1&&MD["commits/"+child].parents[0].sha===par);
 ok("Exact core 55 additions and 12 modifications only",X.core_delta.length===67&&X.core_delta.filter(x=>x.status==="added").length===55&&X.core_delta.filter(x=>x.status==="modified").length===12&&same(X.core_delta.map(x=>x.path).sort(),Object.keys(F).map(x=>P+"/"+x).sort()));
 ok("Core delta leaves sources, audits, provider copies and workflow untouched",X.core_delta.every(x=>x.path.startsWith(P+"/")&&!x.path.startsWith(P+"/sources/")&&!x.path.startsWith(P+"/reviews/")&&!x.path.startsWith(P+"/original-members/")&&!x.path.endsWith(".yml")&&!x.path.endsWith(".yml.txt")));
 const bd=JSON.parse(BF["transport_revision/BINDING_DELTA.json"]);
 ok("Binding exactly 3 documentary whole frames and 7 added evidence files",bd.frames.length===3&&X.binding_delta.length===10&&X.binding_delta.filter(x=>x.status==="modified").length===3&&X.binding_delta.filter(x=>x.status==="added").length===7);
 for(const f of bd.frames){const before=JSON.parse(f.before_text),after=JSON.parse(f.after_text),inverse=JSON.parse(f.after_text);let expected=JSON.parse(f.before_text);
  if(f.path==="CONTROL_REVIEW_CONTRACT.json"){expected.reviewed_commit=core;expected.source_identity_binding_pending=false;inverse.reviewed_commit=before.reviewed_commit;inverse.source_identity_binding_pending=before.source_identity_binding_pending;}
  else if(f.path==="READINESS.json"){expected.source_core=core;expected.pending=expected.pending.filter(x=>x!=="actual runtime publication and binding");inverse.source_core=before.source_core;inverse.pending=before.pending;}
  else if(f.path==="transport_revision/CURRENT_TRANSPORT_FILE_PINS.json"){expected.source_core=core;expected.status="ACTUAL_CORE_PUBLISHED_REVIEW_PENDING";inverse.source_core=before.source_core;inverse.status=before.status;}
  else ok("No unapproved documentary binding frame",false,f.path);
  ok("Full binding forward/inverse: "+f.path,F[f.path]===f.before_text&&BF[f.path]===f.after_text&&same(after,expected)&&same(inverse,before)&&same(H(f.before_text),f.before_pin)&&same(H(f.after_text),f.after_pin));
 }
 ok("Current contract exact core, role set, pending-only approval",CT.reviewed_commit===core&&CT.source_identity_binding_pending===false&&CT.current_approval===false&&same(CT.roles,JSON.parse(F["CONTROL_REVIEW_CONTRACT.json"]).roles)&&same(CT.controls_required,["root","independent"])&&CT.distinct_reviewer_strings_required===true);
 ok("Contract requires historical-cache guard and unchanged original authority",CT.required_literals.historical_origin_cache_ready===true&&CT.required_literals.historical_git_fetches===0&&CT.required_literals.original_authority_preserved===true&&CT.required_literals.source_audit_changed===false&&CT.required_literals.source_api_reviews_preserved===true);
 ok("Final is only complete publication receipt addition",X.final_delta.length===1&&X.final_delta[0].status==="added"&&X.final_delta[0].path===P+"/transport_revision/PUBLICATION_READBACK.json"&&H(X.final_receipt).git_blob===X.final_delta[0].after.sha&&H(X.final_receipt).bytes===40514);
 const receipt=JSON.parse(X.final_receipt);
 ok("Final receipt binds exact core/binding and no native claim",receipt.source_core===core&&receipt.binding_commit===bound&&receipt.scope_freeze_fields_null===true&&receipt.native_acceptance===false&&receipt.active_native_workflow_absent===true);
 ok("Whole author source runner independently returned 500/0 and 20 outputs",X.author_run.result.checks_passed===500&&X.author_run.result.checks_failed===0&&X.author_run.result.generated_files===20&&X.author_run.runner_body_exact===true);
 ok("Whole author binding runner independently returned 40/0 and 6 outputs",X.binding_run.result.checks_passed===40&&X.binding_run.result.checks_failed===0&&X.binding_run.result.generated_files===6&&X.binding_run.runner_body_exact===true);

 const actualExtras=new Map(X.extra_paths.map(x=>[x.commit+":"+x.path,x]));
 const snapCache=actualExtras.get(snapshot+":"+B.cache_prefix),snapManifest=actualExtras.get(snapshot+":"+B.manifest_origin.path);
 ok("Actual snapshot and current core preserve one cache tree",snapCache?.entry.sha===B.snapshot_cache_tree&&X.cache_binding.entry.sha===B.snapshot_cache_tree&&same(MD["commits/"+snapshot].tree,B.snapshot_actual_metadata.tree)&&MD["commits/"+snapshot].sha===B.snapshot_actual_metadata.sha);
 ok("Manifest complete bytes have an actual DATA path",snapManifest?.entry.sha===H(F["GIT_ORIGIN_CACHE_MANIFEST.json"]).git_blob&&snapManifest.entry.size===H(F["GIT_ORIGIN_CACHE_MANIFEST.json"]).bytes);
 ok("Native workflow is absent in actual author final",X.workflow_tree&&!X.workflow_tree.truncated&&!X.workflow_tree.tree.some(x=>x.path==="research-serotine134-nine-source-union91.yml"));
 for(const [name,sha]of [["sources","b76ffa1a0b97f8c6292b35af79a484a00e2d2152"],["reviews","18cd0d6ec0ffe06befeb763795881cefd3fcdfaa"],["original-members","62b1b5611cee8407d8cb129424e0f6cb4cfefdfc"]])ok("Actual final preserves complete inherited subtree: "+name,actualExtras.get(final+":"+P+"/"+name)?.entry.sha===sha);
 ok("Current strict flags preserve single-thread, autoImplicit, async and warning policy",controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 ok("Self-manifest repair retains 605 payload members plus one manifest",ub.b.map.get("restore_carrier").includes("SHA256SUMS")&&ub.b.map.get("restore_carrier")===ub.a.map.get("restore_carrier")&&carrier.expected_regular_members===605&&carrier.expected_regular_file_bytes===105944620);

 facts.current_core=core;facts.current_binding=bound;facts.author_final=final;facts.packet_files=67;facts.current_roles=20;facts.historical_addresses=153;facts.original_api_commits=28;facts.opaque_entries=14;facts.runtime_frames=19;facts.target_modules=9;facts.target_full_types=9;facts.provider_count=91;facts.native_stages=27;facts.legacy_modules=6;facts.grafts=111;
 return {schema:"p196-r126-origin-cache-independent-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,facts,public_types:pubtypes};
}

