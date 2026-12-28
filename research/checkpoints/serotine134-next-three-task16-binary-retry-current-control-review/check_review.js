function checkRetry16Control(I,B,H){
 const checks=[],ok=(name,pass,detail)=>{const r={name,pass:!!pass};if(detail!==undefined)r.detail=detail;checks.push(r);};
 const canon=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(canon):Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]))):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),exact=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=v=>JSON.parse(JSON.stringify(v)),j=n=>JSON.parse(B[n]),m=n=>JSON.parse(I.metadata[n].body),pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;};
 const D=j("CONTROL_DELTA.json"),L=j("FUNCTION_BINDINGS.json"),C=j("bound:CONTROL_REVIEW_CONTRACT.json"),C0=j("after:CONTROL_REVIEW_CONTRACT.json"),CB=j("before:CONTROL_REVIEW_CONTRACT.json"),N=j("retry-task16/PARENT_NORMALIZATION.json"),A=j("bound:binding/ACTUAL_SOURCE_BINDING.json"),S=j("after:scope.json"),SB=j("before:scope.json"),T=j("literal:FULL_TYPE_INVENTORY.json"),P=j("literal:PROJECT_CLOSURE.json"),U=j("literal:PROVIDER_UNION122.json");
 const old=j("baseline:GIT_ORIGIN_CACHE_MANIFEST.json"),now=j("literal:GIT_ORIGIN_CACHE_MANIFEST.json"),tree=m("bound_prep_tree"),leaves=Object.fromEntries(tree.tree.map(x=>[x.path,x])),pre=I.prefix+"/";
 for(const[n,r]of Object.entries(I.references))ok("complete ordinary reference "+n,pin(B[n],r));
 for(const[n,r]of Object.entries(I.metadata))ok("complete metadata snapshot "+n,pin(r.body,r));
 function applyJson(body,frames,orders,inverse=false){
  let v=JSON.parse(body);
  for(const f of inverse?[...frames].reverse():frames){
   const from=inverse?"after":"before",to=inverse?"before":"after",path=f.path;
   if(path.length===0){if(f[from+"_exists"]!==true||!eq(v,f[from]))throw Error("root frame");v=clone(f[to]);continue;}
   let p=v;for(const k of path.slice(0,-1)){if(p===undefined||p===null)throw Error("missing parent "+path);p=p[k];}
   const key=path[path.length-1],exists=Object.prototype.hasOwnProperty.call(p,key);
   if(exists!==f[from+"_exists"]||(exists&&!eq(p[key],f[from])))throw Error("frame precondition "+path.join("."));
   if(f[to+"_exists"])p[key]=clone(f[to]);else delete p[key];
  }
  for(const order of orders||[]){
   const wanted=order[inverse?"before":"after"];let parent=null,vv=v,key;
   for(const k of order.path){parent=vv;key=k;vv=vv[k];}
   if(!eq(Object.keys(vv).sort(),[...wanted].sort()))throw Error("order keys "+order.path);
   const rebuilt=Object.fromEntries(wanted.map(k=>[k,vv[k]]));if(parent===null)v=rebuilt;else parent[key]=rebuilt;
  }
  return JSON.stringify(v,null,2)+"\n";
 }
 function applyText(body,frames,inverse=false){
  for(const f of inverse?[...frames].reverse():frames){const a=inverse?f.after:f.before,b=inverse?f.before:f.after;if(body.split(a).length-1!==f.count)throw Error("text count "+f.id);body=body.split(a).join(b);}return body;
 }
 ok("exact19 reversible pairs",D.file_pairs.length===19);
 ok("exact210 JSON and10 text frames",D.file_pairs.filter(x=>x.kind==="json").reduce((n,x)=>n+x.frames.length,0)===210&&D.file_pairs.filter(x=>x.kind==="text").reduce((n,x)=>n+x.frames.length,0)===10);
 for(const p of D.file_pairs){
  const before=B["before:"+p.path],after=B["after:"+p.path];
  ok("declared before/after pins "+p.path,pin(before,p.before)&&pin(after,p.after_pin));
  try{const f=p.kind==="json"?applyJson(before,p.frames,p.key_orders):applyText(before,p.frames),r=p.kind==="json"?applyJson(after,p.frames,p.key_orders,true):applyText(after,p.frames,true);ok("whole forward and inverse "+p.path,f===after&&r===before);}catch(e){ok("whole forward and inverse "+p.path,false,String(e));}
 }
 ok("actual core sole DATA parent",m("core_meta").sha===I.reviewed_commit&&m("core_meta").tree.sha===I.reviewed_tree&&eq(m("core_meta").parents.map(x=>x.sha),[D.actual_data_snapshot]));
 ok("actual DATA sole approved genuine parent",m("data_meta").sha===D.actual_data_snapshot&&eq(m("data_meta").parents.map(x=>x.sha),[D.actual_parent.commit])&&D.actual_parent.commit==="d8d2c1804776877cdaa5ba378e44bd22dd5b6c05");
 ok("actual bound child sole current core",m("bound_meta").sha===I.binding_commit&&eq(m("bound_meta").parents.map(x=>x.sha),[I.reviewed_commit]));
 const cf=m("core_delta").files,df=m("data_delta").files,bf=m("bound_delta").files;
 ok("core exact20 modifications and4 additions",cf.length===24&&cf.filter(x=>x.status==="modified").length===20&&cf.filter(x=>x.status==="added").length===4&&cf.every(x=>x.filename.startsWith(pre)));
 ok("DATA exactly manifest and two ordinary cache leaves plus status",df.length===4&&df.filter(x=>x.status==="modified").length===1&&df.filter(x=>x.status==="added").length===3&&df.every(x=>x.filename.startsWith(pre)));
 ok("bound exactly four documentary modifications",bf.length===4&&bf.every(x=>x.status==="modified")&&eq(bf.map(x=>x.filename.slice(pre.length)).sort(),["CONTROL_REVIEW_CONTRACT.json","READINESS.json","binding/ACTUAL_SOURCE_BINDING.json","binding/BINDING_CHECKS.json"].sort()));
 ok("complete scoped tree response",tree.truncated===false&&tree.sha==="fbc40b124595a031e12977b50d63b408973181a9");
 const dir=m("directory"),top=tree.tree.filter(x=>!x.path.includes("/"));
 ok("scoped tree bound to whole actual core directory",dir.length===top.length&&dir.every(x=>{const y=leaves[x.name];return y&&y.sha===x.sha&&y.type===(x.type==="dir"?"tree":"blob")&&(x.type==="dir"||y.size===x.size);}));
 for(const [role,r]of Object.entries(C.roles)){
  const path=r.path.slice(pre.length),leaf=leaves[path],author=A.actual_runtime_roles[role];
  ok("actual current role "+role,r.path.startsWith(pre)&&leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===r.git_blob&&leaf.size===r.bytes&&author&&author.sha===leaf.sha&&author.size===leaf.size&&author.full_path===r.path);
 }
 ok("exact64 roles with no key substitution",Object.keys(C.roles).length===64&&eq(Object.keys(C.roles),Object.keys(CB.roles))&&eq(C.roles,C0.roles));
 ok("only five runtime role pins change",eq(Object.keys(C.roles).filter(k=>!eq(C.roles[k],CB.roles[k])).sort(),["controller","origin_cache_adapter","origin_cache_binding","origin_cache_manifest","source_review_schema_allowlist"].sort()));
 const inh=j("inherited_review");
 ok("whole previous independent control authenticated",inh.reviewed_commit===I.baseline_runtime&&inh.schema===C.required_report_schema&&inh.status===C.required_status&&inh.checks_failed===0&&inh.checks_passed>0&&pin(B.inherited_review,N.fields.find(x=>x.key==="independent_control_review").before));
 ok("all inherited baseline roles exact",Object.entries(CB.roles).every(([k,v])=>eq(v,inh[k])));
 const Cnorm=clone(C);Cnorm.reviewed_commit=null;Cnorm.source_identity_binding_pending=true;
 ok("only two contract identity fields bound",JSON.stringify(Cnorm,null,2)+"\n"===B["after:CONTROL_REVIEW_CONTRACT.json"]&&C.reviewed_commit===I.reviewed_commit&&C.source_identity_binding_pending===false);
 const ready=j("bound:READINESS.json"),rn=clone(ready);rn.source_core=null;rn.current_source_identity_bound=false;
 ok("only two readiness identity fields bound",JSON.stringify(rn,null,2)+"\n"===B["after:READINESS.json"]&&ready.source_core===I.reviewed_commit&&ready.current_source_identity_bound===true);
 ok("actual binding original core and pins",A.source_core===I.reviewed_commit&&A.source_core_tree===I.reviewed_tree&&A.source_prefix_tree===tree.sha&&pin(B["after:prepare_next_history_gate.py"],A.source_core_controller_pin)&&pin(B["bound:CONTROL_REVIEW_CONTRACT.json"],A.bound_contract_pin)&&pin(B["CONTROL_DELTA.json"],A.control_delta_pin));
 ok("actual binding counts64 and61",A.actual_role_count===64&&A.input_pin_count===61&&A.current_scope_unarmed===true);
 const normalized=j("actual_parent_scope");
 ok("actual spent scope full original pin",pin(B.actual_parent_scope,N.actual_scope)&&normalized.status==="FROZEN"&&pin(B["before:scope.json"],N.prepared_baseline));
 ok("exact five normalization fields",eq(N.fields.map(x=>x.key),["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 for(const f of N.fields){ok("normalization precondition "+f.key,eq(normalized[f.key],f.before));normalized[f.key]=clone(f.after);}
 ok("whole actual parent normalizes to prepared baseline",JSON.stringify(normalized,null,2)+"\n"===B["before:scope.json"]);
 try{
  const sp=D.file_pairs.find(x=>x.path==="scope.json"),forward=applyJson(JSON.stringify(normalized,null,2)+"\n",sp.frames,sp.key_orders),reverse=JSON.parse(applyJson(B["after:scope.json"],sp.frames,sp.key_orders,true));
  for(const f of [...N.fields].reverse())reverse[f.key]=clone(f.before);
  ok("composed current scope forward and exact spent-parent inverse",forward===B["after:scope.json"]&&JSON.stringify(reverse,null,2)+"\n"===B.actual_parent_scope);
 }catch(e){ok("composed current scope forward and exact spent-parent inverse",false,String(e));}
 ok("scope current unarmed with null activation fields",S.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>S[k]===null));
 ok("fixed3 modules7 endpoints9 stages122 providers125 DAG",S.targets.length===3&&S.new_module_count===3&&S.new_endpoint_count===7&&S.new_native_stages===9&&S.old_module_count===122&&S.provider_union_count===122&&P.project_order.length===125&&U.provider_count===122&&U.order.length===122);
 ok("no old replay/build/receiving request",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","receiver_original_requests_in_this_gate"].every(k=>S[k]===0)&&S.pending122_dependencies.length===0);
 ok("other two target descriptors fully literal",exact(S.targets.slice(1),SB.targets.slice(1)));
 ok("runtime target descriptors match scope",exact(j("after:RUNTIME_TARGETS.json").targets,S.targets));
 const serial=v=>JSON.stringify(canon(v)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 ok("exact current target descriptor digest",H(serial(S.targets)).sha256===C.target_descriptor_sha256&&C.target_descriptor_sha256===ready.target_descriptor_sha256);

 function assign(s,name){const a=s.indexOf(name+"=");if(a<0)throw Error("assignment "+name);let p=a+name.length+1;while(/\s/.test(s[p]))p++;let inString=false,esc=false,level=0;for(let i=p;i<s.length;i++){const ch=s[i];if(inString){if(esc)esc=false;else if(ch==="\\")esc=true;else if(ch==='"')inString=false;}else if(ch==='"')inString=true;else if(ch==="{"||ch==="[")level++;else if(ch==="}"||ch==="]"){level--;if(!level)return JSON.parse(s.slice(p,i+1));}}throw Error("unterminated "+name);}
 const current=B["after:prepare_next_history_gate.py"],prior=B["before:prepare_next_history_gate.py"],inputs=assign(current,"INPUT_PINS"),oldinputs=assign(prior,"INPUT_PINS");
 ok("exact61 executable input pins",Object.keys(inputs).length===61&&Object.keys(oldinputs).length===61);
 for(const[path,p]of Object.entries(inputs)){const leaf=leaves[path];ok("actual executable input "+path,leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.size===p.bytes&&leaf.sha===p.git_blob);}
 ok("only four INPUT_PINS change",eq(Object.keys(inputs).filter(k=>!eq(inputs[k],oldinputs[k])).sort(),["git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"].sort()));
 ok("expected target/endpoint header arrays fixed",eq(assign(current,"EXPECTED_MODULES"),S.targets.map(t=>t.module))&&eq(assign(current,"EXPECTED_ENDPOINTS"),S.targets.flatMap(t=>t.endpoints))&&eq(assign(current,"EXPECTED_MODULES"),assign(prior,"EXPECTED_MODULES"))&&eq(assign(current,"EXPECTED_ENDPOINTS"),assign(prior,"EXPECTED_ENDPOINTS")));
 ok("five controller header frames only",D.file_pairs.find(x=>x.path==="prepare_next_history_gate.py").frames.length===5&&current.slice(current.indexOf("\ndef sha("))===prior.slice(prior.indexOf("\ndef sha(")));
 function blocks(s,re){const ms=[...s.matchAll(re)];return Object.fromEntries(ms.map((x,i)=>[x[1],s.slice(x.index,ms[i+1]?.index??s.length)]));}
 const cb=blocks(current,/^(?:def|class) ([A-Za-z0-9_]+)\b/gm),ob=blocks(prior,/^(?:def|class) ([A-Za-z0-9_]+)\b/gm);
 ok("exact28 complete top-level callable spans",Object.keys(cb).length===28&&eq(Object.keys(cb),Object.keys(ob))&&L.controller.length===28);
 for(const r of L.controller)ok("literal whole callable "+r.name,cb[r.name]===ob[r.name]&&pin(cb[r.name],r.after)&&pin(ob[r.name],r.before));
 const cm=blocks(cb.NativeGate,/^    def ([A-Za-z0-9_]+)\b/gm),om=blocks(ob.NativeGate,/^    def ([A-Za-z0-9_]+)\b/gm);
 ok("exact seven NativeGate methods",Object.keys(cm).length===7&&L.native_methods.length===7);
 for(const r of L.native_methods)ok("literal native method "+r.name,cm[r.name]===om[r.name]&&pin(cm[r.name],r.after));
 ok("stage5290 preserves strict compile same-object replay audit",H(cm.stage).bytes===5290&&H(cm.stage).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d"&&cm.stage.includes('command=[self.lean,*FLAGS')&&cm.stage.includes('command=[self.checker,"-v",module]')&&cm.stage.includes('assert after_object==before_object')&&cm.stage.includes('passed=rc==0 and not timed and not interrupted and failure is None and not warning'));
 ok("strict flags resource constants unchanged",current.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&current.includes("CAP=8*1024**3\nBUDGET=1200")&&cb.native_limits===ob.native_limits&&cb.child_limits===ob.child_limits);
 ok("single new-object production and three stages per target",cm.execute.includes('for index,target in enumerate(self.scope["targets"],1):')&&cm.execute.includes('compiled=self.stage(index,"compile",target)')&&cm.execute.includes('self.stage(index,"replay",target)')&&cm.execute.includes('audited=self.stage(index,"audit",target)')&&cm.execute.includes('len(self.receipts)==9 and len(self.accepted)==3'));
 ok("current controls remain mandatory and distinct",cb.load_scope.includes('scope["status"]=="FROZEN"')&&cb.preflight.includes('len(reviewers)==len(set(reviewers))==2')&&cb.bind_control_review.includes('review["reviewed_commit"]==scope["source_commit"]'));
 for(const r of L.restoration_programs){const leaf=leaves[r.path],role=Object.values(CB.roles).find(x=>x.path===pre+r.path);ok("literal restoration/validator identity "+r.path,leaf&&leaf.sha===r.git_blob&&leaf.size===r.bytes&&role&&role.git_blob===r.git_blob&&role.bytes===r.bytes);}
 ok("workflow and source adapter and complete types inherited literally",["workflow","source_review_contract","full_type_inventory","project_closure","complete_provider_union"].every(role=>eq(C.roles[role],CB.roles[role])));
 const md=D.cache_manifest_delta;
 ok("cache old450 plus2 current ordinary records",old.entries.length===450&&now.entries.length===452&&exact(old.entries,now.entries.slice(0,450))&&exact(now.entries.slice(450),md.appended_entries));
 ok("cache old89 plus2 actual original commit records",Object.keys(old.original_api_commits).length===89&&Object.keys(now.original_api_commits).length===91&&Object.entries(old.original_api_commits).every(([k,v])=>exact(v,now.original_api_commits[k]))&&eq(Object.keys(now.original_api_commits).filter(k=>!old.original_api_commits[k]).sort(),Object.keys(md.appended_original_api_records).sort()));
 ok("opaque44 and saved-log identities remain literal",now.entries.filter(x=>x.content_kind==="opaque_binary").length===44&&md.appended_entries.every(x=>x.content_kind==="utf8"&&!/\/(?:logs|original-log|original-logs)\//i.test(x.original_path))&&old.entries.filter(x=>/\.log$|(?:^|\/)ORIGINAL_LOG\.txt$/i.test(x.original_path)).every(x=>now.entries.some(y=>exact(x,y))));
 try{
  const f=JSON.parse(applyJson(B["baseline:GIT_ORIGIN_CACHE_MANIFEST.json"],md.metadata_frames,md.metadata_key_orders));f.entries.push(...clone(md.appended_entries));Object.assign(f.original_api_commits,clone(md.appended_original_api_records));
  const rev=clone(now);rev.entries=rev.entries.slice(0,450);for(const k of Object.keys(md.appended_original_api_records))delete rev.original_api_commits[k];
  ok("whole cache metadata recipe and inverse",JSON.stringify(f,null,2)+"\n"===B["literal:GIT_ORIGIN_CACHE_MANIFEST.json"]&&applyJson(JSON.stringify(rev,null,2)+"\n",md.metadata_frames,md.metadata_key_orders,true)===B["baseline:GIT_ORIGIN_CACHE_MANIFEST.json"]);
 }catch(e){ok("whole cache metadata recipe and inverse",false,String(e));}
 const cacheLeaves=tree.tree.filter(x=>x.type==="blob"&&x.path.startsWith("origin-cache/")),addressKeys=new Set;
 ok("actual452 cache leaves exactly",cacheLeaves.length===452&&now.entries.every(e=>{const p=e.cache_path.slice(pre.length),v=leaves[p];addressKeys.add(e.original_commit+":"+e.original_path);return e.cache_path===pre+"origin-cache/"+e.original_commit+"/"+e.original_path&&v&&v.sha===e.expected.git_blob_sha1&&v.size===e.expected.bytes&&v.mode===e.expected.mode&&v.type===e.expected.type;})&&addressKeys.size===452);
 const binding=j("after:ORIGIN_CACHE_BINDING.json");
 ok("actual DATA snapshot and cache subtree bound",binding.snapshot_commit===m("data_meta").sha&&binding.snapshot_tree===m("data_meta").tree.sha&&binding.snapshot_cache_tree===leaves["origin-cache"].sha&&pin(B["literal:GIT_ORIGIN_CACHE_MANIFEST.json"],binding.manifest_origin));
 ok("two new original paths authenticate whole source/report",md.appended_entries.length===2&&md.appended_entries.every(e=>{const source=e.original_commit===S.targets[0].source_origin_commit,text=B[source?"source_origin":"genuine_origin"],dir=m(source?"source_origin_directory":"genuine_origin_directory"),meta=m("origin_meta:"+e.original_commit),leaf=dir.find(x=>x.path===e.original_path);return meta.sha===e.original_commit&&meta.tree.sha===e.original_root_tree&&leaf&&leaf.sha===e.expected.git_blob_sha1&&leaf.size===e.expected.bytes&&H(text).bytes===e.expected.bytes&&H(text).sha256===e.expected.sha256&&H(text).git_blob===e.expected.git_blob_sha1;}));
 const reader=B["after:git_origin_cache.py"],oldReader=B["before:git_origin_cache.py"];
 ok("reader sole countline change and all code literal",oldReader.replace("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 450, 89, 44","ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 452, 91, 44")===reader);
 ok("derived manifest prefix guard retains slash boundary",reader.includes('str(relative(origin["path"])).startswith(CACHE_PREFIX.rsplit("/", 1)[0] + "/")')&&reader.includes('CACHE_PREFIX = "'+pre+'origin-cache"'));
 const accepted=[pre+"GIT_ORIGIN_CACHE_MANIFEST.json",pre+"child/metadata.json"],rejected=[pre.slice(0,-1),pre.slice(0,-1)+"-other/file",pre.replace("next-three-one-six-return-cut","next-two-history")+"GIT_ORIGIN_CACHE_MANIFEST.json"];
 ok("proper-prefix boundary examples",accepted.every(x=>x.startsWith(pre))&&rejected.every(x=>!x.startsWith(pre)));
 ok("cache has no historical fetch fallback",reader.includes('require((commit, path) in self.entries, "Unmapped historical read address")')&&reader.includes('"historical_git_fetches": 0')&&!/https?:\/\//.test(reader));

 const schemas=j("after:SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"),reviewBindings=j("after:SOURCE_REVIEW_BINDINGS.json");
 ok("source review adapter literal strict status gate",B["literal:source_review_contract.py"].includes('reviewed["status"] == "SOURCE_API_PASS_NATIVE_PENDING"')&&B["literal:source_review_contract.py"].includes('values and all(value == expected_commit for value in values)')&&B["literal:source_review_contract.py"].includes('type(reviewed["explicit_imported_types"]) is int'));
 for(let ix=0;ix<S.targets.length;ix++){
  const t=S.targets[ix],stem=t.source_path.slice(pre.length),audit=t.audit_path.slice(pre.length),review=t.original_source_review.local_file,body=B["target:"+stem],auditBody=B["target:"+audit],g=j("target:"+review),inv=T.modules[ix],pub={},exp={};
  const pm=[...body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],am=[...auditBody.matchAll(/^example\b/gm)];
  for(const x of pm)pub[t.module+"."+x[1]]=body.slice(x.index+x[0].length,body.indexOf(":=",x.index+x[0].length));
  for(let k=0;k<am.length;k++)exp[t.endpoints[k]]=auditBody.slice(am[k].index+am[k][0].length,auditBody.indexOf(":=",am[k].index+am[k][0].length));
  ok("current whole source/audit/review pins "+t.module,pin(body,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob})&&pin(auditBody,{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob})&&pin(B["target:"+review],t.original_source_review));
  ok("current source review exact native-pending status "+t.module,g.schema===schemas.per_module[t.module]&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.native_acceptance===false&&g.checks_failed===0&&g.blockers.length===0&&g.reviewed_commit===t.review_snapshot_commit&&g.reviewed_commit===schemas.reviewed_snapshot_commit_per_module[t.module]);
  ok("all declared origin aliases exact "+t.module,["source","audit"].every(role=>{const aliases=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"];const vals=aliases.filter(k=>k in g).map(k=>g[k]);if("commit"in g[role])vals.push(g[role].commit);const blobs=["git_blob","git_blob_sha1"].filter(k=>k in g[role]).map(k=>g[role][k]);return vals.length>0&&vals.every(v=>v===t[role+"_origin_commit"])&&blobs.length>0&&blobs.every(v=>v===t[role+"_git_blob"])&&g[role].path===t[role+"_origin_path"]&&g[role].bytes===t[role+"_bytes"]&&g[role].sha256===t[role+"_sha256"];}));
  ok("complete current raw public/imported maps "+t.module,pm.length===t.endpoints.length&&am.length===t.endpoints.length&&eq(Object.keys(pub),t.endpoints)&&eq(pub,g.raw_public_types)&&eq(exp,g.raw_expanded_types)&&eq(pub,inv.raw_public_types)&&eq(exp,inv.raw_expanded_types));
  const trim=x=>Object.fromEntries(Object.entries(x).map(([k,v])=>[k,v.trim()]));
  ok("complete current trimmed maps "+t.module,eq(trim(pub),trim(exp))&&eq(trim(pub),g.full_public_types)&&eq(trim(exp),g.full_expanded_types)&&eq(g.full_public_types,inv.full_public_types)&&eq(g.full_expanded_types,inv.full_expanded_types));
  const args=x=>Object.fromEntries(Object.entries(x).map(([k,v])=>[k,typeof v==="string"?v.split(/\s+/):v]));
  ok("numeric imported counts and all callers "+t.module,Number.isInteger(g.explicit_imported_types)&&g.explicit_imported_types===t.endpoints.length&&eq(g.explicit_argument_counts,t.explicit_argument_counts)&&eq(args(g.argument_order),t.argument_order)&&eq(t.explicit_argument_counts,inv.explicit_argument_counts)&&eq(t.argument_order,inv.argument_order));
  const prints=x=>[...x.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1].includes(".")?m[1]:t.module+"."+m[1]);
  ok("compile and audit all exact diagnostics "+t.module,eq(prints(body),t.endpoints)&&eq(prints(auditBody),t.endpoints));
  const imports=[...body.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
  ok("direct imports closed in old122 or preceding targets "+t.module,eq(imports,t.imports)&&imports.every(x=>U.order.includes(x)||S.targets.slice(0,ix).some(a=>a.module===x)));
  ok("review binding retained exact authority "+t.module,reviewBindings.targets[ix].source_origin_commit===t.source_origin_commit&&reviewBindings.targets[ix].audit_origin_commit===t.audit_origin_commit&&eq(reviewBindings.targets[ix].original_source_review,t.original_source_review));
 }
 const rg=j("genuine_origin");
 ok("Task16 current report corrected exact2c3 authority",S.targets[0].original_source_review.commit==="2c3e9b5241fd875de0f0cbeb634ddc25ef1b3866"&&S.targets[0].source_origin_commit==="31142d47cb053264f0baf435107dcfe16ec932f3"&&S.targets[0].audit_origin_commit==="c5de7bedfc04f42525c383222aef38fa60c7c1ad"&&B.genuine_origin===B["after:source-reviews/OneSixHighThirdIncomingBound/COMBINED_REVIEW.json"]&&B.source_origin===B["after:sources/OneSixHighThirdIncomingBound.lean.txt"]&&B.audit_origin===B["target:sources/ImportedAudit1.lean.txt"]);
 ok("Task16 repair and adapter mathematics kept distinct",rg.original_mathematical_review&&rg.original_print_adapter_review&&Array.isArray(rg.reviewer_documentary_corrections)&&rg.reviewer_documentary_corrections.length>0&&rg.native_acceptance===false);
 ok("all seven type rows preserved in inventory",T.new_module_count===3&&T.new_endpoint_count===7&&T.modules.reduce((n,t)=>n+t.endpoints.length,0)===7&&eq(T.modules.map(x=>x.module),S.targets.map(x=>x.module)));
 ok("old122 order and provider membership unchanged",eq(P.old_modules.map(t=>t.module),U.order)&&P.new_modules.length===3&&eq(P.new_modules.map(t=>t.module),S.targets.map(t=>t.module))&&S.targets.every(t=>!U.order.includes(t.module))&&P.native_reexecution_of_old===0);
 const workflow=B["literal:research-serotine95-next-history.yml.txt"];
 ok("workflow strict caps and readonly permissions retained",workflow.includes("contents: read")&&workflow.includes("actions: read")&&workflow.includes("ulimit -v 8388608")&&workflow.includes("ulimit -t 1200")&&workflow.includes("taskset -c")&&workflow.includes("timeout --signal=TERM --kill-after=10s 1200")&&!workflow.includes("contents: write"));
 ok("author evidence kept separate",j("supplement:retry-task16/AUTHOR_CHECKS.json").checks_failed===0&&j("bound:binding/BINDING_CHECKS.json").checks_failed===0);
 ok("review itself has no original/native/ref action",Object.entries(I.boundary).filter(([k,v])=>typeof v==="number").every(([k,v])=>v===0)&&I.boundary.ordinary_utf8_only===true);
 ok("actual author child preserves bound source",m("author_meta").parents.length===1&&m("author_meta").parents[0].sha===I.binding_commit&&m("author_delta").files.every(x=>x.filename.startsWith(pre+"retry-task16/")&&x.filename!==(pre+"retry-task16/PARENT_NORMALIZATION.json")));
 ok("actual author final receipt-only child",m("author_final_meta").sha===I.author_final&&m("author_final_meta").tree.sha===I.author_final_tree&&eq(m("author_final_meta").parents.map(x=>x.sha),[m("author_meta").sha])&&m("author_final_delta").files.length===1&&m("author_final_delta").files[0].filename===pre+"retry-task16/PUBLICATION_READBACK.json"&&m("author_final_delta").files[0].status==="added"&&m("author_final_delta").files[0].sha===H(B.author_receipt).git_blob);
 return {schema:"p196-r134-task16-retry-current-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,reviewed_commit:I.reviewed_commit,binding_commit:I.binding_commit,ordinary_reference_count:Object.keys(I.references).length,ordinary_reference_bytes:Object.values(I.references).reduce((n,r)=>n+r.bytes,0),metadata_snapshot_count:Object.keys(I.metadata).length,frame_counts:{pairs:19,json:210,text:10},native_acceptance:false};
}
