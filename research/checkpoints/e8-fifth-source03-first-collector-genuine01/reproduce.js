function independentFifthCollector(I,T,G){
 const checks=[],stable=x=>JSON.stringify((function s(v){if(Array.isArray(v))return v.map(s);return v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,s(v[k])])):v;})(x)),eq=(a,b)=>stable(a)===stable(b),c=(id,ok,detail=null)=>{checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id);},J=k=>JSON.parse(T[k]);
 for(const [role,p]of Object.entries(I.roles)){const got=G.textPin(T[role]);for(const k of ["git_blob","sha256","bytes"])c("full input "+role+" "+k,got[k]===p[k]);}
 const cfg=J("config"),api=J("API"),d=J("derivation"),h=J("handoff"),scope=J("scope"),contract=J("contract"),p=T.publisher,w=T.workflow,op=T.baseline_publisher,ow=T.baseline_workflow;
 c("fixed candidate ROOT156",eq(h.candidate,{commit:"531c429cb74f234b6eb36e4cbc6282043979cffd",tree:"2512483da7238eaf2d70bf447c5d9be3466a55ba",sole_parent:"305127fee2bb6e8898adea6613ccf5f642ab27e0",parent_tree:"963b281bdb72733f4ba944b3a4d24286557e22ce"}));
 c("fixed producer config",cfg.producer.head==="a94b0e0fce0eaa87ccceae745608bd14afb892e9"&&cfg.producer.run===52232495812&&cfg.producer.job===161523277590&&cfg.producer.attempt===1&&cfg.producer.conclusion==="success");
 c("shared producer scope",eq(cfg.producer,h.producer)&&eq(cfg.producer,contract.producer)&&eq(cfg.producer,scope.producer)&&eq(cfg.producer,api.source_input.producer));
 for(const [role,old,current]of [["publisher",op,p],["workflow",ow,w]]){const u=d[role];c(role+" baseline pin",eq(G.textPin(old),u.baseline));c(role+" current pin",eq(G.textPin(current),u.current));let text=old;for(const[i,g]of u.groups.entries()){c(role+" group input "+i,eq(G.textPin(text),g.input));c(role+" exact count "+i,text.split(g.before).length-1===g.occurrences);text=text.split(g.before).join(g.after);c(role+" group output "+i,eq(G.textPin(text),g.output));}c(role+" whole forward",text===current);for(const[i,g]of [...u.groups].reverse().entries()){c(role+" reverse count "+i,text.split(g.after).length-1===g.occurrences);text=text.split(g.after).join(g.before);c(role+" reverse group "+i,eq(G.textPin(text),g.input));}c(role+" whole inverse",text===old);}
 c("fixed derivative groups",d.publisher.groups.length===9&&d.publisher.groups.reduce((a,g)=>a+g.occurrences,0)===12&&d.workflow.groups.length===4&&d.workflow.groups.reduce((a,g)=>a+g.occurrences,0)===13);
 c("computed intermediate pins not external objects",d.intermediate_identities_are_computed_only===true);
 function defs(s){const lines=s.split("\n"),offset=[];let n=0;for(const line of lines){offset.push(n);n+=line.length+1;}const out=[];for(let i=0;i<lines.length;i++){const m=/^( *)def ([A-Za-z_]\w*)\(.*\):$/.exec(lines[i]);if(!m)continue;let j=i+1;while(j<lines.length&&(lines[j].trim()===""||/^ */.exec(lines[j])[0].length>m[1].length))j++;const start=offset[i],end=j<lines.length?offset[j]:s.length;out.push({name:m[2],qualified_name:m[2]==="redirect_request"?"NoRedirect.redirect_request":["flush","add"].includes(m[2])?"main."+m[2]:m[2],start,end,header:lines[i],body:s.slice(start,end)});}return out;}
 const before=defs(op),after=defs(p);c("all11 callable selectors",before.length===11&&after.length===11&&api.declarations.length===11);let unchanged=0;
 for(let i=0;i<after.length;i++){const a=after[i],b=before[i],row=api.declarations[i];c("selector "+a.qualified_name,row.name===a.qualified_name&&a.qualified_name===b.qualified_name);for(const[version,span,source]of [["before",b,op],["after",a,p]]){const q=row[version];c(version+" complete function "+a.qualified_name,q.body===span.body&&q.body_start_utf16===span.start&&q.body_end_utf16===span.end);c(version+" header "+a.qualified_name,q.header===span.header&&q.header_start_utf16===span.start&&q.header_end_utf16===span.start+span.header.length&&source[q.header_end_utf16]==="\n");c(version+" body identity "+a.qualified_name,eq(G.textPin(q.body),q.pin));c(version+" header containment "+a.qualified_name,q.body_start_utf16<=q.header_start_utf16&&q.header_end_utf16<q.body_end_utf16&&!q.header.includes("\n"));}const same=a.body===b.body;c("body classification "+a.qualified_name,row.complete_body_unchanged===same&&same===(a.name!=="main"));c("signature unchanged "+a.qualified_name,a.header===b.header&&row.header_unchanged===true);if(same)unchanged++;}
 c("10 whole function bodies unchanged",unchanged===10&&api.unchanged_complete_bodies===10);
 const lo="            data = download(aid)\n",hi="        flush()\n        STATE.update(status=",loop=s=>s.slice(s.indexOf(lo),s.indexOf(hi,s.indexOf(lo)));c("complete archive body unchanged",loop(p)===loop(op)&&loop(p)===api.complete_archive_loop.current.text&&loop(op)===api.complete_archive_loop.baseline.text);c("archive body identities",eq(G.textPin(loop(p)),api.complete_archive_loop.current.pin)&&eq(G.textPin(loop(op)),api.complete_archive_loop.baseline.pin));
 const actual=[...p.matchAll(/^    (\d+): \((\d+), "([0-9a-f]{64})", "([^"]+)"\),$/gm)].map(m=>({id:+m[1],bytes:+m[2],sha256:m[3],label:m[4]}));
 const expected=[{id:18024193834,bytes:483,sha256:"1a95b5218dc3490be79804c7c858409c081c07eb11eb33d8c7761e5f3667d90e",label:"original_upload_receipt"},{id:18025835669,bytes:8078781,sha256:"667a14a761a5e4b7451dc2f63c76eb53cc99171a9740211c8441a39245fc11e8",label:"original_output"}];
 c("exact bounded two-artifact table",eq(actual,expected)&&eq(actual,cfg.originals)&&eq(actual,contract.originals)&&eq(actual,h.selected_originals));
 c("explicit receipt first",p.split("for aid in (18024193834, 18025835669):").length===2&&!p.includes("sorted(EXPECTED)")&&eq(cfg.download_order,[18024193834,18025835669])&&eq(api.one_shot_artifact_order,cfg.download_order));
 const term=J("producer_terminal"),run=term.run,jobs=term.jobs.jobs,bt=J("baseline_terminal"),ba=J("baseline_actual_admission");
 c("producer terminal run",run.id===cfg.producer.run&&run.head_sha===cfg.producer.head&&run.head_branch===cfg.producer.branch&&run.path===cfg.producer.workflow&&run.status==="completed"&&run.conclusion==="success"&&run.run_attempt===1);
 c("producer terminal sole job",jobs.length===1&&jobs[0].id===cfg.producer.job&&jobs[0].run_id===run.id&&jobs[0].status==="completed"&&jobs[0].conclusion==="success");
 for(const a of actual){const t=term.artifacts.artifacts.find(x=>x.id===a.id);c("artifact metadata "+a.id,!!t&&!t.expired&&t.size_in_bytes===a.bytes&&t.digest==="sha256:"+a.sha256);c("artifact producer "+a.id,t.workflow_run.id===run.id&&t.workflow_run.head_sha===run.head_sha&&t.workflow_run.head_branch===run.head_branch);const name="e8-phase-nine-fifth-carry624-source-prepare03"+(a.label==="original_upload_receipt"?"-receipt":"")+"-52232495812-1";c("artifact exact name "+a.id,t.name===name);}
 c("successful executed baseline",bt.candidate.commit==="fbc4c9f8893472c953529bac35c01dd89a15230f"&&bt.run===52217030039&&bt.job===161473937542&&bt.attempt===1&&bt.status==="SUCCESS"&&ba.collector.head===bt.candidate.commit&&ba.collector.run===bt.run&&ba.collector.job===bt.job&&ba.collector.conclusion==="success");
 c("baseline completed publication steps",bt.jobs.jobs.length===1&&bt.jobs.jobs[0].steps.every(s=>s.status==="completed"&&s.conclusion==="success"));
 const literalGuards=[
 'assert os.environ["GITHUB_REPOSITORY"] == REPO','assert os.environ["GITHUB_REF_NAME"] == BRANCH','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"','assert os.environ["GITHUB_JOB"] == "preserve"','if not __debug__: raise RuntimeError("Python optimization is forbidden")','assert prior["total_count"] == len(prior["workflow_runs"]) == 1','assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]','assert current["head_sha"] == STATE["publisher_commit"]','assert current["head_branch"] == BRANCH and current["path"] == WORKFLOW','assert current["run_attempt"] == 1','assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1','assert original["status"] == "completed" and original["conclusion"] == "success"','assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB','assert jobs["jobs"][0]["conclusion"] == "success"','assert path in ("/git/blobs", "/git/trees")','assert path.startswith(("/actions/", "/git/commits/"))','data = r.read(8 * 1024**2 + 1)','assert p.scheme == "https" and p.hostname and not p.username and not p.password','assert a["id"] == aid and a["size_in_bytes"] == size and not a["expired"]','assert a["digest"] == "sha256:" + digest','assert a["workflow_run"]["id"] == ORIGINAL_RUN','assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD','assert len(data) == size and sha(data) == digest','assert response["sha"] == expected','assert path.startswith(PREFIX + "/") and path not in seen_paths','os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})','resource.setrlimit(resource.RLIMIT_CORE, (0, 0))','resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','signal.setitimer(signal.ITIMER_REAL, 1200)','PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2','assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED','assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER','assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts','assert rel.parts and rel.as_posix() == name.rstrip("/")','assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1','assert len(raw) == info.file_size','STATE.update(status="FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY"','STATE.update(status="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"'];
 for(const s of literalGuards)c("unchanged runtime guard "+s,p.includes(s)&&op.includes(s));
 c("no external execution or ref API",!/\b(subprocess|os\.system|exec\(|eval\()/.test(p)&&!p.includes("/git/refs")&&!p.includes('request("/git/commits",')&&!p.includes("/logs"));
 c("archive durability before expansion",loop(p).indexOf("            flush()")<loop(p).indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')&&loop(p).indexOf('"OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<loop(p).indexOf("with zipfile.ZipFile"));
 c("directory evidence before rejection",loop(p).indexOf('STATE.setdefault("archive_directories"')<loop(p).indexOf("assert 0 < len(infos) <= 10000"));
 const wfGuards=["actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02","timeout-minutes: 30","timeout-minutes: 22","timeout --signal=TERM --kill-after=30s 1260s python3","persist-credentials: false","PYTHONOPTIMIZE: '0'","cancel-in-progress: false","if-no-files-found: error","retention-days: 90","ast.parse(p.read_text(encoding='utf-8'))","assert p.is_file() and not p.is_symlink()","assert p.stat().st_size == 15240","test \"$PUBLISH_OUTCOME\" = success","test \"$RECEIPT_OUTCOME\" = success","assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0","assert r['output_tree']==r['current_tree']"];
 for(const s of wfGuards)c("unchanged workflow guard "+s,w.includes(s)&&ow.includes(s));
 c("workflow current digest",w.includes("assert hashlib.sha256(p.read_bytes()).hexdigest() == '"+G.textPin(p).sha256+"'"));
 const sparse=w.match(/sparse-checkout: \|\n([\s\S]*?)          sparse-checkout-cone-mode: false/);const paths=sparse[1].trim().split("\n").map(x=>x.trim().replace(/^\//,""));c("only publisher runtime checkout",eq(paths,[h.publisher_path])&&eq(paths,api.runtime_checkout_paths)&&eq(paths,contract.runtime_checkout_paths));
 c("fixed collector namespace",w.includes("branches: ["+cfg.branch+"]")&&w.includes("github.ref == 'refs/heads/"+cfg.branch+"'")&&p.includes('BRANCH = "'+cfg.branch+'"')&&p.includes('WORKFLOW = "'+cfg.workflow_path+'"'));
 c("exact output prefix",p.includes('PREFIX = "'+cfg.output_prefix+'"')&&cfg.output_prefix==="reports/research/EightPhaseNineFifthCarry624Source03/52232495812"&&api.output.prefix===cfg.output_prefix);
 c("resource limits exact",eq(cfg.limits,J("baseline_packet").resources)&&eq(cfg.limits,api.limits)&&eq(cfg.limits,contract.limits)&&d.resource_changes===0);
 const req=J("current_required104"),deps=J("source_dependencies"),old104=J("historical104"),map=J("accepted_map"),root=J("accepted_root");
 c("actual Carry624 authority",Object.keys(map).length===624&&root.status==="ACCEPTED_DISTINCT_CARRY_DERIVED_TAIL624_FROM_EXACT_ORIGINAL_OUTPUT"&&root.actual_input.pairs===624&&eq(root.actual_input.map,cfg.accepted_input.map)&&eq(req.input.map,cfg.accepted_input.map));
 c("exact104 membership",req.count===104&&Object.keys(req.records).length===104&&deps.accepted_record_count===104&&Object.keys(deps.complete_accepted_records).length===104&&old104.count===104);
 for(const[n,rec]of Object.entries(req.records)){c("complete current record "+n,eq(rec,deps.complete_accepted_records[n]));c("complete historical accepted record "+n,eq(rec,old104.records[n]));c("complete actual map record "+n,eq(rec,map[n]));}
 const order=deps.topological_accepted_order,pos=new Map(order.map((n,i)=>[n,i]));c("dependency order membership",order.length===104&&pos.size===104&&Object.keys(req.records).every(n=>pos.has(n)));
 for(const[n,rec]of Object.entries(req.records))for(const dep of rec.imports)if(dep.startsWith("P196."))c("accepted dependency before consumer "+dep+" -> "+n,pos.has(dep)&&pos.get(dep)<pos.get(n));
 c("no pending suppliers",deps.pending_provider_count===0&&deps.pending_provider_modules.length===0&&req.pending_same_cohort.length===0&&deps.input_map_union===false&&req.runtime_map_union===false);
 const sp=J("source_packet"),prep=J("producer_preparer_packet"),review=J("source_review"),src=T.prepared_source;
 c("current source exact",eq(G.textPin(src),cfg.prepared_source)&&eq(sp.source,cfg.prepared_source)&&prep.target_source.git_blob===cfg.prepared_source.git_blob&&review.source.git_blob===cfg.prepared_source.git_blob);
 c("one target two endpoints",cfg.target_order.length===1&&cfg.public_endpoints.length===2&&eq(cfg.target_order,prep.target_order)&&eq(cfg.public_endpoints,prep.public_endpoints)&&eq(cfg.public_endpoints,scope.public_endpoints));
 for(const t of sp.public_types)c("full public type source "+t.name,src.includes(t.header)&&eq(G.textPin(t.header),t.pin));
 c("source genuine reused without acceptance",review.status==="PASS_GENUINE_SOURCE_REPAIR_REVIEW_UNCOMPILED"&&scope.mathematical_review_reused===true&&scope.mathematical_reproof===false&&scope.compiled===false);
 for(const key of ["actual_source_commit","actual_source_tree","actual_source_bundle","actual_source_plan","actual_source_freeze","actual_source_admission","native_result"])c("future actual field null "+key,cfg[key]===null&&contract[key]===null&&h[key]===null);
 c("collector success is not source admission",contract.collector_success_is_not_source_or_kernel_acceptance===true);
 const manifest=J("manifest");c("full author manifest counts",manifest.full_payloads===38&&manifest.payloads.length===38&&manifest.full_bytes===2100788);
 for(const f of manifest.payloads)c("complete manifest member "+f.role,eq(G.textPin(T[f.role]),f.pin));
 return{schema:"p196.fifth-source03-collector.independent-controls.v1",status:"PASS",passed:checks.length,failed:0,checks,source_changes_requested:[],current_candidate:h.candidate,actual_source_admission:null,original_requests:0,compiler_calls:0,ref_writes:0};
}
function verifyFifthCollectorCanonical(h,whole,publication,bindings,fresh,G){
 const checks=[],c=(id,ok,detail=null)=>{checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id);},norm=a=>a.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),parentOf=p=>p.split("/").slice(0,-1).join("/");
 for(const[id,t]of Object.entries(fresh.trees))c("full fresh canonical "+id,t.sha===id&&!t.truncated&&G.treeHash(t.tree)===id);
 function overlay(label,w){const cm=fresh.commits[w.subject.sha],pm=fresh.commits[w.parent.sha],ns=w.changed_nodes,selected=w.added_files,nodes=new Map(ns.map(n=>[n.path,n])),expected=new Map();
 c(label+" commit tree",cm.sha===w.subject.sha&&cm.tree.sha===w.subject.tree.sha&&cm.tree.sha===w.predicted_tree);
 c(label+" fixed sole parent",cm.parents.length===1&&cm.parents[0].sha===pm.sha&&pm.tree.sha===w.parent.tree.sha);
 c(label+" unique additive paths",selected.length===w.additions&&new Set(selected.map(x=>x.path)).size===selected.length);
 for(const n of [...ns].sort((a,b)=>b.path.split("/").length-a.path.split("/").length||b.path.length-a.path.length)){const before=n.before?fresh.trees[n.before].tree:[],after=fresh.trees[n.after].tree,out=new Map(before.map(e=>[e.path,{path:e.path,mode:e.mode,type:e.type,sha:e.sha}]));
 c(label+" author complete current "+n.path,eq(norm(after),norm(w.complete_nodes[n.after].tree)));if(n.before)c(label+" author complete parent "+n.path,eq(norm(before),norm(w.complete_nodes[n.before].tree)));
 for(const f of selected.filter(f=>parentOf(f.path)===n.path)){const name=f.path.split("/").at(-1);c(label+" new regular file "+f.path,!out.has(name)&&f.type==="blob"&&f.mode==="100644");out.set(name,{path:name,type:f.type,mode:f.mode,sha:f.sha});}
 for(const child of ns.filter(x=>x.path!==""&&parentOf(x.path)===n.path)){const name=child.path.split("/").at(-1),old=out.get(name);c(label+" child original "+child.path,child.before?old?.sha===child.before&&old.type==="tree":!old);out.set(name,{path:name,type:"tree",mode:"040000",sha:expected.get(child.path)});}
 const entries=[...out.values()],sha=G.treeHash(entries);expected.set(n.path,sha);c(label+" independently complete overlay "+n.path,sha===n.after&&eq(norm(entries),norm(after)));
 for(const e of before){const q=n.path?n.path+"/"+e.path:e.path,child=nodes.get(q),a=after.find(x=>x.path===e.path);c(label+" preserve prior "+q,!!a&&a.mode===e.mode&&a.type===e.type&&a.sha===(child?expected.get(q):e.sha));}}
 c(label+" independently derived root",expected.get("")===cm.tree.sha);
 for(const f of selected){let id=cm.tree.sha,found=null;for(const part of f.path.split("/")){found=fresh.trees[id]?.tree.find(x=>x.path===part);if(!found)break;id=found.sha;}c(label+" final path "+f.path,!!found&&found.sha===f.sha&&found.type===f.type&&found.mode===f.mode);}
 c(label+" no undeclared replacement",w.overwrites===0&&w.deletions===0);
 return{commit:cm.sha,tree:cm.tree.sha,parent:pm.sha,additions:selected.length,changed_nodes:ns.length};}
 const current=overlay("candidate",whole),closure=overlay("author closure",publication);
 c("selected exact candidate",current.commit===h.candidate.commit&&current.tree===h.candidate.tree&&current.parent===h.candidate.sole_parent&&current.additions===34&&current.changed_nodes===11);
 c("selected exact closure",closure.commit===h.detached.commit&&closure.tree===h.detached.tree&&closure.parent===h.candidate.commit&&closure.additions===7&&closure.changed_nodes===5);
 const bc=fresh.commits[h.executed_baseline.commit];c("executed baseline tree",bc.tree.sha===h.executed_baseline.tree);
 const pc=fresh.commits[h.producer.head];c("producer known actual control commit",pc.sha===h.producer.head);
 for(const bind of bindings){c("source authority root "+bind.role,bind.root===(bind.role==="prepared_source_in_fixed_parent"?h.candidate.parent_tree:h.executed_baseline.tree));let id=bind.root,leaf;for(const part of bind.path.split("/")){leaf=fresh.trees[id]?.tree.find(x=>x.path===part);c("fresh deployed path "+bind.role+"/"+part,!!leaf);id=leaf.sha;}c("exact deployed leaf "+bind.role,leaf.mode==="100644"&&leaf.type==="blob"&&leaf.sha===bind.pin.git_blob);}
 c("one runtime checkout leaf",whole.runtime_checkout_paths.length===1&&whole.runtime_checkout_paths[0]===h.publisher_path);
 return{schema:"p196.fifth-source03-collector.independent-canonical.v1",status:"PASS",passed:checks.length,failed:0,checks,candidate:current,author_closure:closure,full_fresh_trees:Object.keys(fresh.trees).length,full_fresh_commits:Object.keys(fresh.commits).length,original_requests:0,compiler_calls:0,ref_writes:0};
}
function verifyFifthCollectorCustody(h,manifest,custody,readbacks,author,packet,whole,publication,T,G){
 const checks=[],c=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error(id);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=t=>G.textPin(t),files=[...whole.added_files,...publication.added_files],byPath=new Map(files.map(x=>[x.path,x]));
 c("all41 physical files unique",files.length===41&&byPath.size===41);
 c("all38 primary complete payloads",manifest.payloads.length===38&&manifest.full_payloads===38&&custody.full_payloads===38);
 let bytes=0;for(const f of manifest.payloads){const got=pin(T[f.role]);for(const k of ["git_blob","sha256","bytes"])c("full payload "+f.role+" "+k,got[k]===f.pin[k]);c("full physical payload "+f.role,byPath.get(f.path)?.sha===f.pin.git_blob);bytes+=got.bytes;}
 c("full byte total",bytes===2100788&&manifest.full_bytes===bytes&&custody.full_bytes===bytes);
 c("exact author custody subject",custody.candidate===h.candidate.commit&&custody.tree===h.candidate.tree&&custody.parent===h.candidate.sole_parent);
 c("exact manifest subject",manifest.candidate===h.candidate.commit&&manifest.tree===h.candidate.tree);
 for(const key of ["packet","author","whole","manifest","readbacks"])c("full custody pin "+key,eq(custody[key],pin(T[key])));
 c("handoff all41 paths",h.physical_additions.length===41);for(const f of h.physical_additions)c("handoff physical "+f.role,byPath.get(f.path)?.sha===f.pin.git_blob&&eq(pin(T[f.role]),f.pin));
 c("handoff exact selected packet",eq(h.packet,pin(T.packet)));
 c("custody no first ref",custody.first_ref===null&&h.first_ref===null);
 c("custody no actual source admission",custody.actual_source_admission===null&&custody.actual_source_freeze===null&&custody.native_result===null);
 c("root exclusive acquisition",h.root_is_exclusive_activation_original_and_admission_owner===true&&custody.root_exclusive_activation===true);
 c("no author operational action",Object.values(custody.actions).every(x=>x===0));
 c("author body full pin",eq(h.author,pin(T.author)));c("full manifest/handoff binding",eq(h.manifest,pin(T.manifest))&&eq(h.custody,pin(T.custody))&&eq(h.readbacks,pin(T.readbacks)));
 c("selected code remains exact",eq(h.publisher,pin(T.publisher))&&eq(h.workflow,pin(T.workflow)));
 return{schema:"p196.fifth-source03-collector.independent-full-custody.v1",status:"PASS",passed:checks.length,failed:0,checks,full_primary_payloads:38,full_primary_bytes:bytes,physical_files:41,original_requests:0,compiler_calls:0,ref_writes:0};
}
function verifyFifthCollectorMetadata(I,T,G) {
  const J=k=>JSON.parse(T[k]), packet=J("packet"), author=J("author"), manifest=J("manifest"), rb=J("readbacks");
  const checks=[]; const c=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=(a,b)=>["git_blob","sha256","bytes"].every(k=>a&&b&&a[k]===b[k]);
  const roleMap={publisher:"publisher",workflow_pin:"workflow",config:"config",API:"API",exact_derivation:"derivation",generator:"generator",verifier:"verifier",inputs:"static_inputs",checks:"static_checks",reproduction:"reproduction_run",contract:"contract",source_scope:"scope",producer_terminal:"producer_terminal",prepared_source:"prepared_source",prepared_source_genuine:"source_review",current_required104:"current_required104",source_dependencies:"source_dependencies",fresh_bindings:"fresh_bindings"};
  for(const [field,role] of Object.entries(roleMap)) c("packet full body "+field,pin(packet[field],G.textPin(T[role])));
  for(const f of packet.files)c("packet file full identity "+f.role,pin(f.pin,G.textPin(T[f.role])));
  c("packet unique file paths",new Set(packet.files.map(x=>x.path)).size===packet.files.length);
  c("packet declared primary byte total",packet.files.reduce((s,x)=>s+x.pin.bytes,0)===packet.all_primary_ordinary_bytes_before_packet);
  c("packet additions include packet",packet.files.length+1===packet.expected_additions&&packet.expected_additions===34);
  c("packet zero overwrite delete",packet.expected_overwrites===0&&packet.expected_deletions===0);
  c("packet fixed ROOT156",packet.fixed_parent.commit==="305127fee2bb6e8898adea6613ccf5f642ab27e0"&&packet.fixed_parent.tree==="963b281bdb72733f4ba944b3a4d24286557e22ce");
  c("packet exact transformation census",same(packet.transformations,{publisher_groups:9,publisher_occurrences:12,workflow_groups:4,workflow_occurrences:13,publisher_bytes_unchanged:15240,headers_unchanged:11,complete_bodies_unchanged:10,archive_loop_body_unchanged:true,producer_success_predicates_unchanged:true,resource_changes:0}));
  c("packet actual slots all null",["actual_source_commit","actual_source_tree","actual_source_bundle","actual_source_plan","actual_source_freeze","actual_source_admission","native_result","collector_genuine_review","first_activation"].every(k=>packet[k]===null));
  c("packet no source control edit",packet.source_controls_edited===false);
  c("packet actions all zero",Object.values(packet.actions).every(x=>x===0));
  c("author subject identity",author.candidate==="531c429cb74f234b6eb36e4cbc6282043979cffd"&&author.tree==="2512483da7238eaf2d70bf447c5d9be3466a55ba"&&author.sole_parent===packet.fixed_parent.commit&&author.parent_tree===packet.fixed_parent.tree);
  for(const field of ["packet","publisher","workflow","API","derivation"])c("author complete pin "+field,pin(author[field],G.textPin(T[field])));
  c("author exact baseline descriptor",same(author.actual_successful_baseline,packet.baseline));
  c("author exact producer descriptor",same(author.producer,packet.producer));
  c("author exact artifact descriptors",same(author.selected_originals,packet.selected_originals)&&same(author.download_order,packet.download_order));
  c("author exact static checks pin",pin(author.checks.static,G.textPin(T.static_checks)));
  c("author exact whole checks pin",pin(author.checks.whole,G.textPin(T.whole)));
  c("author exact reproduction pin",pin(author.checks.reproduction,G.textPin(T.reproduction_run)));
  c("author count arithmetic",author.checks.static_count===413&&author.checks.whole_count===1412&&author.checks.total===1825);
  c("author source scope counts",author.public_source_statements===2&&author.accepted_supplier_records===104);
  c("author findings all PASS",author.findings.length===author.findings_count&&author.findings_count===17&&author.findings.every(x=>x.result==="PASS"));
  c("author no requested changes",author.known_blockers.length===0&&author.source_changes_requested.length===0&&author.control_changes_requested.length===0);
  c("author actual slots null",["actual_source_freeze","actual_source_admission","native_result","first_ref"].every(k=>author[k]===null));
  c("author actions zero",Object.values(author.actions).every(x=>x===0));
  c("readback manifest counts",rb.count===manifest.full_payloads&&rb.count===38&&rb.bytes===manifest.full_bytes&&rb.bytes===2100788&&rb.payloads.length===38);
  c("readback uniqueness",new Set(rb.payloads.map(x=>x.path)).size===rb.payloads.length);
  c("readback every full flag",rb.status==="PASS"&&rb.all_full_bodies_verified===true&&rb.payloads.every(x=>x.full_ordinary_readback===true));
  for(const f of manifest.payloads) {
    const rr=rb.payloads.find(x=>x.path===f.path);
    c("readback exact member "+f.role,!!rr&&pin(rr.pin,f.pin)&&pin(rr.pin,G.textPin(T[f.role])));
  }
  const passed=checks.filter(x=>x.pass).length;
  return {schema:"p196.e8.fifth-source03-collector-independent-metadata-checks.v1",status:passed===checks.length?"PASS":"FAIL",passed,failed:checks.length-passed,checks,original_requests:0,opaque_reads:0,compiler_calls:0,ref_writes:0};
}


function reproduceFifthCollectorReview(I,T,publication,fresh,G){
  const h=JSON.parse(T.handoff),J=k=>JSON.parse(T[k]);
  const results={
    controls:independentFifthCollector(I,T,G),
    canonical:verifyFifthCollectorCanonical(h,J("whole"),publication,J("fresh_bindings").bindings,fresh,G),
    custody:verifyFifthCollectorCustody(h,J("manifest"),J("custody"),J("readbacks"),J("author"),J("packet"),J("whole"),publication,T,G),
    metadata:verifyFifthCollectorMetadata(I,T,G)
  };
  const expected={controls:944,canonical:1250,custody:212,metadata:119};
  for(const [k,result]of Object.entries(results))if(result.status!=="PASS"||result.failed!==0||result.passed!==expected[k])throw Error("Review reproduction mismatch "+k);
  return {status:"PASS",passed:2525,failed:0,results,original_requests:0,compiler_calls:0,runtime_calls:0,ref_writes:0};
}
