(function(X,I,G,parse,derive){
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=k=>JSON.parse(X[k]);
 for(const [role,pin] of Object.entries(I.inputs)){const p=G.textPin(X[role]);for(const k of ["git_blob","sha256","bytes"])check("complete input "+role+" "+k,p[k]===pin[k]);}
 const c=J("config"),t=J("terminal"),guard=J("producerGuard"),outer=J("producerOuter"),ns=J("namespace"),api=J("API"),inv=J("inverse"),contract=J("contract");
 const p=X.publisher,w=X.workflow,bp=X.baselinePublisher,bw=X.baselineWorkflow,plan=J("editPlan").groups;
 const generated=derive({publisher:bp,workflow:bw},plan,G,parse);
 for(const role of ["publisher","workflow"])check("exact generator "+role,generated[role]===X[role]);
 check("exact generated inverse",eq(generated.inverse,inv));check("exact generated API",eq(generated.api,api));
 check("all derivation checks pass",generated.checks.every(x=>x.pass));check("saved derivation result exact",eq(generated.checks,J("derivationChecks").checks));
 check("nine publisher groups",inv.groups.filter(x=>x.target==="publisher").length===9);check("five workflow groups",inv.groups.filter(x=>x.target==="workflow").length===5);
 const states={publisher:bp,workflow:bw};
 for(const e of inv.groups){check("inverse baseline stage "+e.label,G.textPin(states[e.target]).git_blob===e.before.git_blob);check("selected occurrence count "+e.label,e.spans.length===e.count);let s=states[e.target];for(const at of [...e.spans].reverse()){check("selected original span "+e.label+" "+at.before_start_utf16,s.slice(at.before_start_utf16,at.before_start_utf16+e.from.length)===e.from);s=s.slice(0,at.before_start_utf16)+e.to+s.slice(at.before_start_utf16+e.from.length);}check("inverse forward stage "+e.label,G.textPin(s).git_blob===e.after.git_blob);states[e.target]=s;}
 check("all inverse publisher edits exhaust source",states.publisher===p);check("all inverse workflow edits exhaust source",states.workflow===w);
 const b=parse(bp,G),n=parse(p,G),defs=a=>[...a.top_level,...a.nested].filter(d=>d.kind==="def").sort((a,b)=>a.definition_start_utf16-b.definition_start_utf16),bd=defs(b),nd=defs(n);
 check("eleven full declarations",bd.length===11&&nd.length===11);
 for(let i=0;i<bd.length;i++){const q=nd[i],z=bd[i];check("function name "+z.name,q.name===z.name);check("complete header "+z.name,q.header===z.header);check("header offset exact "+z.name,p.slice(q.header_start_utf16,q.header_end_utf16)===q.header);check("definition offset exact "+z.name,p.slice(q.definition_start_utf16,q.definition_end_utf16)===q.definition);if(z.name!=="main")check("whole non-main body "+z.name,q.definition===z.definition);}
 check("redirect class whole body",b.top_level.find(x=>x.kind==="class").definition===n.top_level.find(x=>x.kind==="class").definition);
 const oldAPI=J("baselineApi").current;check("baseline API complete 11",oldAPI.length===11);for(let i=0;i<bd.length;i++){check("baseline supplied header "+bd[i].name,oldAPI[i].header===bd[i].header);check("baseline supplied body "+bd[i].name,oldAPI[i].definition===bd[i].definition);}
 const loop=s=>s.slice(s.indexOf("        for aid in sorted(EXPECTED):"),s.indexOf("        flush()\n        STATE.update(status="));
 check("whole archive loop byte identity",loop(p)===loop(bp));check("archive loop exact4545",G.textPin(loop(p)).bytes===4545);check("API archive bytes exact",api.archive_loop.body===loop(p)&&eq(api.archive_loop.pin,G.textPin(loop(p))));
 check("fixed ROOT182",c.fixed_parent.commit==="e47d88f5d54af1cebb101148ddd052138a93bbd0"&&c.fixed_parent.tree==="50af96afaf7a81324d27cd7938ac732e2ae2d241");
 for(const [key,value] of Object.entries({head:"e5151a17f421238aab93e39c2b565b3806787cd2",run:52382359445,job:162025851266,attempt:1,conclusion:"failure"}))check("fixed producer "+key,c.producer[key]===value);
 check("exact producer head and branch",t.run.head_sha===c.producer.head&&t.run.head_branch===c.producer.branch);
 check("exact producer path",t.run.path===c.producer.workflow_path);check("producer attempt1",t.run.run_attempt===1);
 check("producer terminal failure",t.run.status==="completed"&&t.run.conclusion==="failure");
 check("sole observed original job",t.jobs.jobs.length===1&&t.jobs.jobs[0].id===c.producer.job&&t.jobs.jobs[0].run_id===c.producer.run);
 check("observed job failed",t.jobs.jobs[0].status==="completed"&&t.jobs.jobs[0].conclusion==="failure");
 check("producer tree exact",t.run.head_commit.tree_id===c.producer.tree&&ns.actual_producer_commit.tree.sha===c.producer.tree);
 for(const a of c.selected_archives){const r=t.artifacts.artifacts.find(x=>x.id===a.id),g=guard.originals.find(x=>x.id===a.id);check("selected original exists "+a.id,!!r&&!!g);if(!r||!g)continue;for(const [key,value] of Object.entries({name:a.name,size_in_bytes:a.bytes,digest:"sha256:"+a.sha256,expired:false}))check("original metadata "+a.id+" "+key,r[key]===value);check("original producer run "+a.id,r.workflow_run.id===c.producer.run);check("original producer head "+a.id,r.workflow_run.head_sha===c.producer.head);check("guard selected identity "+a.id,g.name===a.name&&g.bytes===a.bytes&&g.sha256===a.sha256&&g.state==="UNREQUESTED_ROOT_EXCLUSIVE");check("publisher fixed artifact tuple "+a.id,p.includes(a.id+": ("+a.bytes+', "'+a.sha256+'", "'+a.label+'")'));}
 check("exact two artifact identities",c.selected_archives.length===2&&t.artifacts.artifacts.length===2);
 check("receipt first natural order",eq(c.original_acquisition_order,[18086304534,18087857612])&&c.original_acquisition_order[0]<c.original_acquisition_order[1]);
 check("unchanged sorted loop header",p.includes("        for aid in sorted(EXPECTED):\n"));
 check("ownlog permanently consumed",guard.ownlog.state==="CONSUMED_FOREVER_DO_NOT_REQUEST_AGAIN"&&c.producer.ownlog==="CONSUMED_FOREVER_DO_NOT_REQUEST");
 check("terminal earlier ownlog label qualified",t.ownlog_state==="UNREQUESTED_ROOT_EXCLUSIVE"&&guard.permanent===true);
 const expectedString='FAILED_OR_INCOMPLETE_PRESERVED_AS_AVAILABLE';
 check("actual receipt failure schema",X.producerWorkflow.includes(expectedString)&&c.producer_receipt.failed_status===expectedString);
 check("actual receipt path exact",X.producerWorkflow.includes("path: "+c.producer_receipt.runner_path));
 check("receipt member remains original name",c.producer_receipt.original_member==="ACTUAL_UPLOAD.json");
 for(const name of ["GATE_OUTCOME","PACKAGE_OUTCOME","ARCHIVE_OUTCOME","ACTUAL_ARTIFACT_ID","ACTUAL_ARTIFACT_DIGEST","original622_recompiled","original622_replayed"])check("producer receipt field "+name,X.producerWorkflow.includes(name));
 check("producer wrapper-plan digest exact",X.producerWorkflow.includes(G.textPin(X.producerOuter).sha256));
 check("producer target exact",outer.scope.target_order.length===1&&outer.scope.target_order[0]===c.source_context.target);
 check("producer source exact",eq(outer.scope.mathematical_sources[0],c.source_context.source));
 check("collector grants no source proof",c.source_context.actual_native_admission===null&&contract.diagnostic_qualification.source_or_object_acceptance===false);
 check("producer only105 on625",outer.scope.accepted_input_pairs===625&&outer.scope.accepted_dependency_count===105);
 check("source status distinct from collector",c.source_context.source_number===1&&c.source_context.preparation_number===2&&c.source_context.native_number===1);
 check("exact producer failure assertions",p.includes('assert original["status"] == "completed" and original["conclusion"] == "failure"')&&p.includes('assert jobs["jobs"][0]["conclusion"] == "failure"'));
 for(const value of [c.branch,c.workflow_path,c.producer.branch,c.producer.workflow_path,c.producer.head,c.output_prefix])check("publisher selected string "+value,p.includes('"'+value+'"'));
 check("workflow current branch push",w.includes("branches: ["+c.branch+"]"));
 check("workflow current branch guard",w.includes("'refs/heads/"+c.branch+"'"));
 check("workflow path",w.includes("      - "+c.workflow_path));
 check("workflow publisher path",w.includes("p=pathlib.Path('"+c.publisher_path+"')"));
 check("workflow exact new bytes",w.includes("p.stat().st_size == "+G.textPin(p).bytes));
 check("workflow exact new SHA256",w.includes("== '"+G.textPin(p).sha256+"'"));
 for(const literal of ['assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert os.environ["GITHUB_EVENT_NAME"] == "push"','assert os.environ["GITHUB_JOB"] == "preserve"','assert prior["total_count"] == len(prior["workflow_runs"]) == 1','assert prior["workflow_runs"][0]["id"] == STATE["publisher_run"]','assert path in ("/git/blobs", "/git/trees")','assert path.startswith(("/actions/", "/git/commits/"))','assert a["digest"] == "sha256:" + digest','assert len(data) == size and sha(data) == digest','"metadata_only": True','"proof_calls": 0, "intake_calls": 0, "source_helper_calls": 0','"commit_writes": 0, "ref_writes": 0','FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY','TOKEN = None'])check("unchanged publisher guard "+literal,p.includes(literal)&&bp.includes(literal));
 for(const literal of ['PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2','resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','signal.setitimer(signal.ITIMER_REAL, 1200)','assert 0 < len(infos) <= 10000','assert sum(i.file_size for i in infos) <= MAX_EXPANDED','assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER','assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1'])check("unchanged resource/path guard "+literal,p.includes(literal)&&bp.includes(literal));
 check("raw archive preserved before zip inspection",p.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<p.indexOf("with zipfile.ZipFile(io.BytesIO(data))"));
 check("directory preserved before guards",p.indexOf('STATE.setdefault("archive_directories", []).append(directory); save()')<p.indexOf("assert 0 < len(infos) <= 10000"));
 check("full loop failure custody unchanged",p.slice(p.indexOf("    except BaseException as error:"))===bp.slice(bp.indexOf("    except BaseException as error:")));
 for(const literal of ["timeout-minutes: 30","timeout-minutes: 22","1260s python3","--kill-after=30s","retention-days: 90","persist-credentials: false","PYTHONOPTIMIZE: '0'","cancel-in-progress: false","assert r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0"])check("workflow resource/failure guard "+literal,w.includes(literal)&&bw.includes(literal));
 for(const node of ns.nodes){check("namespace node complete "+node.requested_sha,node.response.truncated===false);check("namespace node hash "+node.requested_sha,G.treeHash(node.response.tree)===node.requested_sha);}
 for(const absent of ns.checks){const n=ns.nodes.find(x=>x.requested_sha===absent.parent_tree);check("namespace physical absence "+absent.role,n&&!n.response.tree.some(e=>e.path===absent.name));}
 check("first ref absent",ns.branch_ref_observation.isError===true&&JSON.stringify(ns.branch_ref_observation).includes("404"));
 check("sole parent exact",ns.actual_parent_commit.sha===c.fixed_parent.commit&&ns.actual_parent_commit.tree.sha===c.fixed_parent.tree);
 check("selected generic consumer count",contract.function_contract.headers===11&&contract.function_contract.identical_complete_non_main_bodies===10);
 check("no production limit adaptation",contract.resource_limits.unchanged===true&&c.resource_limits_changed===false);
 check("no poststage",inv.poststage===null);
 return{schema:"p196.e8.q13-native01-collector.static-checks.v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,runtime_python_executed:false,compiler_checker_calls:0,original_or_log_requests:0,ref_mutations:0};
})