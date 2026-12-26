"use strict";
// Pure DATA: no source execution, network, filesystem, or subprocess operation.
function verifyAliasSourceReview(I,H) {
 const checks=[],C=(name,ok)=>checks.push({name,passed:!!ok}),eq=(a,b)=>H.canon(a)===H.canon(b);
 const f=I.files,J=p=>JSON.parse(f[p]),cfg=I.candidate,fp=s=>H.fingerprint(s);
 function pin(id,s,w){const p=fp(s);for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(w[k]!==undefined)C(id+"."+k,p[k]===w[k]);return p;}
 function imports(s){return [...s.matchAll(/^import[ \t]+([^\r\n]+)/gm)].flatMap(x=>x[1].split("--")[0].trim().split(/[ \t]+/));}
 function decls(s){const a=[...s.matchAll(/^(?:private[ \t]+)?(?:theorem|lemma|def|abbrev|structure|inductive)[ \t]+(\S+)/gm)];return a.map((x,i)=>{const b=s.slice(x.index,a[i+1]?.index??s.length),k=b.indexOf(":=");return{name:x[1],body:b,header:k<0?b:b.slice(0,k)};});}
 function sourceType(s,e){const n="theorem "+e.split(".").pop(),a=s.indexOf(n),b=s.indexOf(":=",a+n.length);if(a<0||b<0)throw Error("No full theorem type");return s.slice(a+n.length,b).trimEnd();}
 function literalType(s){const a=s.indexOf("\nexample\n"),b=s.indexOf(":=",a+8);if(a<0||b<0)throw Error("No literal audit");return s.slice(a+8,b).trimEnd();}
 function telescope(s){let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]===":"&&d===0)return{text:s.slice(0,i).trimEnd(),conclusion:s.slice(i+1)};}throw Error("No telescope");}
 function binders(s){let d=0,a=-1;const out=[];for(let i=0;i<s.length;i++){if(s[i]==="("){if(!d)a=i;d++;}else if(s[i]===")"){d--;if(!d)out.push(s.slice(a+1,i).split(":")[0].trim());}}return out;}
 function leaves(x,p=""){return x!==null&&typeof x==="object"?Object.keys(x).sort().flatMap(k=>leaves(x[k],p+"/"+k)):[[p,x]];}
 C("candidate.commit",cfg.commit==="06c137f97eb7fcbb8ae73628387175cebbdaa088"&&I.actual_commit.sha===cfg.commit&&I.actual_commit.tree.sha===cfg.tree);
 C("candidate.sole_early_parent",eq(I.actual_commit.parents.map(p=>p.sha),[cfg.parent]));
 C("candidate.actual_failure_ancestor",I.early_commit.sha===cfg.parent&&eq(I.early_commit.parents.map(p=>p.sha),[cfg.failure]));
 C("tree.untruncated",I.actual_tree.truncated===false&&I.actual_tree.sha===cfg.packet);
 const raw=I.actual_tree.tree.filter(r=>r.type==="blob"),by=Object.fromEntries(raw.map(r=>[r.path,r])),paths=Object.keys(f).sort(),rows=[];
 C("tree.90_exact_paths",raw.length===90&&paths.length===90&&new Set(raw.map(r=>r.path)).size===90&&eq(paths,raw.map(r=>r.path).sort()));
 const coverage=Object.fromEntries(I.coverage.map(r=>[r.path,r]));
 for(const p of paths){const r=by[p],q=fp(f[p]);rows.push({path:p,...q});C("body."+p+".regular_safe",r?.mode==="100644"&&!p.split("/").some(x=>["..",".",""].includes(x)));C("body."+p+".Git",q.git_blob_sha1===r?.sha);C("body."+p+".bytes",q.bytes===r?.size);pin("coverage."+p,f[p],coverage[p]||{});C("coverage."+p+".complete",!!coverage[p]&&["COMPLETE_LOCAL_READ_MATCHED_CURRENT_RAW_GIT_ROW","EXACT_PREVIOUS_COMPLETE_BODY_REUSE","FRESH_COMPLETE_SAVED_GIT_READ"].includes(coverage[p].kind));}
 const tree=H.buildGitTree(rows,H);C("tree.reconstructed",tree.sha===cfg.packet);for(const r of I.actual_tree.tree.filter(x=>x.type==="tree"))C("tree.child."+r.path,tree.trees.find(t=>t.path===r.path)?.sha===r.sha);
 for(const p of ["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]){const m=J(p),ex=p==="SOURCE_MANIFEST.json"?[p]:m.excluded;C(p+".complete",eq(m.rows.map(r=>r.path).sort(),paths.filter(p=>!ex.includes(p))));for(const r of m.rows)pin(p+"."+r.path,f[r.path],r);}
 for(const r of J("DATA_INPUT_BINDINGS.json").files)pin("author.input."+r.path,f[r.path],r);
 C("author_readback.candidate",I.author_readback.candidate.commit===cfg.commit);C("author_readback.all_rows",eq([...I.author_readback.actual_git_rows].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0),rows));
 for(const [n,cmp,count,base] of [["current",I.compare_current,71,cfg.parent],["early",I.compare_early,20,cfg.failure]]){C("comparison."+n+".complete",cmp.base_commit===base&&cmp.total_commits===1&&cmp.behind_by===0&&cmp.files.length===count&&count<300);C("comparison."+n+".only_packet",cmp.files.every(x=>x.path.startsWith(cfg.root+"/")));}
 C("comparison.70adds1metadata",I.compare_current.files.filter(r=>r.status==="added").length===70&&eq(I.compare_current.files.filter(r=>r.status!=="added").map(r=>[r.path,r.status]),[[cfg.root+"/ROOT_SCOPE.json","modified"]]));
 C("comparison.early20adds",I.compare_early.files.every(r=>r.status==="added"));C("comparison.author_exact",eq(I.compare_current.files,I.author_readback.exact_delta_from_early)&&eq(I.compare_early.files,I.author_readback.early_failure_child_delta));

 const pr=J("PRIOR_PACKET_BINDING.json"),prior=J("prior/INDEPENDENT_SOURCE_REVIEW.json"),ts=J("TARGETS.json"),pt=J("PUBLIC_TYPES.json"),delta=J("SOURCE_DELTA.json");
 C("prior.actual_genuine_receipt",I.prior_main_authority.exact&&I.prior_main_authority.ref===pr.review.commit&&I.prior_main_authority.sha===fp(f[pr.review.file]).git_blob_sha1);
 pin("prior.main",f[pr.review.file],pr.review);pin("prior.manifest",f[pr.manifest.file],pr.manifest);
 C("prior.status_candidate",prior.schema===1&&prior.status==="PASS_UNCOMPILED"&&prior.candidate.commit===pr.source_candidate.commit);
 C("prior.176_tree",pr.complete_rows.length===176&&H.buildGitTree(pr.complete_rows,H).sha===pr.source_candidate.packet_tree);
 C("prior.historical_only",pr.review.historical===true&&pr.review.current_approval===false);
 const oldRows=Object.fromEntries(pr.complete_rows.map(r=>[r.path,r]));
 for(const p of ["EXACT_SOURCE_CLOSURE.json","INPUT_BINDINGS.json","PUBLIC_TYPES.json","TARGETS.json"])pin("prior.full_body."+p,f["prior/"+p],oldRows[p]);
 C("scope.four_modules_and_endpoints",ts.length===4&&new Set(ts.map(t=>t.module)).size===4&&new Set(ts.map(t=>t.endpoint)).size===4);
 C("delta.two_28_byte_insertions",delta.groups.length===2&&delta.total_added_bytes===56);
 const details=[];
 for(const t of ts){
  const s=f[t.source.file],old=f[t.original_source.file],audit=f[t.audit.file],g=delta.groups.find(x=>x.name===t.name),ty=pt.targets.find(x=>x.name===t.name),prev=JSON.parse(I.prior_reviews[t.name]),pd=prior.targets.find(x=>x.name===t.name);
  pin(t.name+".source",s,t.source);pin(t.name+".original",old,t.original_source);pin(t.name+".audit",audit,t.audit);pin(t.name+".prior_receipt",I.prior_reviews[t.name],pd);pin(t.name+".prior_source",old,prev.source);pin(t.name+".prior_audit",audit,prev.audit);
  C(t.name+".prior_candidate",prev.candidate.commit===prior.candidate.commit&&prev.status==="PASS_UNCOMPILED");
  const ds=decls(s),os=decls(old);C(t.name+".declaration_names",eq(ds.map(x=>x.name),os.map(x=>x.name)));C(t.name+".count",ds.length===prev.source_repair.declaration_count);
  for(let i=0;i<ds.length;i++){C(t.name+".header."+ds[i].name,ds[i].header===os[i]?.header);if(!g||ds[i].name!=="future_prefix")C(t.name+".unchanged_declaration."+ds[i].name,ds[i].body===os[i]?.body);}
  if(g){C(t.name+".unique_forward",old.split(g.old).length===2);C(t.name+".unique_inverse",s.split(g.new).length===2);C(t.name+".whole_forward",old.replace(g.old,g.new)===s);C(t.name+".whole_inverse",s.replace(g.new,g.old)===old);C(t.name+".one_line_only",g.new.replace("    change T B N 9 = _ at h\n","")===g.old&&fp(s).bytes-fp(old).bytes===28);C(t.name+".only_future_prefix",ds.filter((x,i)=>x.body!==os[i]?.body).map(x=>x.name).join(",")==="future_prefix");}
  else C(t.name+".entire_source_unchanged",s===old);
  C(t.name+".imports",eq(imports(s),imports(old))&&eq(imports(s),t.source_imports));
  C(t.name+".options_namespace",eq(s.split("\n").filter(x=>/^(set_option |open |namespace )/.test(x)),old.split("\n").filter(x=>/^(set_option |open |namespace )/.test(x))));
  const st=sourceType(s,t.endpoint),lt=literalType(audit),tel=telescope(st),bs=binders(tel.text),arrows=tel.conclusion.trimStart().split("→").slice(0,5).map(x=>x.replace(/\s+/g," ").trim());
  C(t.name+".full_source_type",st===ty.complete_source_type&&st===prev.complete_source_type);
  C(t.name+".full_literal_type",lt===ty.complete_literal_audit_type&&lt===prev.complete_literal_audit_type);
  C(t.name+".initialLF",st.startsWith("\n")&&lt.startsWith("\n"));
  C(t.name+".telescope",tel.text===ty.public_telescope&&tel.text===prev.public_telescope&&tel.text===pt.targets[0].public_telescope);
  C(t.name+".17_binders14_premises",bs.length===17&&bs.filter(x=>!["t","d","L"].includes(x)).length===14&&eq(bs,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
  C(t.name+".five_implications",eq(arrows,["columnSum d L 4 = 9","columnSum d L 5 = 8","columnSum d L 7 = 4","columnSum d L 8 = 9","columnSum d L 9 = 18"]));
  const n="theorem "+t.endpoint.split(".").pop(),suffix=s.slice(s.indexOf(n));C(t.name+".full_public_suffix",suffix===old.slice(old.indexOf(n)));
  C(t.name+".full_audit_endpoint",audit.includes("exact "+t.endpoint+"\n")&&audit.includes("#print axioms "+t.endpoint));
  C(t.name+".no_new_trust_escape",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  C(t.name+".uncompiled",t.current_source_review===null&&t.native_acceptance===null);
  details.push({name:t.name,declarations:ds.length,source_type:fp(st),literal_type:fp(lt),telescope:fp(tel.text),public_suffix:fp(suffix),changed_declarations:ds.filter((d,i)=>d.body!==os[i]?.body).map(d=>d.name)});
 }
 const zero=ts[0],thirteen=ts[1],zd=decls(f[zero.source.file]),td=decls(f[thirteen.source.file]);
 for(const n of ["future_prefix","ng_step","row_bit"])C("copy."+n,zd.find(d=>d.name===n)?.body.trimEnd()===td.find(d=>d.name===n)?.body.trimEnd());
 const api=J("API_BINDINGS.json");pin("api.accepted_T",f[api.accepted_definition.file],api.accepted_definition);
 C("api.definitional_T",f[api.accepted_definition.file].includes("def T (U : Nat → Nat) (L : Nat) : Nat → Nat :=\n  nextColumns U L"));
 C("api.no_new_import_theorem",api.only_new_tactic==="change T B N 9 = _ at h"&&api.unchanged_apis===true);

 const cl=J("EXACT_SOURCE_CLOSURE.json"),oldCl=J("prior/EXACT_SOURCE_CLOSURE.json"),ib=J("INPUT_BINDINGS.json"),oldIB=J("prior/INPUT_BINDINGS.json"),reuse=J("ACCEPTED_SOURCE_REUSE.json").rows;
 C("closure.48accepted4pending52nodes",cl.accepted_inputs===48&&cl.nodes===52&&Object.keys(cl.graph).length===52&&ts.every(t=>!ib.accepted_records.some(x=>x.module===t.module)));
 C("closure.graph_exact",eq(cl.graph,oldCl.graph)&&eq(cl.edges,oldCl.edges));
 C("closure.module_set",eq(Object.keys(cl.graph).sort(),[...Object.keys(cl.accepted_source_bindings),...ts.map(t=>t.module)].sort()));
 const edges=[];
 for(const [m,deps] of Object.entries(cl.graph)){const t=ts.find(t=>t.module===m),b=cl.accepted_source_bindings[m],s=f[t?t.source.file:b.file];C("closure.imports."+m,eq(imports(s),deps));for(const to of imports(s)){const kind=to.startsWith("P196.")?"project":"standard";edges.push({from:m,to,kind});C("closure.provider."+m+"->"+to,kind==="standard"?to==="Std":Object.hasOwn(cl.graph,to));}}
 C("closure.88project5standard",edges.filter(e=>e.kind==="project").length===88&&edges.filter(e=>e.kind==="standard").length===5&&eq(edges,cl.edges));
 C("accepted.48_exact_records",ib.accepted_records.length===48&&eq(ib.accepted_records,oldIB.accepted_records));
 for(let i=0;i<ib.accepted_records.length;i++){const x=ib.accepted_records[i],o=oldIB.accepted_records[i],a=reuse.find(r=>r.module===x.module);C("accepted."+i+".whole_record",eq(x,o));C("accepted."+i+".null_mode_leaves",eq(leaves(x).filter(([k,v])=>v===null||/mode$/.test(k)),leaves(o).filter(([k,v])=>v===null||/mode$/.test(k))));pin("accepted."+i+".full_source",f[a.path],a);C("accepted."+i+".source_provider_sha",fp(f[a.path]).sha256===x.source.sha256);}
 C("accepted.exact_provider_map",eq(ib.accepted_provider_maps,oldIB.accepted_provider_maps));C("accepted.restore_only",ib.old_source_compilations===0&&ib.old_replays===0&&ib.child_provider_requests===0);
 C("reuse48.unique_modules",reuse.length===48&&new Set(reuse.map(x=>x.module)).size===48);
 for(const a of reuse){const b=cl.accepted_source_bindings[a.module],o=oldCl.accepted_source_bindings[a.module];C("reuse."+a.module+".old_descriptor",eq(a.original_binding,o));C("reuse."+a.module+".original_provider",eq(b.original_binding,o.original_binding));for(const k of ["bytes","sha256","git_blob_sha1","mode"])C("reuse."+a.module+"."+k,b[k]===o[k]&&a[k]===o[k]);}
 pin("Seven.admission",f[cl.current_seven_admission.file],cl.current_seven_admission);const seven=JSON.parse(f[cl.current_seven_admission.file]);C("Seven.accepted_prefix",seven.accepted_modules===1&&seven.accepted_endpoints===1&&cl.current_seven_admission.commit==="8d7ee726bbca1c4dd3ae6cddbdaac75e507106f7");
 const failure=J("original_failure/ROOT_ORIGINAL_FAILURE.json"),run=J("original_failure/run.json"),log=f["original_failure/compile.log"],fb=J("CURRENT_FAILURE_BINDING.json");
 pin("failure.whole_authority",f[fb.current_copy],fb);C("failure.actual_commit",I.failure_authority.exact&&I.failure_authority.ref===cfg.failure&&I.failure_authority.sha===fb.git_blob_sha1);
 C("failure.run_job_head",fb.actual_run===52013354734&&fb.actual_job===160820633841&&fb.actual_head==="7261e928086e9134b7f68ca1412bbea743b64c4b"&&run.source_commit===fb.actual_head);
 C("failure.single_Zero_stage",run.stages.length===1&&run.stages[0].returncode===1&&run.stages[0].module===zero.module&&run.targets.length===0&&failure.new_accepted_modules===0);
 C("failure.three_later_unattempted",eq(failure.unattempted_targets,ts.slice(1).map(t=>t.module)));
 C("failure.sole_error_at689",log.split("error:").length===2&&log.includes(".lean:689:4: error: omega")&&log.includes("d := ↑(T B N 9)"));
 C("failure.old_source_line",f[zero.original_source.file].split("\n")[688].trim()==="omega");
 C("failure.log_pin",fp(log).sha256===failure.actual_stage.log_sha256);
 C("failure.postguards48_5151",failure.actual_stage.postcheck.status==="passed"&&failure.actual_stage.postcheck.accepted_import_count===48&&failure.actual_stage.postcheck.runtime.actual_entries===5151);
 C("failure.no_new_objects",eq(failure.actual_stage.postcheck.new_object_hashes,{}));
 C("failure.no_repeat_or_old_proof",run.native_launch_attempts===1&&run.native_processes_started===1&&run.old_source_compilations===0&&run.old_replays===0);
 for(const t of ts)for(const b of failure.whole_source_audit_bindings.filter(x=>x.module===t.module))pin("failure.original."+t.name+"."+b.kind,f[b.kind==="source"?t.original_source.file:t.audit.file],b);
 C("author.533_exact",I.author_report.check_count===533&&I.author_report.failed===0&&eq(I.author_report,J("AUTHOR_DATA_CHECKS.json")));
 const failed=checks.filter(x=>!x.passed);
 return{schema:1,status:failed.length?"FAIL":"PASS_DATA_ONLY_UNCOMPILED",check_count:checks.length,failed:failed.length,checks,source_details:details,qualification:"Independent DATA and static source review only. No Lean, project controller/helper, model, original endpoint or ref execution."};
}
