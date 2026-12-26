function preparePhase39(i,u){
 const j=x=>JSON.stringify(x,null,2)+"\n",ident=s=>({git_blob:u.gitBlob(s),...u.hash(s)}),checks=[],ledger=[];
 const check=(name,condition,detail=null)=>{checks.push({name,pass:!!condition,...(detail===null?{}:{detail})});if(!condition)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pincheck=(name,r)=>{const p=ident(r.body);check(name+":git",p.git_blob===r.pin.git_blob);check(name+":sha",p.sha256===r.pin.sha256);check(name+":bytes",p.bytes===r.pin.bytes);};
 const edited=(name,body,groups)=>{const original=body,rows=[];for(const g of groups){const count=body.split(g.old).length-1;check(name+":forward:"+g.label,count===g.count,{observed:count,expected:g.count});body=body.split(g.old).join(g.fresh);rows.push({...g});}let inverse=body;for(const g of rows.slice().reverse()){const count=inverse.split(g.fresh).length-1;check(name+":inverse:"+g.label,count===g.count,{observed:count,expected:g.count});inverse=inverse.split(g.fresh).join(g.old);}check(name+":full_inverse",inverse===original);ledger.push({name,template:ident(original),result:ident(body),groups:rows});return body;};
 const group=(label,old,fresh,count=1)=>({label,old,fresh,count});
 const c=i.config,sp=JSON.parse(i.source_packet.body),cl=JSON.parse(i.closure.body),old=JSON.parse(i.accepted.manifest.body),peer=JSON.parse(i.source_peer.body),payload={};
 for(const [n,r] of Object.entries(i.accepted))pincheck("accepted:"+n,r);
 for(const [n,r] of Object.entries(i.templates))pincheck("template:"+n,r);
 pincheck("source_packet",i.source_packet);pincheck("source_peer",i.source_peer);pincheck("closure",i.closure);pincheck("agents",i.agents);
 check("source_peer_source",peer.source.git_blob===sp.source.git_blob&&peer.source.sha256===sp.source.sha256);
 check("source_peer_pending_canonical",peer.canonical_acceptance_claimed===false);
 check("base_commit",i.base_commit.sha===c.base_commit&&i.base_commit.tree.sha===c.base_tree);
 check("closure84",Object.keys(cl.modules).length===84&&cl.topological_order.length===84);
 const source=sp.source.body;check("new_source_pin",eq(ident(source),{git_blob:sp.source.git_blob,sha256:sp.source.sha256,bytes:sp.source.bytes}));
 const module=sp.source.module;check("source_import",source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.N228ClosingPrefix85.Phase61Triples");
 check("two_audits",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>"N228ClosingPrefix85."+x[1]),sp.endpoint_audits));
 check("one_original_final",sp.original_final_endpoints.length===1&&sp.endpoint_audits.includes(sp.original_final_endpoints[0]));
 const mods={},seen=new Set();
 for(const dep of i.dependencies){pincheck("dependency:"+dep.module,dep);const accepted=old.source_modules[dep.module];check("accepted_dependency:"+dep.module,accepted&&accepted.git_blob===dep.pin.git_blob&&accepted.sha256===dep.pin.sha256&&accepted.bytes===dep.pin.bytes);const imports=[...dep.body.matchAll(/^import\s+([^\r\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));check("imports:"+dep.module,eq(imports.slice().sort(),dep.row.imports.slice().sort()));mods[dep.module]={...accepted,present_in_current_main:undefined,baseline_present:true,accepted_authority:"Main133",accepted_authority_commit:c.base_commit};}
 for(const name of cl.topological_order){check("topological:"+name,Object.hasOwn(mods,name)&&mods[name].imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));seen.add(name);}
 check("complete_dependency_order",seen.size===84);
 mods[module]={module,path:sp.source.path,...ident(source),imports:sp.direct_imports,baseline_present:false,accepted_authority:null,status:"SOURCE_REVIEWED_CANONICAL_PENDING"};
 const project={id:c.project,title:"Original First228 phase192 exclusion of the prefix15,13,0",scope:"The actual tableFrame39 cannot output15,13,0. The same exclusion holds at Q((76*k.val+192)%228) for every independent k:Fin3 under original First228, with arbitrary finite tail. There is no leading85 premise, fixed width, existence claim, whole-prefix family exclusion or P196 resolution.",modules:[module],roots:[module],endpoints:sp.endpoint_audits,endpoint_modules:Object.fromEntries(sp.endpoint_audits.map(x=>[x,module]))};
 const regbody=j({[c.project]:project});payload[sp.source.path]=source;payload[c.registry]=regbody;
 const cp=c.control_path,oldcp="research/checkpoints/d64b-accepted85-86-main-20261223";
 const org=edited("organization.py",i.templates.main_organization.body,[
  group("artifact_directory","d64b-main-accepted85-86",c.slug),
  group("catalog_write_before_check","commands=[\n    ['python3','tools/research_catalog.py','--check'],","commands=[\n    ['python3','tools/research_catalog.py','--write'],\n    ['python3','tools/research_catalog.py','--check'],")
 ]);
 const runner=edited("run_canonical.py",i.templates.main_canonical.body,[
  group("artifact_directory","d64b-main-accepted85-86",c.slug),
  group("required_fresh_before_compiler","assert isinstance(json.loads(before_bytes),dict)\n","assert isinstance(json.loads(before_bytes),dict)\nassert all(module not in json.loads(before_bytes) for module in M['required_fresh_modules']),'A new module already has a replay-ledger entry; abort before Lean.'\n")
 ]);
 const collector=edited("collect.py",i.templates.main_collector.body,[
  group("artifact_directory","d64b-main-accepted85-86",c.slug),
  group("build_count","r['phases']['build']['selected_module_count']==40","r['phases']['build']['selected_module_count']==1"),
  group("replay_count","replay['module_count']==40","replay['module_count']==1"),
  group("partition_count","replay['requested_replay_count']+replay['accepted_unchanged_count']==40","replay['requested_replay_count']+replay['accepted_unchanged_count']==1"),
  group("endpoint_count","==122","==2"),
  group("fresh_partition","    assert len(fresh)==replay['requested_replay_count']\n","    assert len(fresh)==replay['requested_replay_count']\n    assert fresh==set(m['required_fresh_modules']) and not unchanged\n    assert replay['requested_replay_count']==1 and replay['accepted_unchanged_count']==0\n"),
  group("required_final","    assert set(r['endpoint_audits'])=={x['project'] for x in m['registries'].values()}\n","    assert set(r['endpoint_audits'])=={x['project'] for x in m['registries'].values()}\n    assert set(m['required_original_final_endpoints'])<=set().union(*(set(a['observed_axioms']) for a in r['endpoint_audits'].values()))\n"),
  group("full_report_stdout","if os.environ.get('CANONICAL_OUTCOME')=='success' and identity['status']!='VERIFIED_CHANGED_ONLY':raise SystemExit(1)\n","if report.is_file():\n    print('D64B_CANONICAL_REPORT_BEGIN',flush=True)\n    print(report.read_text(),end='',flush=True)\n    print('D64B_CANONICAL_REPORT_END',flush=True)\n    print('D64B_CANONICAL_REPORT_SHA256='+sha(report),flush=True)\nif os.environ.get('CANONICAL_OUTCOME')=='success' and identity['status']!='VERIFIED_CHANGED_ONLY':raise SystemExit(1)\n")
 ]);
 const workflow=edited("workflow",i.templates.main_workflow.body,[
  group("workflow_name","name: D64b accepted Phase55 and Frozen25 main integration","name: D64b original Phase39 no prefix15130"),
  group("branch","research/d64b-main-accepted85-86-20261223",c.branch),
  group("package",oldcp,cp,6),
  group("workflow_path",".github/workflows/research-d64b-main-accepted85-86.yml",c.workflow),
  group("slug","d64b-main-accepted85-86",c.slug,5),
  group("accepted_cache_fallback","            "+c.slug+"-${{ hashFiles('lean/lean-toolchain') }}-\n","            "+c.slug+"-${{ hashFiles('lean/lean-toolchain') }}-\n            d64b-main-accepted85-86-${{ hashFiles('lean/lean-toolchain') }}-\n"),
  group("artifact_name","D64b_Main_Accepted85_86_${{ github.run_id }}","D64b_Phase39_No15130_${{ github.run_id }}")
 ]);
 payload[c.workflow]=workflow;payload[cp+"/ci/organization.py"]=org;payload[cp+"/ci/run_canonical.py"]=runner;payload[cp+"/ci/collect.py"]=collector;
 for(const [role,r] of Object.entries(i.accepted))payload[cp+"/accepted_main133/"+role+".json"]=r.body;
 payload[cp+"/dependency_closure.json"]=i.closure.body;payload[cp+"/source_preparation.json"]=i.source_packet.body;payload[cp+"/independent_source_review.json"]=i.source_peer.body;
 const components={schema:"p196-phase39-accepted-component-binding-v1",status:"ALL84_DEPENDENCIES_ACCEPTED_NEW_SOURCE_PENDING",source_commit:c.base_commit,source_tree:c.base_tree,accepted_roles:Object.fromEntries(Object.entries(i.accepted).map(([role,r])=>[role,{path:cp+"/accepted_main133/"+role+".json",...r.pin}])),dependency_closure:{path:cp+"/dependency_closure.json",...i.closure.pin},dependency_modules:cl.topological_order,new_source:{module,path:sp.source.path,...ident(source)},source_peer:{path:cp+"/independent_source_review.json",...i.source_peer.pin},required_fresh_modules:[module],canonical_acceptance_claimed:false,original_queries:0};
 payload[cp+"/accepted_components.json"]=j(components);
 payload[cp+"/README.md"]="# Phase39 exclusion canonical gate\n\nThis isolated temporary CI branch builds one new symbolic Lean source against 84 exact accepted Main133 dependencies. The requested scope is one fresh official replay, two endpoint audits, and the original First228 phase192 endpoint for every independent lap. Source/API review is complete; canonical verification and artifact acceptance remain required.\n\nThe unchanged Lean4.19.0 verifier runs once in changed mode against the exact accepted parent. The inherited Main133 resource limits and serial build/replay settings remain unchanged. All repository metadata gates run on the actual checkout, including catalog generation. Generated catalog changes remain runner-local until a separately reconciled main publication.\n\nThe original source, accepted role chain, source review, exact dependency closure, and reversible control specialization are retained. No finite predicate, original search, model, or source theorem is evaluated during this metadata preparation. P196 remains unresolved.\n";
 for(const [n,r] of Object.entries(i.templates))payload[cp+"/history/accepted_templates/"+n+(n==="main_workflow"?".yml":n==="registry"?".json":".py")]=r.body;
 const efiles={};for(const [path,body] of Object.entries(payload)){if(path.startsWith(cp+"/")&&!path.startsWith(cp+"/ci/"))efiles[path.slice(cp.length+1)]=ident(body);}
 const baselineWorkflows={};for(const r of i.workflows){pincheck("workflow:"+r.path,r);check("workflow_tree:"+r.path,r.tree_entry.sha===r.pin.git_blob);baselineWorkflows[r.path]=r.pin;}
 const manifest={...old,schema:"p196-phase39-no15130-verification-inputs-v1",status:"SOURCE_REVIEWED_CANONICAL_PENDING",baseline_commit:c.base_commit,baseline_tree:c.base_tree,expected_parents:[c.base_commit],temporary_branch:c.branch,source_modules:mods,topological_order:[...cl.topological_order,module],selected_modules:[module],required_fresh_modules:[module],baseline_module_count:84,registered_modules_in_added_fragments:1,endpoint_count:2,required_original_final_endpoints:sp.original_final_endpoints,registries:{[c.registry]:{...project,project:c.project,...ident(regbody)}},baseline_workflows:baselineWorkflows,control_files:{"ci/organization.py":ident(org),"ci/run_canonical.py":ident(runner),"ci/collect.py":ident(collector)},workflow:{path:c.workflow,...ident(workflow)},evidence_files:efiles,required_maintenance_commands:[["python3","tools/research_catalog.py","--write"],...old.required_maintenance_commands],replay_partition:"Required exactly one fresh official replay and zero reused selected modules; pre-verifier ledger must lack the new module. No accepted dependency is selected for replay.",canonical_acceptance_claimed:false,main_publication_claimed:false,original_queries:0,standalone_predicate_evaluations:0};
 const mb=j(manifest);payload[cp+"/ci/verification_inputs.json"]=mb;
 const pf=edited("preflight.py",i.templates.main_preflight.body,[
  group("manifest_digest",old===null?"":i.accepted.manifest.pin.sha256,ident(mb).sha256),
  group("artifact_directory","d64b-main-accepted85-86",c.slug),
  group("scope_counts","assert len(m['source_modules'])==133 and len(selected)==40\nassert len(m['registries'])==8 and m['endpoint_count']==122","assert len(m['source_modules'])==85 and len(selected)==1\nassert len(m['registries'])==1 and m['endpoint_count']==2\nassert selected==set(m['required_fresh_modules']) and m['baseline_module_count']==84\nassert m['required_original_final_endpoints']==['N228ClosingPrefix85.first228_phase192_no_prefix15130']"),
  group("registered_count","len(registered)==58","len(registered)==1"),
  group("endpoint_count","len(endpoints)==len(set(endpoints))==122","len(endpoints)==len(set(endpoints))==2"),
  group("attempt_one","assert os.environ['GITHUB_EVENT_NAME']=='push'\n","assert os.environ['GITHUB_EVENT_NAME']=='push'\nassert os.environ['GITHUB_RUN_ATTEMPT']=='1','This gate is authorized only for attempt one.'\n")
 ]);
 payload[cp+"/ci/preflight.py"]=pf;
 check("scope_85",Object.keys(manifest.source_modules).length===85);check("frozen_selected",eq(manifest.selected_modules,[module]));check("verifier_unchanged",eq(manifest.tools,old.tools));check("limits_unchanged",eq(manifest.resource_limits,old.resource_limits));check("toolchain_unchanged",manifest.toolchain===old.toolchain);
 check("only_new_lean",Object.keys(payload).filter(x=>x.endsWith(".lean")).length===1);
 check("no_protected_mutation",Object.keys(payload).every(x=>x===sp.source.path||x===c.registry||x===c.workflow||x.startsWith(cp+"/")));
 const transformation={schema:"p196-phase39-reversible-control-specialization-v1",status:"PASS_STATIC_INVERSES_ONLY",templates:Object.fromEntries(Object.entries(i.templates).map(([n,r])=>[n,r.pin])),groups:ledger,generated_catalog_policy:"Generated by the unchanged canonical catalog tool in the runner; no generated file is edited manually.",compiler_invocations:0,original_queries:0,python_ast_parse:false,physical_materialization:"PENDING_EXECUTOR_RECOVERY"};
 payload[cp+"/ci/control_transformations.json"]=j(transformation);
 return {payload,manifest,components,transformation,checks,counts:{closure:85,baseline:84,selected:1,required_fresh:1,expected_reuse:0,endpoint_audits:2,original_finals:1,payload_paths:Object.keys(payload).length},physical_root:c.physical_root,status:"STATIC_METADATA_PREPARED_CANDIDATE_ABSENT"};
}