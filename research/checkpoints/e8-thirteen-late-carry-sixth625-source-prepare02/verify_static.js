(function VerifyQ13Preparation02(I,texts,H,G){
 const rows=[],add=(name,pass,evidence)=>rows.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})}),json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
 const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),memo=new Map();
 const pin=t=>{if(!memo.has(t))memo.set(t,G.textPin(t));return memo.get(t);};
 const T=r=>{const p=I.roles[r];if(!p||typeof texts[p.git_blob]!=="string")throw Error("Missing "+r);return texts[p.git_blob];},D=r=>JSON.parse(T(r));
 for(const[r,p]of Object.entries(I.roles)){const q=pin(T(r));for(const k of ["git_blob","sha256","bytes"])add("complete input "+r+":"+k,q[k]===p[k]);}
 const C=D("config"),API=D("control_API"),inverse=D("control_inverse"),runtime=D("runtime"),contract=D("contract"),repair=D("narrow_inverse"),peer=D("narrow_report"),root=D("narrow_root"),diagnosis=D("diagnosis"),terminal=D("baseline_terminal"),sourceAPI=D("source_api"),sourceRoot=D("source_root");
 const P=eval(T("derivation_helpers")),U=eval(T("extraction_helpers"))(H,G),B={};for(const k of ["driver","workflow","outer","proof_plan","static","descriptor","input_bindings","required105"])B[k]=T("baseline_"+k);
 const out=eval(T("generator"))(B,C,repair,P,H,G);
 for(const k of Object.keys(out.pins)){add("exact regenerated complete body "+k,out[k]===T("current_"+k));add("exact regenerated pin "+k,same(out.pins[k],I.roles["current_"+k]));}
 add("complete inverse reproduced",same(out.inverse,inverse));
 for(const role of ["driver","workflow"]){const v=inverse[role];add(role+" full forward",P.apply(B[role],v.groups)===T("current_"+role));add(role+" full reverse",P.apply(T("current_"+role),v.groups,true)===B[role]);let t=B[role];for(const [i,g]of v.groups.entries()){add(role+" group cardinality "+i,g.before_offsets.length===g.count&&g.after_offsets.length===g.count);for(const p of g.before_offsets)add(role+" exact before region "+i+":"+p,t.slice(p,p+g.before.length)===g.before);t=P.apply(t,[g]);for(const p of g.after_offsets)add(role+" exact after region "+i+":"+p,t.slice(p,p+g.after.length)===g.after);}add(role+" final positional output",t===T("current_"+role));}
 for(const d of inverse.json){function apply(v,reverse){v=clone(v);for(const g of reverse?[...d.groups].reverse():d.groups){let x=v;for(const k of g.path.slice(0,-1))x=x[k];const key=g.path.at(-1);add(d.name+" exact JSON "+(reverse?"reverse ":"forward ")+g.path.join("."),same(x[key],reverse?g.after:g.before));x[key]=clone(reverse?g.before:g.after);}return v;}add(d.name+" JSON full forward",json(apply(JSON.parse(B[d.name]),false))===T("current_"+d.name));add(d.name+" JSON full reverse",json(apply(D("current_"+d.name),true))===B[d.name]);}
 for(const k of ["descriptor","input_bindings","required105"])add("unchanged full "+k,B[k]===T("current_"+k));
 let intermediate=B.driver;for(const g of repair.groups){add("reviewed patch region occurs once "+g.before,intermediate.split(g.before).length===2);intermediate=intermediate.replace(g.before,g.after);}add("exact reviewed intermediate",intermediate===T("reviewed_driver"));
 add("selected function unchanged from reviewed repair",T("current_driver").includes(repair.after_complete_body));
 const before=U.declarations(B.driver),after=U.declarations(T("current_driver"));add("42 complete top-level functions",before.length===42&&after.length===42&&API.functions.length===42);
 let unchanged=0;const changed=[];for(let i=0;i<before.length;i++){const a=before[i],b=after[i],r=API.functions[i];add("function order "+i,a.name===b.name&&r.name===a.name);add("unchanged header "+a.name,a.header===b.header&&r.header_unchanged);add("full API before "+a.name,same(r.before,a));add("full API after "+a.name,same(r.after,b));add("header contained "+a.name,a.text.startsWith(a.header+"\n")&&b.text.startsWith(b.header+"\n"));const eq=a.text===b.text;add("body equality flag "+a.name,r.whole_body_unchanged===eq);if(eq)unchanged++;else changed.push(a.name);}
 add("exact two changed complete bodies",unchanged===40&&same(changed,["common","scoped_endpoints"]));
 const rename=s=>C.identity_groups.reduce((s,g)=>s.split(g.before).join(g.after),s);
 add("common only checkout namespace",after.find(x=>x.name==="common").text===rename(before.find(x=>x.name==="common").text));
 add("scoped function exact reviewed body",after.find(x=>x.name==="scoped_endpoints").text===repair.after_complete_body+"\n\n"||after.find(x=>x.name==="scoped_endpoints").text.trimEnd()===repair.after_complete_body.trimEnd());
 add("source schema function wholly unchanged",before.find(x=>x.name==="validate_primitive_plan").text===after.find(x=>x.name==="validate_primitive_plan").text);
 add("seven complete nested declarations",API.nested_functions.length===7);
 for(const d of API.nested_functions){add("nested full before "+d.name,B.driver.slice(d.before.start,d.before.end)===d.before.text&&same(pin(d.before.text),d.before.pin));add("nested full after "+d.name,T("current_driver").slice(d.after.start,d.after.end)===d.after.text&&same(pin(d.after.text),d.after.pin));add("nested unchanged "+d.name,d.before.text===d.after.text&&d.before.header===d.after.header&&d.whole_body_unchanged&&d.header_unchanged);}
 const bg=U.globals(B.driver),ng=U.globals(T("current_driver"));add("complete global assignment inventory",same(Object.keys(bg),Object.keys(ng))&&API.globals.length===Object.keys(bg).length);
 const ph=pin(B.proof_plan),sh=pin(B.static);
 for(const [name,r]of Object.entries(bg)){const expected=rename(r.raw).split(ph.sha256).join(out.pins.proof_plan.sha256).split(sh.sha256).join(out.pins.static.sha256);add("exact global "+name,expected===ng[name].raw);const ar=API.globals.find(x=>x.name===name);add("full global API "+name,ar&&same(ar.before,r)&&same(ar.after,ng[name]));}
 const ob=JSON.parse(B.outer),o=D("current_outer"),pb=JSON.parse(B.proof_plan),p=D("current_proof_plan"),s=D("current_static"),descriptor=D("current_descriptor");
 for(const k of ["source","original_intake","accepted_input","artifacts","limits"])add("unchanged outer authority "+k,same(ob[k],o[k]));
 for(const k of ["runtime","limits","modules","target_order","historical_attempts","scope","source_restoration_policy","native_input","required_result_intake","historical_required_result_intake","historical_Tail_native_required_result_intake"])add("unchanged proof authority "+k,same(pb[k],p[k]));
 add("exact one target two endpoints",p.target_order.length===1&&p.target_order[0]===C.source.module&&Object.keys(p.modules).length===1&&descriptor.targets.length===1&&descriptor.targets[0].endpoints.length===2);
 add("new fixed preparation namespaces",o.branch===C.names.branch&&o.workflow_path===C.names.workflow&&o.staging.source_branch===C.names.local_branch&&o.staging.source_plan_path===C.names.source_plan&&o.staging.input_checkpoint_prefix===C.names.cp);
 add("exact runner",o.runner.path===C.names.ci+"/hosted_primitive_two_prepare.py"&&o.runner.sha256===out.pins.driver.sha256&&o.runner.bytes===out.pins.driver.bytes);
 add("current source plan bound",o.staging.proof_plan.sha256===out.pins.proof_plan.sha256&&o.staging.proof_plan.bytes===out.pins.proof_plan.bytes);
 add("current static bound",o.staging.static_inputs.sha256===out.pins.static.sha256&&o.staging.static_inputs.bytes===out.pins.static.bytes);
 add("workflow plan digest",T("current_workflow").includes("FOUNDATION_PLAN_SHA256: '"+out.pins.outer.sha256+"'"));
 add("resource ceilings exact",o.limits.address_space_bytes===8589934592&&o.limits.cpu_seconds===1200&&o.limits.wall_seconds===1260&&o.limits.cpu_affinity_count===1);
 add("source bundle count",s.bundle_file_count===16&&s.bundle_files.length===16&&s.bundle_bytes===s.bundle_files.reduce((n,x)=>n+x.bytes,0));
 for(const f of s.bundle_files){const row=runtime.paths.find(r=>r.path===C.names.cp+"/"+f.path);add("source bundle row full identity "+f.path,row&&!row.opaque&&row.sha256===f.sha256&&row.bytes===f.bytes);}
 add("original 465 evidence count",pb.evidence.length===482&&p.evidence.length===482);for(let i=0;i<465;i++)add("unchanged original evidence "+i,same(pb.evidence[i],p.evidence[i]));
 add("original21 support plus9 controls",pb.support_files.length===30&&p.support_files.length===30);for(let i=0;i<21;i++)add("unchanged original support "+i,same(pb.support_files[i],p.support_files[i]));
 for(let i=465;i<p.evidence.length;i++)add("current evidence in exact order "+i,p.evidence[i].path===rename(pb.evidence[i].path)&&p.evidence[i].sha256===pb.evidence[i].sha256&&p.evidence[i].bytes===pb.evidence[i].bytes);
 for(let i=21;i<p.support_files.length;i++)add("current support exact order "+i,same(p.support_files[i],JSON.parse(rename(JSON.stringify(pb.support_files[i])))));
 add("14 source evidence rows unchanged except namespace",o.staging.evidence_copies.length===14&&same(o.staging.evidence_copies,JSON.parse(rename(JSON.stringify(ob.staging.evidence_copies)))));
 add("three actual metadata rows exact",o.staging.actual_metadata.length===3&&same(o.staging.actual_metadata,JSON.parse(rename(JSON.stringify(ob.staging.actual_metadata)))));
 add("nine helper installation rows exact",o.staging.source_control_bindings.length===9&&same(o.staging.source_control_bindings,JSON.parse(rename(JSON.stringify(ob.staging.source_control_bindings)))));
 add("proof and outer helper order identical",same(p.thirteen_late_carry_sixth625_staging.source_control_installations,o.staging.source_control_bindings));
 add("fresh write count28",o.staging.fresh_write_count===28);
 const actual=D("actual_map"),req=D("current_required105"),deps=D("source_dependencies");add("actual625 map cardinality",Object.keys(actual).length===625);add("required105 records",Object.keys(req.records).length===105&&req.accepted_record_count===105&&req.pending_provider_count===0);
 for(const[name,r]of Object.entries(req.records))add("exact accepted full record "+name,same(r,actual[name]));
 const pos=new Map(req.order.map((n,i)=>[n,i]));add("true DFS complete105",req.order_kind==="TRUE_DFS_DEPENDENCY_BEFORE_CONSUMER"&&pos.size===105&&same([...pos.keys()].sort(),Object.keys(req.records).sort()));let edges=0;
 for(const n of req.order)for(const child of req.records[n].imports)if(child.startsWith("P196.")){edges++;add("dependency before consumer "+child+" -> "+n,pos.has(child)&&pos.get(child)<pos.get(n));}
 add("159 project edges",edges===159);add("source dependency order exact",same(deps.accepted_order,req.order));add("no pending provider",deps.pending_imports.length===0&&descriptor.scope.pending_external_source_dependencies.length===0);
 add("source exact unchanged",same(pin(T("source")),C.source.source)&&same(sourceAPI.source,C.source.source)&&same(sourceRoot.source,C.source.source));
 add("source math authority retained",sourceRoot.passed===74&&sourceRoot.failed===0&&sourceRoot.native_acceptance===null&&sourceAPI.compile_executed===false);
 add("public endpoints byte binding",same(sourceAPI.public_endpoint_names,C.source.endpoints)&&same(descriptor.targets[0].endpoints,C.source.endpoints));
 const imports=[...T("source").matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);add("accepted Sixth only direct import",same(imports,["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"]));
 const namespace=[...T("source").matchAll(/^\s*namespace\s+([A-Za-z0-9_.]+)\s*$/gm)],ends=[...T("source").matchAll(/^\s*end\s+([A-Za-z0-9_.]+)\s*$/gm)],prints=[...T("source").matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$/gm)];
 add("actual one namespace and matching end",namespace.length===1&&ends.length===1&&namespace[0][1]===ends[0][1]);
 add("actual exact qualified expected prints",same(prints.map(x=>x[1]),C.source.endpoints)&&prints.every(x=>x.index>ends[0].index&&x[1].startsWith(namespace[0][1]+".")));
 add("observed failure preserved",diagnosis.producer.head===C.baseline.candidate.commit&&diagnosis.producer.run===52350105709&&diagnosis.producer.job===161915276696&&diagnosis.producer.conclusion==="failure"&&diagnosis.Lean_called===false&&diagnosis.failed_function==="scoped_endpoints");
 add("terminal exact failed producer",same(terminal.producer,diagnosis.producer)&&terminal.actual_source_freeze===null&&terminal.native_acceptance===null);
 add("full narrow source-controller peer",peer.passed===399&&peer.failed===0&&peer.change_requests.length===0&&D("narrow_checks").rows.length===399&&D("narrow_checks").rows.every(x=>x.status==="PASS"));
 add("root adopts exact narrow driver only",root.status==="ADOPTED_NARROW_CONTROLLER_REPAIR_ONLY_NOT_EXECUTED"&&same(root.current,I.roles.reviewed_driver)&&same(root.source,C.source.source)&&root.root_bindings.length===9&&root.root_bindings.every(x=>x.pass));
 add("exact full intermediate inverse pins",same(repair.baseline,I.roles.baseline_driver)&&same(repair.current,I.roles.reviewed_driver)&&same(repair.source,C.source.source));
 const parent=D("parent_resolution"),baseline=D("baseline_resolution");
 for(const[id,n]of Object.entries(parent.nodes))add("complete fixed parent canonical node "+id,n.sha===id&&!n.truncated&&G.treeHash(n.tree)===id);
 for(const[id,n]of Object.entries(baseline.nodes))add("complete executed baseline canonical node "+id,n.sha===id&&!n.truncated&&G.treeHash(n.tree)===id);
 add("fixed ROOT178 parent",same(C.fixed_parent,I.fixed_parent)&&parent.root===I.fixed_parent.tree);
 add("executed baseline tree",baseline.root===C.baseline.candidate.tree&&baseline.missing.length===0&&Object.keys(baseline.leaves).length===135);
 add("135 current paths unique",runtime.paths.length===135&&new Set(runtime.paths.map(r=>r.path)).size===135);
 let added=0,inherited=0,opaque=0;for(const r of runtime.paths){const old=baseline.leaves[r.predecessor.path];add("exact executed origin "+r.path,!!old&&old.sha===r.predecessor.pin.git_blob&&r.predecessor.candidate===C.baseline.candidate.commit);
 if(r.source==="current_candidate_addition"){added++;add("new path absent ROOT178 "+r.path,!parent.leaves[r.path]&&r.path===rename(r.predecessor.path));}
 else{inherited++;add("inherited leaf exact ROOT178 "+r.path,parent.leaves[r.path]?.sha===r.git_blob&&r.path===r.predecessor.path);}
 if(r.opaque){opaque++;add("opaque entry unchanged metadata only "+r.path,r.source==="fixed_ROOT178"&&r.git_blob===r.predecessor.pin.git_blob);}
 else{const q=pin(T("runtime:"+r.path));add("full ordinary runtime identity "+r.path,q.git_blob===r.git_blob&&q.sha256===r.sha256&&q.bytes===r.bytes);}
 }
 add("27 new108 inherited91opaque",added===27&&inherited===108&&opaque===91);
 let inList=false;const selectors=[];for(const line of T("current_workflow").split("\n")){if(/^\s+sparse-checkout: \|$/.test(line)){inList=true;continue;}if(inList){if(/^            \//.test(line))selectors.push(line.trim().slice(1));else if(line.trim())inList=false;}}
 add("all workflow selectors bound",same(selectors,runtime.selectors)&&selectors.length===135);for(const s of selectors)add("selector exact leaf "+s,runtime.paths.some(r=>r.path===s));
 add("API runtime and narrow authority",same(API.runtime_checkout,I.roles.runtime)&&same(API.reviewed_intermediate.root_adoption,I.roles.narrow_root)&&same(API.reviewed_intermediate.peer_handoff,I.roles.narrow_peer_handoff));
 add("all new actuals null",Object.values(API.future_actuals).every(v=>v===null)&&contract.actual_source_freeze===null&&contract.native_result===null);
 add("no source or record mutation",contract.source_unchanged===true&&contract.accepted_records_unchanged===true&&contract.resource_limits_unchanged===true);
 const failed=rows.filter(x=>!x.pass);
 return{schema:"p196.e8-q13-preparation02-complete-static-checks.v1",status:failed.length?"FAIL":"PASS",passed:rows.length-failed.length,failed:failed.length,total:rows.length,fixed_parent:C.fixed_parent,current:out.pins,counts:out.counts,rows,failures:failed,reused_source_review:544,reused_narrow_controller_review:399,model_execution_qualification:"No Python or Lean execution; the independent narrow peer retains its forty qualified JavaScript model cases.",actions:{originals:0,ownlogs:0,opaque_bodies:0,LOCAL_GET:0,refs:0,runtime:0,compiler:0,accepted_replay:0}};
})
