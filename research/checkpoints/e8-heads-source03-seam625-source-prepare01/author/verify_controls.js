function verifyHeadsSource03Preparation(input,bodies,H,G) {
 const checks=[],same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ck=(id,pass,evidence={})=>checks.push({id,pass:!!pass,evidence});
 const D={},T={};
 for(const[role,pin]of Object.entries(input.roles)){const t=bodies[pin.git_blob];if(typeof t!=="string")throw Error("missing "+role);T[role]=t;ck("body."+role,same(G.textPin(t),pin));try{D[role]=JSON.parse(t);}catch{D[role]=t;}}
 const c=D.config,o=D.outer,p=D.proof_plan,op=D.old_plan,st=o.staging,s=D.static,d=D.descriptor,api=D.api,si=D.source03_api,inv=D.inverse,rt=D.runtime;
 const py=eval("("+T.python_literal_parser+")"),globals=t=>{const g={};for(const m of t.matchAll(/^([A-Z][A-Z_0-9]*) = ([^\n]*)$/gm)){try{g[m[1]]=py(m[2]);}catch{}}return g;};
 const g=globals(T.driver),og=globals(T.old_driver);
 ck("identity.branch",o.branch===c.branch&&g.BRANCH===c.branch);
 ck("identity.workflow",o.workflow_path===c.workflow&&g.WORKFLOW===c.workflow);
 ck("identity.runner",same(o.runner,{path:c.controls+"/hosted_primitive_two_prepare.py",sha256:input.roles.driver.sha256,bytes:input.roles.driver.bytes}));
 for(const[k,v]of [["schema",g.SCHEMA],["helpers",g.HELPERS],["original_intake",g.ORIGINAL_INTAKE],["staging",g.STAGING],["accepted_input",g.ACCEPTED]])ck("driver.outer."+k,same(o[k],v));
 ck("limits",same(o.limits,D.old_outer.limits)&&same(o.limits,{address_space_bytes:8589934592,cpu_affinity_count:1,cpu_seconds:1200,wall_seconds:1260}));
 for(const k of ["source","artifacts","accepted_input"])ck("outer.preserved."+k,same(o[k],D.old_outer[k]));
 function roundTrip(f,b,n,name){let t=b;for(const[i,x]of f.ordered_groups.entries())for(const pos of [...x.old_offsets_utf16].reverse()){ck(name+".forward."+i+"."+pos,t.slice(pos,pos+x.old.length)===x.old);t=t.slice(0,pos)+x.new+t.slice(pos+x.old.length);}ck(name+".forward.full",t===n);t=n;for(const[i,x]of [...f.ordered_groups].reverse().entries())for(const pos of [...x.new_offsets_utf16].reverse()){ck(name+".reverse."+i+"."+pos,t.slice(pos,pos+x.new.length)===x.new);t=t.slice(0,pos)+x.old+t.slice(pos+x.new.length);}ck(name+".reverse.full",t===b);}
 roundTrip(inv.driver,T.old_driver,T.driver,"driver");roundTrip(inv.workflow,T.old_workflow,T.workflow,"workflow");
 ck("groups",inv.driver.ordered_groups.length===29&&inv.workflow.ordered_groups.length===9);
 for(const[k,x]of Object.entries(inv.JSON)){const roles={outer:["old_outer","outer"],proof_plan:["old_plan","proof_plan"],static:["old_static","static"],descriptor:["old_descriptor","descriptor"]}[k];for(const forward of [true,false]){const obj=JSON.parse(T[roles[forward?0:1]]);for(const[i,r]of x.groups.entries()){const key=r.path[0],from=forward?"before":"after",to=forward?"after":"before";ck("json."+k+"."+forward+"."+i,Object.hasOwn(obj,key)===r[from+"_present"]&&(!r[from+"_present"]||same(obj[key],r[from])));if(r[to+"_present"])obj[key]=r[to];else delete obj[key];}const order=forward?x.after_order:x.before_order;ck("json."+k+"."+forward+".full",JSON.stringify(Object.fromEntries(order.map(key=>[key,obj[key]])),null,2)+"\n"===T[roles[forward?1:0]]);}}
 const parse=eval("("+T.extractor+")"),oldDecls=parse(T.old_driver,G),newDecls=parse(T.driver,G),bt=oldDecls.filter(x=>x.indent===0),nt=newDecls.filter(x=>x.indent===0),changed=[];
 ck("functions42",bt.length===42&&nt.length===42);for(let i=0;i<bt.length;i++){ck("header."+bt[i].name,bt[i].header===nt[i].header);if(bt[i].definition!==nt[i].definition)changed.push(bt[i].name);}
 ck("changed_functions",same(changed,["common","validate_static","build_actual_specification","validate_primitive_plan","prepare","checked_staging","freeze"]));
 for(const f of api.families){const before=bodies[f.baseline.git_blob],after=bodies[f.current.git_blob],decls=parse(after,G);ck("API.file."+f.name,same(G.textPin(before),f.baseline)&&same(G.textPin(after),f.current));ck("API.count."+f.name,decls.length===f.declarations.length);for(const[i,r]of f.declarations.entries()){const x=r.after||r;ck("API.decl."+f.name+"."+i,same(x,decls[i]));ck("API.span."+f.name+"."+i,x.start_utf16<=x.header_end_utf16&&x.header_end_utf16<=x.end_utf16&&after.slice(x.start_utf16,x.header_end_utf16)===x.header&&after.slice(x.start_utf16,x.end_utf16)===x.definition&&x.definition.startsWith(x.header));if(r.before)ck("API.before."+i,same(r.before,oldDecls[i]));}if(f.name!=="driver")ck("API.unchanged."+f.name,before===after);}

 ck("evidence.prefix465",same(p.evidence.slice(0,465),op.evidence.slice(0,465)));
 ck("support.prefix21",same(p.support_files.slice(0,21),op.support_files.slice(0,21)));
 ck("evidence.complete_order",same(p.evidence,op.evidence.slice(0,465).concat(st.evidence_copies,st.actual_metadata).map((x,i)=>i<465?x:{path:x.path,sha256:x.sha256,bytes:x.bytes})));
 ck("support.complete_order",same(p.support_files,op.support_files.slice(0,21).concat(g.SOURCE_CONTROL_BINDINGS.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes})))));
 const ps=p.heads_source03_seam625_staging;
 ck("stage.installations",same(ps.source_control_installations,g.SOURCE_CONTROL_BINDINGS)&&same(st.source_control_bindings,g.SOURCE_CONTROL_BINDINGS));
 ck("stage.authorities",same(ps.current_source_review,st.source_review)&&same(ps.current_source_API,st.source_api)&&same(ps.actual_input_admission,st.root_admission)&&same(ps.actual_metadata,st.actual_metadata));
 ck("stage.counts",p.evidence.length===484&&p.support_files.length===30&&st.original_bundle_members===18&&st.fresh_data_write_count===21&&st.fresh_write_count===30&&st.evidence_copies.length===16&&st.actual_metadata.length===3);
 for(const k of ["target_order","target_counts","scope","native_input","intake_path","intake_sha256","required_result_intake","limits","runtime","historical_attempts","source_restoration_policy"])ck("plan.preserved."+k,same(p[k],op[k]));
 ck("plan.namespace",p.branch===c.local_branch&&g.NEW_PLAN===c.new_plan&&g.LOCAL_BRANCH===c.local_branch&&g.EVIDENCE_PREFIX===c.evidence&&!("heads_source02_seam625_staging"in p));
 ck("target",Object.keys(p.modules).length===1&&same(p.modules,g.TARGET_BINDINGS)&&p.modules[p.target_order[0]].sha256===c.source.sha256&&p.modules[p.target_order[0]].bytes===c.source.bytes);
 ck("bundle18",s.bundle_file_count===18&&s.bundle_files.length===18&&same(s.bundle_files,g.BUNDLE_BINDINGS)&&s.bundle_bytes===s.bundle_files.reduce((n,x)=>n+x.bytes,0));
 ck("maintenance.exact",same(s.maintenance_files,D.old_static.maintenance_files));
 for(const row of s.bundle_files){const leaf=rt.leaves[c.checkpoint+"/"+row.path];ck("bundle.leaf."+row.path,leaf&&leaf.pin?.sha256===row.sha256&&leaf.size===row.bytes&&typeof bodies[leaf.sha]==="string");}
 for(const row of st.source_control_bindings){const leaf=rt.leaves[row.control_path];ck("install."+row.role,leaf&&leaf.size===row.bytes&&G.textPin(bodies[leaf.sha]).sha256===row.sha256);}
 const module=p.target_order[0],source=T.source03,peer=D.source03_report,packet=D.source03_peer,cs=D.source03_checks,cust=D.source03_custody,adopt=D.source03_adoption,deps=D.old_dependencies,hist=D.historical_descriptor,req=D.required102,accepted=D.actual_map,admission=D.actual_input;
 ck("source.pin",same(G.textPin(source),c.source)&&same(si.source,c.source)&&same(peer.source,c.source)&&same(packet.source,c.source)&&same(adopt.source,c.source));
 ck("peer.current",peer.schema==="p196.e8.heads-source03-two-region-genuine-source-review.v1"&&peer.status==="PASS_GENUINE_SOURCE_REVIEW_UNCOMPILED"&&peer.passed===391&&peer.failed===0&&same(peer.checks,c.source_checks)&&same(peer.current_complete_interface,c.source_api)&&same(peer.historical_dependencies,c.historical_source_dependencies)&&same(peer.exact_delta,c.source_delta));
 ck("peer.zero_actions",["compiler","checker","original","ownlog","opaque_body","LOCAL_source_GET","ref"].every(k=>peer.actions[k]===0));
 ck("peer.no_requests",peer.blockers.length===0&&peer.source_changes_requested.length===0&&peer.interface_changes_requested.length===0&&peer.new_accepted_modules===0&&peer.new_accepted_endpoints===0);
 ck("checks.current",cs.schema==="p196.e8.heads-source03-independent-source-checks.v1"&&cs.status==="PASS_EXACT_SOURCE03_REPAIR_UNCOMPILED"&&cs.passed===391&&cs.checks.length===391&&cs.failed===0&&cs.failures.length===0&&cs.checks.every(x=>x.length===2&&x[1]===true));
 ck("checks.inventory",cs.headers_unchanged===7&&cs.public_types_unchanged===3&&cs.whole_bodies_unchanged===5&&cs.supplier_bodies_reused===48&&cs.private_aliases_unchanged===7&&cs.accepted_required_records===102);
 ck("packet.current",packet.schema==="p196.e8.heads-source03-genuine-complete-handoff.v1"&&packet.status==="FULL_CLOSED_PASS_SOURCE03_UNCOMPILED"&&packet.changed_proof_bodies===2&&packet.unchanged_headers===7&&packet.unchanged_public_types===3&&packet.unchanged_complete_bodies===5&&packet.unchanged_private_aliases===7&&packet.unchanged_complete_supplier_bodies===48&&packet.accepted_required_records===102&&packet.passed===391);
 for(const[k,pin]of [["report",c.source_review],["checks",c.source_checks],["interface",c.source_api],["manifest",c.source_manifest],["custody",c.source_custody]])ck("packet."+k,same(packet[k],pin));
 ck("custody.current",cust.schema==="p196.e8.heads-source03-genuine-custody.v1"&&cust.status==="CLOSED_GENUINE_SOURCE_REVIEW_UNCOMPILED"&&same(cust.report,c.source_review)&&same(cust.manifest,c.source_manifest)&&same(cust.checks,c.source_checks)&&same(cust.current_complete_interface,c.source_api)&&cust.new_kernel_credit===0&&cust.source_changes_requested.length===0);
 ck("adoption.current",adopt.schema==="p196.e8.heads-source03-root-source-adoption.v1"&&adopt.status==="SOURCE03_GENUINE_REVIEW_ADOPTED_UNCOMPILED"&&same(adopt.peer,c.source_peer_handoff)&&same(adopt.report,c.source_review)&&same(adopt.current_API,c.source_api)&&same(adopt.custody,c.source_custody)&&same(adopt.manifest,c.source_manifest)&&same(adopt.repair_contract,c.source_delta)&&adopt.independent_passed===391&&adopt.accepted_required_records===102&&adopt.new_kernel_credit===0);
 for(const[k,pin]of [["source_packet",c.source_peer_handoff],["source_api",c.source_api],["current_source_review",c.source_review],["current_source_checks",c.source_checks],["source_inverse",c.source_delta],["source_root_adoption",c.source_adoption],["source_manifest",c.source_manifest],["source_custody",c.source_custody]])ck("descriptor."+k,same(d[k],pin));

 ck("source.API",si.schema==="p196.e8.heads-source03-independent-complete-interface.v1"&&si.status==="SOURCE03_REVIEW_INTERFACE_UNCOMPILED"&&si.module===module&&si.public_endpoint_count===3&&si.declaration_count===7&&same(si.historical_API,peer.historical_API)&&same(si.historical_dependency_document,c.historical_source_dependencies)&&same(si.source_delta,c.source_delta));
 ck("history.target",same(deps.target.source,peer.historical_source02)&&same(hist.source_API,si.historical_API)&&same(hist.dependencies,c.historical_source_dependencies)&&same(Object.fromEntries(["git_blob","sha256","bytes"].map(k=>[k,hist.targets[0][k]])),peer.historical_source02));
 ck("source.public_types",same(si.public_types.map(x=>x.type),d.targets[0].intended_types.map(x=>x.source_header))&&same(si.public_types.map(x=>x.type_pin),d.targets[0].intended_types.map(x=>x.statement_pin))&&same(si.printed_endpoints,d.targets[0].endpoints));
 for(const r of si.declarations)ck("source.span."+r.name,source.slice(r.start_utf16,r.end_utf16)===r.definition&&source.slice(r.start_utf16,r.type_end_utf16)===r.header&&r.start_utf16<=r.type_end_utf16&&r.type_end_utf16<=r.end_utf16&&same(G.textPin(r.definition),r.definition_pin));
 ck("suppliers.scope",si.complete_supplier_declarations.length===48&&si.supplier_source_files.length===10&&si.private_aliases.length===7);
 for(const r of si.supplier_source_files)ck("supplier.accepted."+r.role,Object.keys(accepted).filter(n=>accepted[n].source_sha256===r.sha256).length===1);
 ck("input.binding",same(si.current_input.actualSeam625,c.actual_input)&&same(si.current_input.required102,c.required102)&&same(si.current_input.map,admission.actual.map)&&same(peer.accepted_input.map,admission.actual.map)&&same(peer.accepted_input.required102,c.required102));
 ck("input625",Object.keys(accepted).length===625&&admission.actual.pairs===625&&admission.actual.complete_parent_records_unchanged===624);
 const parent=JSON.parse(bodies["41f661881b9791e2e72a6c7957541d1d94966520"]);
 ck("parent624",Object.keys(parent).length===624);for(const[n,r]of Object.entries(parent))ck("preserved624."+n,same(accepted[n],r));
 ck("sole.Seam",same(Object.keys(accepted).filter(n=>!Object.hasOwn(parent,n)),[st.accepted_Seam_module]));
 ck("required102",Object.keys(req.records).length===102&&req.record_count===102);for(const[n,r]of Object.entries(req.records))ck("required."+n,same(accepted[n],r));
 ck("historical101",Object.keys(deps.complete_accepted_records).length===101&&Object.entries(deps.complete_accepted_records).every(([n,r])=>same(req.records[n],r)));
 const seen=new Set(),visit=n=>{if(seen.has(n))return;if(!accepted[n])throw Error("unaccepted import "+n);seen.add(n);for(const child of accepted[n].imports)if(child.startsWith("P196."))visit(child);};
 for(const n of p.modules[module].imports)visit(n);
 ck("derived102",seen.size===102&&same([...seen].sort(),Object.keys(req.records).sort())&&same([...seen].sort(),st.required_project_dependency_names));
 ck("LEFT_Seam_not_Crop",seen.has(st.accepted_LEFT_module)&&seen.has(st.accepted_Seam_module)&&!seen.has(st.context_only_Crop_module)&&Object.hasOwn(accepted,st.context_only_Crop_module)&&!Object.hasOwn(accepted,module));
 const paths=T.workflow.split("\n").filter(l=>/^            \//.test(l)).map(l=>l.trim().slice(1));
 ck("checkout132",paths.length===132&&new Set(paths).size===132&&same([...paths].sort(),Object.keys(rt.leaves).sort()));
 for(const[path,l]of Object.entries(rt.leaves)){ck("checkout.mode."+path,l.mode==="100644"&&l.type==="blob"&&/^[0-9a-f]{40}$/.test(l.sha)&&Number.isInteger(l.size));if(l.pin)ck("checkout.pin."+path,l.pin.git_blob===l.sha&&l.pin.bytes===l.size);}
 ck("workflow.digest",T.workflow.includes(input.roles.outer.sha256)&&!T.workflow.includes(input.roles.old_outer.sha256));
 ck("workflow.first_branch",T.workflow.includes("branches: ["+c.branch+"]")&&T.workflow.includes("github.run_attempt")&&!T.workflow.includes("workflow_dispatch:")&&T.workflow.includes(c.controls+"/**"));
 ck("uncreated_source03",c.actual_source03_freeze===null&&c.actual_source03_commit===null&&c.actual_source03_tree===null&&c.actual_source03_bundle===null&&adopt.actual_source03_freeze===null&&peer.native_acceptance===null);
 ck("runtime.current_schemas",[peer.schema,packet.schema,cust.schema,adopt.schema,si.schema].every(x=>T.driver.includes(x)));
 ck("runtime.exact_stage_guards",T.driver.includes('new["evidence"] == old["evidence"] + extra')&&T.driver.includes('stage["source_control_installations"] == SOURCE_CONTROL_BINDINGS')&&T.driver.includes('item[1] is True'));
 const failures=checks.filter(x=>!x.pass);
 return{schema:"p196.e8.heads-source03-preparation-author-checks.v1",status:failures.length?"FAIL":"PASS",passed:checks.length-failures.length,failed:failures.length,checks,failures,source_mathematics_review_reused:391,source_mathematics_reproved:false,actual_source_freeze:null,runtime_actions:0,original_requests:0};
}
