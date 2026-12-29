function reviewHalfCyclePrograms(input){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const add=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});};
 const extract=(t,name)=>{const lines=t.split("\n"),rx=new RegExp("^([ \\t]*)(?:async )?(?:def|class) "+name+"[(:]"),i=lines.findIndex(x=>rx.test(x));if(i<0)return null;const indent=lines[i].match(rx)[1].length;let j=i+1;for(;j<lines.length;j++){const s=lines[j];if(!s.trim()||s.trimStart().startsWith("#"))continue;const n=s.length-s.trimStart().length;if(n<=indent)break;}return lines.slice(i,j).join("\n");};
 const roles=Object.keys(input.programs),p=input.programs,c=input.config,m=input.metadata;
 add("exact eight program roles",eq(roles,["selected_hosted_helper","selected_adjacent_helper","publication_helper","publication_preflight","report","publisher","wrapper","gate"]));
 let total=0;
 for(const role of roles){const v=p[role];let f=v.baseline_text,ok=true;for(const r of v.delta.regions){ok=ok&&f.slice(r.index,r.index+r.old.length)===r.old;f=f.slice(0,r.index)+r.new+f.slice(r.index+r.old.length);}add(role+" complete sequential forward",ok&&f===v.text);let b=v.text;ok=true;for(const r of [...v.delta.regions].reverse()){ok=ok&&b.slice(r.index,r.index+r.new.length)===r.new;b=b.slice(0,r.index)+r.old+b.slice(r.index+r.new.length);}add(role+" complete reverse",ok&&b===v.baseline_text);add(role+" exact new path",v.current.path.startsWith(c.package+"/")&&!v.current.path.includes(".."));total+=v.delta.regions.length;}
 add("exact47 source regions",total===47);
 for(const name of ["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets","validate_plan"]){add("gate literal "+name,extract(p.gate.baseline_text,name)!==null&&extract(p.gate.baseline_text,name)===extract(p.gate.text,name));}
 for(const name of ["need","sha","hash_file","guarded","write_json","valid_inventory","Inputs","files","new_target","recovered_target","encode_object","copy_checked"]){add("publication protected "+name,extract(p.publication_helper.baseline_text,name)!==null&&extract(p.publication_helper.baseline_text,name)===extract(p.publication_helper.text,name));}
 for(const role of ["selected_hosted_helper","selected_adjacent_helper"]){for(const name of ["digest","safe","checked_file","pair_tuple","write_new_json","validate_and_copy_original"]){add(role+" protected "+name,extract(p[role].baseline_text,name)!==null&&extract(p[role].baseline_text,name)===extract(p[role].text,name));}}
 for(const name of ["digest","safe","public"]){add("wrapper strict "+name,extract(p.wrapper.baseline_text,name)!==null&&extract(p.wrapper.baseline_text,name)===extract(p.wrapper.text,name));}
 add("wrapper changes restricted to globals and final staging cardinality",eq(p.wrapper.delta.regions.map(r=>r.label),["scope description","current dual helper","current adjacent helper","current PUBLISHER_SHA constant","single current source","staging description","exact one-source staged map"]));
 add("literal strict warning and one thread",extract(p.gate.text,"run_targets").includes("'-j1', '-DwarningAsError=true'"));
 add("literal cpu1200 wall1210",extract(p.gate.text,"run").includes("wall=1210")&&extract(p.gate.text,"run").includes("(1200, 1200)"));
 add("literal address-space and byte caps",extract(p.gate.baseline_text,"run")===extract(p.gate.text,"run")&&extract(p.publication_helper.baseline_text,"Inputs")===extract(p.publication_helper.text,"Inputs")&&p.wrapper.text.includes("OBJECT_LIMIT = 32 * 1024**2"));
 add("producer emits selected_count1",p.publication_helper.text.includes('"selected_count": 1')&&!p.publication_helper.text.includes('"selected_count": 2'));
 add("one-target order envelope",p.publication_helper.text.includes("len(order) == 1 and len(set(order)) == 1")&&p.publication_preflight.text.includes("len(order) == len(set(order)) == 1"));
 add("one audited endpoint",input.records.length===1&&input.records[0].endpoints.length===1&&p.publication_helper.text.includes('value["endpoint_audit_count"] == 1')&&p.report.text.includes("envelope['endpoint_audit_count'] == 1"));
 add("same exact compact order hash",p.publication_helper.text.includes(input.order_sha256)&&p.publication_preflight.text.includes(input.order_sha256));
 add("same current inventory both readers",p.publication_helper.text.includes(input.metadata_pins.INVENTORY.blob)&&p.publication_preflight.text.includes(input.metadata_pins.INVENTORY.blob));
 add("three publication SHA consumers",["wrapper","gate","report"].every(r=>p[r].text.includes(p.publication_helper.current.sha256)));
 add("two selected-helper SHA consumers",p.wrapper.text.includes(p.selected_hosted_helper.current.sha256)&&p.wrapper.text.includes(p.selected_adjacent_helper.current.sha256));
 add("one new helper basename",p.publication_preflight.text.includes("accepted_object_publication1_envelope.py"));
 add("all new guards consistent",["selected_adjacent_helper","publication_helper","publication_preflight","report"].every(r=>p[r].text.includes(c.guard)));
 add("current scope one source",m.counts.targets===1&&m.counts.audits===1&&eq(m.source_order,[input.records[0].module]));
 add("accepted438 and1056 files",m.counts.accepted_modules===438&&Object.keys(m.accepted_files).length===1056);
 add("staged1057 exact flat map",Object.keys(m.files).length===1057&&Object.values(m.files).every(x=>eq(Object.keys(x).sort(),["bytes","sha256"])));
 add("all accepted file rows literal",Object.keys(m.accepted_files).every(k=>eq(m.accepted_files[k],m.files[k])));
 add("single new source key",Object.keys(m.files).filter(k=>!Object.hasOwn(m.accepted_files,k)).length===1&&m.files[m.target_source_path].sha256===input.records[0].source.sha256);
 add("no pending target object key",!Object.hasOwn(m.files,input.targets.targets[input.records[0].module].object));
 add("143 accepted reachable records",m.accepted_project_dependencies.length===143&&Object.keys(input.accepted_dependency_records).length===143&&m.accepted_project_dependencies.every(k=>Object.hasOwn(input.accepted_dependency_records,k)));
 add("all reachable dependencies already accepted",Object.values(input.accepted_dependency_records).every(x=>x.object&&x.object_sha256&&x.source&&x.source_sha256&&x.new_compilation===false));
 add("244 full edges and10 toolchain roots",m.edges.length===244&&m.toolchain_roots.length===10);
 add("three actual source imports",eq(m.edges.slice(0,3),input.records[0].imports.map(x=>[input.records[0].module,x]))&&eq(input.source_text.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),input.records[0].imports));
 add("no missing or forward source dependency",m.missing_imports.length===0&&!m.accepted_project_dependencies.includes(input.records[0].module));
 add("both Minimal2 targets excluded",!m.accepted_project_dependencies.includes("P196.N228LapRotation.Core")&&!m.accepted_project_dependencies.includes("P196.UniformSixRelaxationProbe.Query22LapSeamTransport"));
 add("same241 accepted graph edges reused",eq(m.edges.slice(3),input.baseline_import_closure.edges.filter(e=>input.baseline_import_closure.accepted_project_dependencies.includes(e[0]))));
 add("single selector exact audit",input.audit_text.split("\n").filter(x=>x.startsWith("#print axioms ")).length===1&&input.audit_text.includes("#print axioms "+input.records[0].endpoints[0]));
 add("native source unmodified",input.records[0].source.blob==="748ab183210b81810f61b5d5c320dbf53f028610"&&input.records[0].audit.blob==="283561a2d9d7502171e829945fb1cd01d08d558c");
 add("same admitted native parent",c.parent==="20642b0dde3b3d90b5704ec5759492fd39f39977");
 add("no activation or body invocation",input.native_calls===0&&input.original_calls===0&&input.ref_calls===0&&input.consumer_calls===0&&input.source_math_replayed===false);
 return {schema:"p196.halfcycle-pilot-program-author-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,scope:"Static exact derivative and new metadata only; baseline207 source/control review is reused; no program or proof invocation."};
}
