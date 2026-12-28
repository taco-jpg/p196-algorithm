function checkSource03Programs(x){
const H=eval("("+load("p196_hash_utf8_function")+")"),G=eval("("+load("n34:GIT_BLOB_SHA1_SOURCE")+")"),checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(label,v)=>{checks.push({label,pass:!!v});if(!v)throw Object.assign(Error(label),{checks});};
for(const[role,p]of Object.entries(x.programs)){for(const kind of["baseline","current"]){const id={blob:G(p[kind].text),...H(p[kind].text)};ck(role+" "+kind+" full identity",id.blob===p[kind].pin.blob&&id.sha256===p[kind].pin.sha256&&id.bytes===p[kind].pin.bytes);}let forward=p.baseline.text;for(const e of p.delta.body.edits){ck(role+" forward span "+e.index,forward.slice(e.index,e.index+e.old.length)===e.old);forward=forward.slice(0,e.index)+e.new+forward.slice(e.index+e.old.length);}ck(role+" whole forward",forward===p.current.text);let inverse=p.current.text;for(const e of [...p.delta.body.edits].reverse()){ck(role+" inverse span "+e.index,inverse.slice(e.index,e.index+e.new.length)===e.new);inverse=inverse.slice(0,e.index)+e.old+inverse.slice(e.index+e.new.length);}ck(role+" whole inverse",inverse===p.baseline.text);}
ck("same28 order",eq(x.order,x.baseline_source_records.body.source_order)&&x.order.length===28);
ck("same41 selectors",x.source_records.body.targets.reduce((n,t)=>n+t.endpoints.length,0)===41);
for(let n=0;n<28;n++){const a=x.baseline_source_records.body.targets[n],b=x.source_records.body.targets[n];ck("target "+n+" imports and audits literal",eq(a.imports,b.imports)&&eq(a.audit,b.audit)&&eq(a.endpoints,b.endpoints));if(n)ck("target "+n+" complete record literal",eq(a,b));}
const first=x.order[0],source=x.source_repair.source;
ck("source03 exact selected identity",eq(x.source_records.body.targets[0].source,source)&&x.targets[first].source_blob===source.blob&&x.targets[first].source_sha256===source.sha256&&x.targets[first].source_bytes===source.bytes&&x.targets[first].public_source_path===source.path);
ck("source03 size within unchanged source cap",source.bytes===40849&&source.bytes<1048576);
ck("inventory exact full current records",eq(x.inventory.body.records,x.source_records.body.targets)&&eq(x.inventory.body.source_records,x.source_records.pin));
ck("same selected426 and1032 files",eq(x.context,x.baseline_context)&&x.accepted_files===1032);
const file=x.targets[first].source,old=x.baseline_staged_files.files,now=x.staged_files.files;
ck("flat1060 staged map",Object.keys(now).length===1060&&Object.keys(now).every(k=>Object.hasOwn(old,k)));
ck("one changed staged source only",eq(Object.keys(now).filter(k=>!eq(now[k],old[k])),[file])&&now[file].sha256===source.sha256&&now[file].bytes===source.bytes);
ck("literal239 dependencies450edges11roots",eq(x.import_closure.body.accepted_project_dependencies,x.baseline_import_closure.body.accepted_project_dependencies)&&eq(x.import_closure.body.edges,x.baseline_import_closure.body.edges)&&eq(x.import_closure.body.toolchain_roots,x.baseline_import_closure.body.toolchain_roots)&&x.import_closure.body.accepted_project_dependency_count===239&&x.import_closure.body.edges.length===450&&x.import_closure.body.toolchain_roots.length===11);
ck("all39 original groups literal",eq(x.copy_groups,x.baseline_copy_groups)&&x.copy_groups.length===39);
const w=x.programs.wrapper;ck("whole restoration consumer literal",w.current.text.slice(w.current.text.indexOf("def digest"))===w.baseline.text.slice(w.baseline.text.indexOf("def digest")));
ck("wrapper actual Dual helper",w.current.text.includes("DUAL_HELPER_SHA = '"+x.programs.selected_hosted_helper.current.pin.sha256+"'"));
ck("wrapper actual Adjacent helper",w.current.text.includes("ADJACENT_HELPER_SHA = '"+x.programs.selected_adjacent_helper.current.pin.sha256+"'"));
ck("wrapper actual publication helper",w.current.text.includes('PUBLISHER_SHA = "'+x.programs.publication_helper.current.pin.sha256+'"'));
ck("report actual publication helper",x.programs.report.current.text.includes("== '"+x.programs.publication_helper.current.pin.sha256+"'"));
ck("gate actual publication helper",x.programs.gate.current.text.includes("PUBLICATION_HELPER_SHA = '"+x.programs.publication_helper.current.pin.sha256+"'"));
function fn(text,name){const a=text.indexOf("def "+name+"(");if(a<0)throw Error("Missing function "+name);const b=text.indexOf("\ndef ",a+1);return text.slice(a,b<0?text.length:b);}
for(const name of["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets","validate_plan"])ck("gate unchanged function "+name,fn(x.programs.gate.current.text,name)===fn(x.programs.gate.baseline.text,name));
ck("publication new_target unchanged",fn(x.programs.publication_helper.current.text,"new_target")===fn(x.programs.publication_helper.baseline.text,"new_target"));
ck("publication and preflight current inventory",["publication_helper","publication_preflight"].every(k=>x.programs[k].current.text.includes(x.inventory.pin.blob)&&!x.programs[k].current.text.includes(x.baseline_inventory.pin.blob)));
ck("same28/41 publisher counts",x.programs.publication_helper.current.text.includes('value["endpoint_audit_count"] == 41')&&x.programs.publication_helper.current.text.includes('for n in selections) == 41'));
ck("fresh distinct native guard",x.config.guard!==x.baseline_config.guard&&x.programs.publication_helper.current.text.includes(x.config.guard)&&x.programs.selected_adjacent_helper.current.text.includes(x.config.guard));
ck("same strict limits",eq(x.limits,{cpu_seconds:1200,wall_seconds:1210,address_space_bytes:8589934592,threads:1,object_bytes:33554432}));
ck("zero new original native ref authority",Object.values(x.operations).every(v=>v===0));
return{schema:"p196.remaining28-source03.author-program-checks.v1",status:"PASS",checks,check_count:checks.length,regions:Object.values(x.programs).reduce((n,p)=>n+p.delta.body.edits.length,0),scope:"Exact source and identity derivative only; all prior source/program review is retained without proof execution."};
}
