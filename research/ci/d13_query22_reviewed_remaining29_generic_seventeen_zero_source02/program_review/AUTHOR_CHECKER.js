function checkGeneric17ZeroPrograms(data){
 const {programs,config:cfg,baseline_config:old,source_records,baseline_source_records,targets,baseline_targets,staged_map,baseline_staged_map,context}=data;
 const hash=eval("("+load("p196_hash_utf8_function")+")"),git=eval("("+load("n34:GIT_BLOB_SHA1_SOURCE")+")"),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 const ck=(label,value)=>{checks.push({label,pass:!!value});if(!value)throw Object.assign(Error(label),{checks});};
 const defs=s=>{const ms=[...s.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.indexOf("\nif __name__",m.index)>=0?s.indexOf("\nif __name__",m.index):s.length)]));};
 for(const[role,v]of Object.entries(programs)){
  ck(role+" baseline identity",git(v.baseline.text)===v.baseline.pin.blob&&hash(v.baseline.text).sha256===v.baseline.pin.sha256);
  ck(role+" current identity",git(v.current.text)===v.current.pin.blob&&hash(v.current.text).sha256===v.current.pin.sha256);
  let f=v.baseline.text;for(const e of v.delta.body.edits){ck(role+" exact edit "+e.index,f.slice(e.index,e.index+e.old.length)===e.old);f=f.slice(0,e.index)+e.new+f.slice(e.index+e.old.length);}
  ck(role+" whole forward",f===v.current.text);let b=v.current.text;for(const e of v.delta.body.edits.slice().reverse()){ck(role+" exact inverse "+e.index,b.slice(e.index,e.index+e.new.length)===e.new);b=b.slice(0,e.index)+e.old+b.slice(e.index+e.new.length);}ck(role+" whole inverse",b===v.baseline.text);
  ck(role+" exact new program path",v.current.pin.path===v.baseline.pin.path.replace(old.package,cfg.package));
  ck(role+" no stale current cohort string",!v.current.text.includes(old.output_prefix)&&!v.current.text.includes(old.package)&&!v.current.text.includes(old.guard));
 }
 ck("exact29 order preserved",source_records.targets.length===29&&same(source_records.source_order,baseline_source_records.source_order));
 ck("all44 imported endpoint selectors preserved",source_records.targets.reduce((n,r)=>n+r.endpoints.length,0)===44&&source_records.targets.every((r,i)=>same(r.endpoints,baseline_source_records.targets[i].endpoints)));
 for(let j=1;j<29;j++)ck("literal later source/audit/peer record "+j,same(source_records.targets[j],baseline_source_records.targets[j]));
 ck("first source exact one-byte repaired identity",source_records.targets[0].source.blob==="db3829149a545a21efc0bc444120ccf7793e3491"&&source_records.targets[0].source.sha256==="1852afa93581d04e76ef8ea5b81e47b9db638ee923713677713a2bcb82cb3c6f"&&source_records.targets[0].source.bytes===28183);
 ck("first audit and imports literal",same(source_records.targets[0].audit,baseline_source_records.targets[0].audit)&&same(source_records.targets[0].imports,baseline_source_records.targets[0].imports));
 ck("first source Root peer bound",source_records.targets[0].source_peer.blob==="8bab118e5b05ac714058413ae1c44de03f0141f3");
 ck("selected425 unchanged",context.blob==="e9547fa087a790f8683c0e31f2db2e126907dfb4"&&cfg.accepted_modules===425&&cfg.accepted_files===1030);
 ck("all1059 staged keys unchanged",same(Object.keys(staged_map),Object.keys(baseline_staged_map))&&Object.keys(staged_map).length===1059);
 const changed=Object.keys(staged_map).filter(k=>!same(staged_map[k],baseline_staged_map[k]));
 ck("only repaired first-source staged dictionary changed",same(changed,[targets[source_records.source_order[0]].source]));
 ck("all29 target map keys unchanged",same(Object.keys(targets),Object.keys(baseline_targets))&&Object.keys(targets).length===29);
 for(const n of source_records.source_order.slice(1))ck("literal target map "+n,same(targets[n],baseline_targets[n]));
 ck("exact238 accepted imports unchanged",cfg.reachable_accepted===238);
 for(const role of ["wrapper","gate"]){const before=defs(programs[role].baseline.text),after=defs(programs[role].current.text);ck(role+" all function names preserved",same(Object.keys(before),Object.keys(after)));for(const name of Object.keys(before)){if(role==="gate"&&name==="main")continue;ck(role+" literal complete function "+name,before[name]===after[name]);}}
 for(const role of ["selected_hosted_helper","selected_adjacent_helper"]){const a=defs(programs[role].baseline.text),b=defs(programs[role].current.text);ck(role+" literal original validation body",a.validate_and_copy_original===b.validate_and_copy_original);}
 const ph=programs.publication_helper.current.pin.sha256;for(const role of ["wrapper","gate","report"])ck(role+" exact current publication-helper hash",programs[role].current.text.includes(ph)&&!programs[role].current.text.includes(programs.publication_helper.baseline.pin.sha256));
 ck("gate first source constant exact",programs.gate.current.text.includes(source_records.targets[0].source.sha256)&&!programs.gate.current.text.includes(baseline_source_records.targets[0].source.sha256));
 ck("operative strict caller status preserved",programs.gate.current.text.includes("PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT"));
 return{schema:"p196.remaining29-generic17zero-source02.author-program-checks.v1",status:"PASS",check_count:checks.length,checks,regions:Object.values(programs).reduce((n,v)=>n+v.delta.body.edits.length,0),operations:{original:0,helper_body:0,compiler:0,replay:0,audit:0,ref:0}};
}