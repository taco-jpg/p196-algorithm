function checkRequired10ControlAttachments(load){
 const checks=[],ck=(label,pass)=>checks.push({label,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const c=load("required10_new_caller"),cfg=load("required10_config"),i=load("required10_input"),e=load("required10_new_envelope"),w=load("required10_new_workflow_text"),m=load("required10_new_manifest_lines");
 const engine=eval("("+load("required10_json_engine_text")+")")();
 ck("envelope exact forward",eq(engine.apply(load("required10_base_envelope"),load("required10_envelope_delta")),e));
 ck("envelope exact inverse",JSON.stringify(engine.apply(e,load("required10_envelope_delta"),true),null,2)+"\n"===load("required10_base_envelope_text"));
 ck("envelope exact caller identity",e.source_pins.blob===load("required10_new_caller_identity").blob&&e.source_pins.sha256===load("required10_new_caller_identity").sha256&&e.source_pins.bytes===load("required10_new_caller_identity").bytes);
 ck("envelope exact10/12",e.target_order.length===10&&e.endpoint_audit_count===12&&eq(e.target_order,c.target_order));
 ck("envelope identity and fresh guard",e.status===cfg.envelope_status&&e.native_guard===cfg.guard&&e.branch===cfg.branch);
 ck("envelope helper exact",["blob","sha256","bytes"].every(k=>e.publication_helper[k]===i.programs.publication_helper.current.pin[k]));
 ck("envelope outside caller public map",!(e.repository_path in c.public_files));
 ck("envelope inventory exact74b2",e.inventory_blob===i.metadata.SOURCE_INVENTORY.current.pin.blob);
 const edits=load("required10_workflow_delta").edits;let f=load("required10_base_workflow_text");
 for(const [index,r]of edits.entries()){ck("workflow region"+index+" old bytes",f.slice(r.start,r.start+r.old.length)===r.old);f=f.slice(0,r.start)+r.new+f.slice(r.start+r.old.length);}
 ck("workflow exact forward",f===w);
 for(const r of [...edits].reverse()){if(f.slice(r.start,r.start+r.new.length)!==r.new)throw Error("workflow inverse region");f=f.slice(0,r.start)+r.old+f.slice(r.start+r.new.length);}
 ck("workflow exact inverse",f===load("required10_base_workflow_text"));
 const indent=s=>s.replace(/\n$/,"").split("\n").map(x=>"          "+x).join("\n")+"\n";
 ck("whole current checkout embedded literally",w.includes(indent(load("required10_new_checkout_text"))));
 ck("whole reviewed publication preflight embedded literally",w.includes(indent(i.programs.publication_preflight.current.text)));
 ck("workflow pins caller/envelope/manifest/checkout",["required10_new_caller","required10_new_envelope","required10_new_manifest","required10_new_checkout"].every(k=>w.includes(load(k+"_identity").sha256)));
 ck("workflow exact gate delta path and digest",w.includes('root/"deltas/gate.json"')&&w.includes(i.programs.gate.delta_pin.sha256)&&!w.includes('root/"deltas/GATE.json"'));
 ck("workflow report/publisher pins",w.includes(i.programs.report.current.pin.sha256)&&w.includes(i.programs.publisher.current.pin.sha256));
 ck("workflow time limits unchanged",w.includes("timeout-minutes: 165")&&w.includes("timeout-minutes: 155")&&w.includes("timeout-minutes: 10"));
 ck("workflow memory/thread controls unchanged",w.includes('LEAN_NUM_THREADS: "1"')&&w.includes("ulimit -v 8388608"));
 ck("workflow fresh branch and sparse depth48",w.includes(cfg.branch)&&w.includes("--depth=48")&&w.includes('rev-list --count HEAD)" = 48'));
 ck("workflow cleanup always",w.includes("name: Remove checkout credentials")&&w.includes('git config --local --unset-all http.https://github.com/.extraheader || true'));
 ck("manifest sorted unique",eq(m,[...new Set(m)].sort()));
 ck("manifest every current public path",Object.keys(c.public_files).every(p=>m.includes("/"+p)));
 ck("manifest exact required paths",load("required10_manifest_recipe").required.every(p=>m.includes(p)));
 ck("manifest bounded2MiB",load("required10_new_manifest_identity").bytes<=2*1024**2);
 ck("manifest path grammar",m.every(p=>p.startsWith("/")&&!p.startsWith("//")&&!p.split("/").includes("..")&&!p.includes("\\")&&(p==="/"+cfg.report_prefix+"/**"||/^\/[A-Za-z0-9_./-]+$/.test(p))));
 ck("caller creation only one",load("required10_mutation_journal").filter(x=>x.key==="required10_new_caller"&&x.kind==="CREATE_WHOLE_DOCUMENTARY_WITH_BOUNDED_READBACK").length===1);
 ck("caller saved bounded fragments",load("required10_new_caller_parts").every(p=>p.bytes<=760000)&&load("required10_new_caller_parts").reduce((n,p)=>n+p.bytes,0)===load("required10_new_caller_identity").bytes);
 ck("caller delta bounded fragments",load("required10_caller_delta_parts").every(p=>p.bytes<=760000)&&load("required10_caller_delta_parts").reduce((n,p)=>n+p.bytes,0)===load("required10_caller_delta_identity").bytes);
 return{schema:"p196.required10.control-attachment-author-checks.v1",checks,count:checks.length,pass:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),reused_core_checks:179,old_program_source_or_proof_replay:0,workflow_shell_or_native_invocations:0};
}