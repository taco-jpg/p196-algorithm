function checkSource03Programs(input,hash){
 const checks=[];const ok=(name,value,detail=null)=>{checks.push({name,pass:!!value,detail});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const cur=input.source_records.current,old=input.source_records.baseline,cfg=input.configuration;
 ok("42 exact ordered targets",cur.targets.length===42&&eq(cur.source_order,old.source_order)&&eq(input.target_order,cur.source_order));
 ok("72 exact endpoint selectors",cur.targets.reduce((n,x)=>n+x.endpoints.length,0)===72);
 ok("41 complete later records literal",eq(cur.targets.slice(1),old.targets.slice(1)));
 ok("first import list literal and actual",eq(cur.targets[0].imports,old.targets[0].imports)&&eq(cur.targets[0].imports,input.source03.actual_imports));
 ok("first audit and endpoint lists literal",eq(cur.targets[0].audit,old.targets[0].audit)&&eq(cur.targets[0].endpoints,old.targets[0].endpoints));
 ok("source03 exact binding",eq(cur.targets[0].source,input.source03.source));
 ok("independent source peer pending native",input.source03.root_peer_status==="PASS_SOURCE_ONLY_NATIVE_PENDING");
 ok("old outcome is closed zero credit",input.closed_control02.counts.log===1&&input.closed_control02.counts.carrier===0&&input.closed_control02.counts.decode===0&&input.closed_control02.accepted_targets.length===0);
 ok("fresh native parent is exact failed receipt",cfg.parent===input.closed_control02.receipt);
 let regionCount=0;
 for(const [key,p]of Object.entries(input.programs)){
  ok(key+" baseline exact",eq(hash(p.baseline_text),{sha256:p.baseline_pin.sha256,bytes:p.baseline_pin.bytes}));
  ok(key+" current exact",eq(hash(p.current_text),{sha256:p.current_pin.sha256,bytes:p.current_pin.bytes}));
  let x=p.baseline_text;
  for(const [i,r]of p.delta.regions.entries()){ok(key+" forward region "+i,x.slice(r.index,r.index+r.before.length)===r.before);x=x.slice(0,r.index)+r.after+x.slice(r.index+r.before.length);}
  ok(key+" complete forward",x===p.current_text);
  for(const [i,r]of [...p.delta.regions].reverse().entries()){ok(key+" inverse region "+i,x.slice(r.index,r.index+r.after.length)===r.after);x=x.slice(0,r.index)+r.before+x.slice(r.index+r.after.length);}
  ok(key+" complete inverse",x===p.baseline_text);regionCount+=p.delta.regions.length;
 }
 ok("eight programs and 22 exact regions",Object.keys(input.programs).length===8&&regionCount===22);
 function fn(s,name){const m=new RegExp("^def "+name+"\\(","m").exec(s);if(!m)throw Error("Missing function "+name);const tail=s.slice(m.index);const n=/\n(?=def )/.exec(tail);return n?tail.slice(0,n.index):tail;}
 const gate=input.programs.gate;
 for(const name of ["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"])ok("literal gate routine "+name,fn(gate.baseline_text,name)===fn(gate.current_text,name));
 function dict(s,start,end){const a=s.indexOf(start);if(a<0)throw Error("Missing dict");return JSON.parse(s.slice(a+start.length,s.indexOf(end,a)).trim());}
 const gateSources=dict(gate.current_text,"TARGET_SOURCE_PINS = ","TARGET_ENDPOINTS = ");
 const gateEndpoints=dict(gate.current_text,"TARGET_ENDPOINTS = ","TARGET_AUDIT_NAMESPACES = ");
 const rest={...input.expected_files};
 for(const [i,module]of input.target_order.entries()){
  const t=input.targets[module],r=cur.targets[i],b=input.baseline_targets[module];
  ok("source mapping "+module,t.source_blob===r.source.blob&&t.source_sha256===r.source.sha256&&t.source_bytes===r.source.bytes&&t.public_source_path===r.source.path);
  ok("gate source "+module,gateSources[module]===r.source.sha256);
  ok("gate audit "+module,eq(gateEndpoints[module],r.endpoints));
  ok("unchanged imports and endpoints "+module,eq(t.imports,b.imports)&&eq(t.endpoints,b.endpoints)&&eq(t.audit,b.audit));
  if(i)ok("literal later target "+module,eq(t,b));
  ok("exact target file "+module,eq(input.expected_files[t.source],{sha256:t.source_sha256,bytes:t.source_bytes}));delete rest[t.source];
 }
 ok("accepted1004 table hash literal",Object.keys(rest).length===1004&&eq(hash(JSON.stringify(rest)),input.accepted_file_table_hash));
 ok("full1046 expected files",Object.keys(input.expected_files).length===1046&&eq(hash(JSON.stringify(input.expected_files)),input.expected_files_hash));
 ok("wrapper1046 and42 literal count",input.programs.wrapper.current_text.includes("len(expected_files) == 1046")&&input.programs.wrapper.current_text.includes("Stage only the42 reviewed suffix sources"));
 const h=input.programs.publication_helper.current_pin.sha256;
 for(const key of ["gate","report","wrapper"])ok(key+" current publication helper hash",input.programs[key].current_text.includes(h));
 ok("wrapper current Dual hash",input.programs.wrapper.current_text.includes(input.programs.selected_hosted_helper.current_pin.sha256));
 ok("wrapper current Adjacent hash",input.programs.wrapper.current_text.includes(input.programs.selected_adjacent_helper.current_pin.sha256));
 for(const key of ["publication_helper","publication_preflight"]){
  ok(key+" exact source record blob",input.programs[key].current_text.includes(input.source_records.current_pin.blob));
  ok(key+" fresh guard",input.programs[key].current_text.includes(cfg.guard));
  ok(key+" exact42 order digest",input.programs[key].current_text.includes("6d5fecef7edbe24befba0ebf45a31253c851b088d5a05235bb68789f187e88d9"));
 }
 ok("Dual operation",input.programs.selected_hosted_helper.current_text.includes(cfg.copy_operation_id));
 ok("Adjacent operation and guard",input.programs.selected_adjacent_helper.current_text.includes(cfg.adjacent_copy_operation_id)&&input.programs.selected_adjacent_helper.current_text.includes(cfg.guard));
 const l=input.unchanged_limits;ok("unchanged native and metadata limits",l.cpu_seconds===1200&&l.wall_seconds===1210&&l.address_space_bytes===8589934592&&l.threads===1&&l.object_limit_bytes===33554432&&l.default_metadata_limit===8388608&&l.default_publication_cap===32&&l.exact_remaining42_publication_cap===42&&l.exact_remaining42_audits===72);
 ok("no operational dispatch",Object.values(input.operations).every(x=>x===0));
 return{schema:"p196.remaining42-source03-program-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_PROGRAMS_FINAL_BINDING_PENDING":"FAIL",check_count:checks.length,checks,failures:checks.filter(x=>!x.pass),programs:8,regions:regionCount,proof_calls:0,helper_calls:0,original_calls:0,native_calls:0,ref_actions:0};
}