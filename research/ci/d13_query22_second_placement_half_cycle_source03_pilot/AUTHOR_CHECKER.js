function checkHalfCycle03(b,M,P,ds,oldPeer,sourcePeer,parent,H,G){
 const out=[],ok=(name,p,e)=>out.push({name,pass:!!p,evidence:e}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),cp=x=>JSON.parse(JSON.stringify(x)),raw=x=>JSON.stringify(x,null,2)+"\n";
 const id=(t,p)=>{const h=H(t);return G(t)===p.blob&&h.sha256===p.sha256&&h.bytes===p.bytes;};
 ok("eight programs and26 regions",Object.keys(P.programs).length===8&&P.region_count===26,P.region_count);
 for(const [n,p]of Object.entries(P.programs)){
  ok(n+" baseline identity",id(p.baseline_text,p.baseline)&&p.baseline_text===b.programs[n].text,p.baseline);
  ok(n+" current identity",id(p.text,p.current),p.current);
  let f=p.baseline_text;for(const r of p.delta.regions){if(f.slice(r.index,r.index+r.old.length)!==r.old)throw Error(n+" forward operand");f=f.slice(0,r.index)+r.new+f.slice(r.index+r.old.length);}
  let inv=p.text;for(const r of [...p.delta.regions].reverse()){if(inv.slice(r.index,r.index+r.new.length)!==r.new)throw Error(n+" inverse operand");inv=inv.slice(0,r.index)+r.old+inv.slice(r.index+r.new.length);}
  ok(n+" complete forward/inverse",f===p.text&&inv===p.baseline_text,p.delta.region_count);
  ok(n+" fresh path",p.current.path.startsWith(M.config.package+"/"),p.current.path);
 }
 ok("prior independent74 reused",oldPeer.fresh_predicates===74&&oldPeer.failed===0&&oldPeer.input.blob==="fb8376b5c792c12c45481e6d33705f1e24f1b6bc","old matrix not executed");
 const w=P.programs.wrapper,oi=w.baseline_text.search(/^def /m),ni=w.text.search(/^def /m);
 ok("entire wrapper restore/public/history consumer literal",w.text.slice(ni)===w.baseline_text.slice(oi),"all functions and original dispatches");
 ok("wrapper only3 top-level helper hashes",w.delta.regions.length===3&&w.delta.regions.every(r=>r.index<ni),w.delta.regions.map(r=>r.label));
 const funcs=t=>{const ms=[...t.matchAll(/^def\s+(\w+)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],t.slice(m.index,i+1<ms.length?ms[i+1].index:t.length)]));};
 const og=funcs(P.programs.gate.baseline_text),ng=funcs(P.programs.gate.text);
 ok("same12 gate functions",eq(Object.keys(og),Object.keys(ng))&&Object.keys(og).length===12,Object.keys(og));
 for(const n of Object.keys(og).filter(n=>n!=="main"))ok("literal gate "+n,og[n]===ng[n],"whole function");
 const ph=P.programs.publication_helper,cls=t=>{const i=t.indexOf("class Inputs");const tail=t.slice(i);const j=tail.slice(1).search(/^(?:def |class )/m);return j<0?tail:tail.slice(0,j+1);};
 ok("publication Inputs whole class literal",cls(ph.text)===cls(ph.baseline_text)&&cls(ph.text).startsWith("class Inputs"),"strict original consumer");
 ok("publication only3 identity bindings",eq(ph.delta.regions.map(r=>r.label),["current envelope status","current guard","current source03 inventory"]),ph.delta.regions);
 const gate=P.programs.gate.text;
 ok("strict flags and CPU1200/AS8GiB",gate.includes("'-DwarningAsError=true'")&&gate.includes("resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))")&&gate.includes("resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))"),"literal run/run_targets proved above");
 ok("allowed axioms literal",gate.includes("ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}"),"same policy");
 ok("producer emits1",ph.text.includes('"selected_count": 1')&&ph.text.includes("len(order) == 1 and len(set(order)) == 1"),"one target");
 ok("single audit cap literal",ph.text.includes('value["endpoint_audit_count"] == 1')&&ph.text.includes('sum(len(pins["targets"][n]["endpoints"]) for n in selections) == 1'),"one audit");
 ok("inventory in helper and preflight",ph.text.includes(M.pins.INVENTORY.blob)&&P.programs.publication_preflight.text.includes(M.pins.INVENTORY.blob),M.pins.INVENTORY);
 ok("publisher SHA propagated",["wrapper","gate","report"].every(n=>P.programs[n].text.includes(ph.current.sha256)),ph.current.sha256);
 ok("selective helper hashes propagated",w.text.includes(P.programs.selected_hosted_helper.current.sha256)&&w.text.includes(P.programs.selected_adjacent_helper.current.sha256),"two exact constants");
 ok("fresh envelope identities",P.envelope_status==="BOUND_EXACT_SECOND_PLACEMENT_HALF_CYCLE_SOURCE03_PILOT_CALLER"&&["publication_helper","publication_preflight","report"].every(n=>P.programs[n].text.includes(P.envelope_status)&&P.programs[n].text.includes(M.config.guard)),P.envelope_status);
 for(const name of Object.keys(M.current)){
  ok(name+" current JSON identity",id(raw(M.current[name]),M.pins[name]),M.pins[name]);
  let x=cp(M.old[name]);const d=ds[name];
  function apply(inverse){for(const o of inverse?[...d.operations].reverse():d.operations){const a=inverse?o.new:o.old,z=inverse?o.old:o.new;if(!o.path.length){if(!eq(x,a))throw Error(name+" root operand");x=cp(z);continue;}let q=x;for(const k of o.path.slice(0,-1))q=q[k];const k=o.path.at(-1);if(!eq(q[k],a))throw Error(name+" JSON operand");q[k]=cp(z);}}
  apply(false);ok(name+" whole forward",eq(x,M.current[name]),d.operation_count);apply(true);ok(name+" whole inverse",eq(x,M.old[name]),"key order preserved");
 }
 const r=M.records[0],old=b.records[0],n=r.module,c=M.current.IMPORT_CLOSURE,oc=M.old.IMPORT_CLOSURE;
 ok("one unchanged module/order",M.records.length===1&&eq(M.current.SOURCE_RECORDS.source_order,b.targets.source_order)&&eq(M.current.TARGET_SPEC.source_order,b.targets.source_order),n);
 ok("exact SOURCE03",r.source.blob==="26b743e31ec6e9956dab0e64880f04978170c996"&&r.source.sha256==="3b0877a58023b08d094d9705108dc96f033cc46ea883f891e4f278d50db9f74c"&&r.source.bytes===7622,r.source);
 ok("same3 imports",eq(r.imports,old.imports)&&r.imports.length===3,r.imports);
 ok("audit namespace/selectors literal",eq(r.endpoints,old.endpoints)&&r.audit_namespace===old.audit_namespace&&r.audit_format===old.audit_format,r.endpoints);
 ok("audit identity unchanged",["blob","sha256","bytes"].every(k=>r.audit[k]===old.audit[k]),r.audit);
 const t=M.current.TARGET_SPEC.targets[n];
 ok("target source binding",t.source_blob===r.source.blob&&t.source_sha256===r.source.sha256&&t.source_bytes===r.source.bytes,r.source);
 ok("gate sole source SHA",gate.includes('"'+n+'": "'+r.source.sha256+'"')&&!gate.includes(old.source.sha256),"one changed target");
 ok("gate endpoints literal",gate.includes(JSON.stringify({[n]:r.endpoints},null,2)),"same audit");
 ok("focused source56 bound",r.source_peer.blob==="8c11d6cbafac1982b479219d5328833bdf69d422"&&sourcePeer.source.blob===r.source.blob&&sourcePeer.checks.first_executed===56,"source review not rerun");
 ok("source native pending",r.native_acceptance===false&&r.source_status==="INDEPENDENT_SOURCE_API_PASS_ROOT_ADOPTED_NATIVE_PENDING",r.source_status);
 ok("inventory/spec current record",eq(M.current.INVENTORY.records,M.records)&&M.current.TARGET_SPEC.source_records.blob===M.pins.SOURCE_RECORDS.blob&&M.current.INVENTORY.source_records.blob===M.pins.SOURCE_RECORDS.blob,M.pins.SOURCE_RECORDS);
 const f=M.current.STAGED_FILES.files,of=M.old.STAGED_FILES.files,path=b.metadata.target_source_path;
 ok("same1057 flat-map keys",Object.keys(f).length===1057&&eq(Object.keys(f),Object.keys(of)),1057);
 ok("only one source map value changed",Object.entries(of).filter(([k])=>k!==path).every(([k,v])=>eq(f[k],v))&&eq(f[path],{sha256:r.source.sha256,bytes:r.source.bytes}),path);
 ok("all map values exact two-field",Object.values(f).every(v=>eq(Object.keys(v),["sha256","bytes"])),"strict wrapper schema");
 ok("outer staged wrapper counts retained",M.current.STAGED_FILES.accepted_files===1056&&M.current.STAGED_FILES.new_source_files===1&&M.current.STAGED_FILES.total_files===1057,"document wrapper distinct from caller flat map");
 ok("143 accepted dependencies literal",c.accepted_project_dependencies.length===143&&eq(c.accepted_project_dependencies,oc.accepted_project_dependencies),"saved closure");
 ok("244 ordered edges literal",c.edges.length===244&&eq(c.edges,oc.edges),"241 accepted and3 target");
 ok("ten toolchain roots literal",c.toolchain_roots.length===10&&eq(c.toolchain_roots,oc.toolchain_roots),"saved closure");
 ok("all closure counts literal",eq(c.counts,oc.counts)&&c.expected_staged_files===1057,c.counts);
 for(const field of ["selected_context","canonical_context","root_admission"])ok("fixed identity "+field,["blob","sha256","bytes"].every(k=>M.config[field][k]===b.config[field][k]),M.config[field]);
 ok("context SHA in wrapper and gate fixed",w.text.includes(b.config.selected_context.sha256)&&gate.includes(b.config.selected_context.sha256),"fixed438/435 basis, global authority unchanged");
 ok("exact canonical receipt parent",parent.sha===M.config.parent&&parent.tree.sha===M.config.parent_tree&&M.config.parent==="8adf0e41f8558f7b9211ece2019266964dfe1270",{commit:parent.sha,tree:parent.tree.sha});
 ok("one target/one audit config",M.config.target_count===1&&M.config.audit_count===1,"1/1");
 ok("no native or dependency compile authority",M.config.native_authority===false&&M.config.dependency_compilation_permitted===false,"preparation only");
 ok("no consumer/caller/native operation",P.body_execution===false&&M.native_calls===0&&M.consumer_calls===0&&M.caller_operations===0,"author constructor only");
 return{schema:"p196.halfcycle-source03-program-author-checks.v1",status:out.every(x=>x.pass)?"PASS":"FAIL",checks:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass),rows:out,scope:"Only exact SOURCE03 source/metadata and26 program identity regions; prior74 program and56 source checks reused.",operations:{consumer:0,compiler:0,native:0,caller:0,original:0,ref:0}};
}