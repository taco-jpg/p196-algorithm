function checkRemaining33Concrete(I){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[],a=(name,ok,detail=null)=>checks.push({name,ok,detail});
 const c=I.caller,old=I.baseline,ctx=I.context,records=I.records,ps=I.programs;
 a("operative status",c.status==="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT");
 a("branch and parent",c.branch===I.config.branch&&c.parent_commit===I.config.parent);
 a("original ancestry identity unchanged",c.original_source_commit===old.original_source_commit);
 a("all old public pins literal",Object.entries(old.public_files).every(([k,v])=>eq(v,c.public_files[k])),Object.keys(old.public_files).length);
 a("old35 copy groups literal",eq(c.accepted_after322_groups.slice(0,35),old.accepted_after322_groups));
 a("exact admitted module map",eq(c.modules,ctx.modules)&&Object.keys(c.modules).length===421&&c.verified_dependency_count===421);
 const files=JSON.parse(JSON.stringify(ctx.files));
 for(const n of c.target_order){const r=c.targets[n];a("new source disjoint:"+n,!Object.hasOwn(files,r.source)&&!Object.hasOwn(c.modules,n));files[r.source]={sha256:r.source_sha256,bytes:r.source_bytes};}
 a("exact1022+33 staging map",Object.keys(ctx.files).length===1022&&Object.keys(files).length===1055&&eq(files,c.files));
 a("exact33 order",eq(c.target_order,records.source_order)&&c.target_order.length===33&&new Set(c.target_order).size===33);
 a("exact52 endpoint total",c.target_order.reduce((n,m)=>n+c.targets[m].endpoints.length,0)===52);
 a("exact234 accepted closure",eq(c.target_reachable_project_dependencies,I.graph.reachable_accepted)&&c.target_reachable_project_dependency_count===234);
 a("all59 ordered edges",I.graph.direct_edges.length===59&&I.graph.forward_edges.length===0&&I.graph.unknown.length===0);
 a("all old policy flags",c.dependency_compilation_permitted===false&&c.dependency_replay_repeated===false&&c.main_mutation_permitted===false);
 a("both original unknown attempts literal",eq(c.interrupted_native_attempts,old.interrupted_native_attempts)&&c.interrupted_native_attempts.length===2);
 a("compiler/checker identities unchanged",c.expected_compiler_sha256===old.expected_compiler_sha256&&c.expected_checker_sha256===old.expected_checker_sha256&&c.checker_source_commit===old.checker_source_commit);
 a("program pins",eq(c.restoration_helper,ps.wrapper.current.pin)&&eq(c.publication_helper,ps.publication_helper.current.pin)&&c.controller_sha256===ps.gate.current.pin.sha256);
 a("group36 exact pilot",c.accepted_after322_groups.length===36&&eq(c.accepted_after322_groups[35],I.pilot_group));
 a("pilot helper and envelope full dictionary equality",eq(c.original_pilot_ninth_inputs_api,I.pilot_group.original_publication_helper)&&eq(c.original_pilot_ninth_caller_envelope,I.pilot_group.original_caller_envelope));
 function pub(pin,label){a("public:"+label,!!pin&&typeof pin.path==="string"&&eq(c.public_files[pin.path],{sha256:pin.sha256,bytes:pin.bytes}),pin?.path??null);}
 for(const group of c.accepted_after322_groups){for(const [k,p]of Object.entries(group.records))pub(p,group.label+".record."+k);for(let j=0;j<group.evidence.length;j++)pub(group.evidence[j],group.label+".evidence."+j);for(const [n,p]of Object.entries(group.pairs)){pub(p.source,group.label+".source."+n);pub(p.encoded_object,group.label+".object."+n);}a("group module/pair keys:"+group.label,eq([...group.modules].sort(),Object.keys(group.pairs).sort()));}
 const direct=[...I.programs.wrapper.current.text.matchAll(/public\(c((?:\['[A-Za-z0-9_]+'\])+)\)/g)];
 for(const m of direct){const keys=[...m[1].matchAll(/\['([^']+)'\]/g)].map(x=>x[1]);let v=c;for(const k of keys)v=v[k];pub(v,keys.join("."));}
 for(const n of c.target_order){const r=c.targets[n];pub({path:r.public_source_path,sha256:r.source_sha256,bytes:r.source_bytes},"target:"+n);}
 a("envelope external",!Object.hasOwn(c.public_files,I.envelope.repository_path));
 a("envelope33/52 and inventory",eq(I.envelope.target_order,c.target_order)&&I.envelope.endpoint_audit_count===52&&I.envelope.inventory_blob===I.inventory_pin.blob);
 a("envelope current helper",["blob","sha256","bytes"].every(k=>I.envelope.publication_helper[k]===c.publication_helper[k]));
 a("report actual helper identity",ps.report.current.text.includes(c.publication_helper.sha256));
 a("current audit52 binders",ps.publication_helper.current.text.includes('in selections) == 52')&&ps.publication_preflight.current.text.includes('envelope["endpoint_audit_count"] == 52'));
 a("actual gate delta workflow",I.workflow.includes('digest(root/"deltas/GATE.json")=="'+ps.gate.delta.pin.sha256+'"'));
 a("all current public paths sparse",Object.keys(c.public_files).every(k=>I.manifest.has("/"+k)));
 for(const key of ["selected_hosted_dual_copy","selected_hosted_adjacent_copy"]){a("historical projection literal:"+key,eq(c[key].projection,old[key].projection));a("new outer421:"+key,eq(c[key].outer_context,c.accepted_context));}
 return{schema:"p196.remaining33-concrete-author-checks.v1",status:checks.every(x=>x.ok)?"PASS":"FAIL",checks,check_count:checks.length,failures:checks.filter(x=>!x.ok),native_helper_invocations:0,proof_invocations:0,original_requests:0,caller_range_requests:0};
}