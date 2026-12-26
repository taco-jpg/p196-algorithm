function(input,pinOf){
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),p3=p=>({blob:p.blob,sha256:p.sha256,bytes:p.bytes}),ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
const d=JSON.parse(input.delta.raw),cut=JSON.parse(input.cut.raw),h=input.hydrator.raw,m=JSON.parse(input.manifest.raw),r=JSON.parse(input.registry.raw);
const groups=Object.fromEntries(Object.entries(cut.groups).map(([n,g])=>[n,[g.target_count,g.endpoint_symbols]]));
ck("group.scope",eq(groups,{history:[6,11],earlier_clock:[2,4],finite_rows:[3,7],selectors:[2,6]}));
const targetNames=Object.values(cut.groups).flatMap(g=>g.target_order);
ck("target.union",targetNames.length===13&&new Set(targetNames).size===13&&Object.keys(cut.targets).length===13);
ck("endpoint.union",Object.values(cut.groups).reduce((n,g)=>n+g.endpoint_symbols,0)===28);
ck("new.target.excludes.accepted",targetNames.every(n=>!r.pairs.some(p=>p.module===n)));
ck("predecessor.input.only",r.pairs.some(p=>p.module==="P196.Actual196OverflowPredecessor")&&!targetNames.includes("P196.Actual196OverflowPredecessor"));
let totalGroups=0,totalEdits=0,totalUnchanged=0;
const spans=s=>{const a=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(a.map((x,i)=>[x[1],s.slice(x.index,a[i+1]?.index??s.length)]));};
for(const name of ["controller","collector","bootstrap"]){
 const before=input[name+"_old"].raw,after=input[name].raw,record=d.files[name];
 ck("identity.old:"+name,eq(p3(pinOf(before)),p3(record.baseline)));
 ck("identity.current:"+name,eq(p3(pinOf(after)),p3(record.current)));
 let work=before;
 for(const g of record.groups){totalGroups++;totalEdits+=g.occurrences;const offsets=[];for(let at=0;(at=work.indexOf(g.before,at))>=0;at+=g.before.length)offsets.push(at);ck("forward.offsets:"+name+":"+g.id,eq(offsets,g.working_before_offsets)&&offsets.length===g.occurrences);ck("after.offsets:"+name+":"+g.id,eq(g.working_after_offsets,offsets.map((j,i)=>j+i*(g.after.length-g.before.length))));work=work.split(g.before).join(g.after);}
 ck("complete.forward:"+name,work===after);
 for(const g of [...record.groups].reverse())for(const at of [...g.working_after_offsets].reverse()){ck("reverse.literal:"+name+":"+g.id+":"+at,work.slice(at,at+g.after.length)===g.after);work=work.slice(0,at)+g.before+work.slice(at+g.after.length);}
 ck("complete.reverse:"+name,work===before);
 const a=spans(before),b=spans(after);ck("function.names:"+name,eq(Object.keys(a),Object.keys(b)));
 for(const fn of record.unchanged_functions){ck("unchanged.function:"+name+":"+fn,a[fn]===b[fn]);totalUnchanged++;}
 ck("changed.functions:"+name,eq(Object.keys(a).filter(k=>a[k]!==b[k]),record.changed_functions));
 ck("no.stale.scope:"+name,!/\b139\b|\b278\b|72297887|history03|all139_|all278_|accepted139/.test(after));
 const oldGuards=before.split("\n").filter(x=>/__debug__|Assertions must|GITHUB_RUN_ATTEMPT|proof_invocations|accepted_proof_rebuilds|transport_|cpu_seconds|wall_seconds|address_space_bytes|threads|MIN_FREE_BYTES|MIN_INITIAL_FREE|suppress|sorry|native_decide|unsafe|lean4checker|check_axioms|check_same|emit_json|strict_limits|REPORT_RELATIVE_PATH/.test(x));
 const newGuards=after.split("\n").filter(x=>/__debug__|Assertions must|GITHUB_RUN_ATTEMPT|proof_invocations|accepted_proof_rebuilds|transport_|cpu_seconds|wall_seconds|address_space_bytes|threads|MIN_FREE_BYTES|MIN_INITIAL_FREE|suppress|sorry|native_decide|unsafe|lean4checker|check_axioms|check_same|emit_json|strict_limits|REPORT_RELATIVE_PATH/.test(x));
 ck("strict.transport.report.lines:"+name,eq(oldGuards.map(t=>t.replace('master["accepted_input_count"] == 139','master["accepted_input_count"] == 140')),newGuards),{unchanged_guard_semantics_lines:oldGuards.length,accepted_count_on_same_line_explicitly_changed: name==="collector"});
}
ck("total.delta",totalGroups===17&&totalEdits===53&&totalUnchanged===24&&eq(d.totals,{groups:17,occurrences:53,unchanged_functions:24}));
const c=input.controller.raw,x=input.collector.raw,b=input.bootstrap.raw;
const snippets=[
["controller.groups",c,"GROUPS={'history':(6,11),'earlier_clock':(2,4),'finite_rows':(3,7),'selectors':(2,6)}"],
["collector.groups",x,'GROUPS = {"history": (6, 11), "earlier_clock": (2, 4), "finite_rows": (3, 7), "selectors": (2, 6)}'],
["bootstrap.groups",b,'GROUPS={"history":(6,11),"earlier_clock":(2,4),"finite_rows":(3,7),"selectors":(2,6)}'],
["controller.count",c,"assert len(plan['modules'])==140"],
["controller.registry",c,"assert registry['count']==140 and len(expected)==140 and expected==actual"],
["controller.flags",c,"all140_inputs_bound_to_root_registry=True,all280_readonly_inputs_verified=True"],
["collector.registry",x,'assert registry["count"] == 140 and len(expected) == 140 and expected == current'],
["collector.classifier",x,"assert len(accepted_payload_paths) == 280"],
["collector.input.flag",x,'assert master["all140_inputs_bound_to_root_registry"] is True'],
["collector.member.flag",x,'assert master["all280_readonly_inputs_verified"] is True'],
["bootstrap.registry",b,'REGISTRY="'+input.registry.pin.sha256+'"'],
["bootstrap.controller",b,'CONTROLLER="'+input.controller.pin.sha256+'"'],
["bootstrap.names",b,"assert len(names)==13"],
["bootstrap.aggregate",b,'assert pins["new_targets"]==13 and pins["endpoint_symbols"]==28'],
["bootstrap.dependency",b,'assert result["dependency_pairs"]==140'],
["bootstrap.members",b,'assert len(result["members"])==result["member_count"]==280'],
["bootstrap.raw",b,'assert result["raw_member_bytes"]==73743076'],
["bootstrap.helper",b,'ROOT/"hydrate_actual196_a0_history140.py",pins["hydrator_sha256"]'],
["bootstrap.manifest",b,'result=hydrator.hydrate(controls/"actual196_a0_history140_manifest.json",'],
["bootstrap.capacity",b,"assert shutil.disk_usage(host).free>=4*73743076+64*1024**2"],
["helper.pairs",h,"INPUT_PAIRS=140\n"],["helper.members",h,"INPUT_MEMBERS=280\n"],["helper.raw",h,"TOTAL_RAW_MEMBER_BYTES=73743076\n"]
];
for(const[id,raw,s]of snippets)ck("source.contract:"+id,raw.includes(s));
ck("manifest.registry",m.registry.blob===input.registry.pin.blob&&m.registry.sha256===input.registry.pin.sha256&&m.registry.bytes===input.registry.pin.bytes);
ck("manifest.counts",m.input_pairs===140&&m.input_members===280&&m.input_raw_bytes===73743076);
ck("four.arguments",b.includes('controls/"ACCEPTED_PAIR_REGISTRY.json",\n                                host/"accepted_inputs",host/"hydration-receipt.json")')&&h.includes("def hydrate(manifest_path,registry_path,destination,receipt_path):"));
ck("single.hydration",(b.match(/result=hydrator\.hydrate\(/g)||[]).length===1);
ck("single.controller.execution",(b.match(/process=subprocess\.run\(command,/g)||[]).length===1&&b.includes('command=[sys.executable,str(controls/"strict_registry_gate.py"),group]'));
ck("guard.no.relaxation",c.includes("raw_source_forbidden_tokens")||c.includes("native_decide"));
ck("fixed.parent",cut.parent.commit==="48d2571200401d66469ed7a15aa23c3905d15aac"&&cut.parent.root_tree==="7721345384f160444fae0f6ea2f959d091eea3e5");
return{schema:"p196.actual196-a0-history04.runtime-author-data-audit.v1",status:checks.every(x=>x.pass)?"PASS_DATA_ONLY":"FINDINGS",checks:checks.length,passed:checks.filter(x=>x.pass).length,findings:checks.filter(x=>!x.pass),records:checks,scope:{input_pairs:140,members:280,raw_bytes:73743076,targets:13,prints:28,groups,unchanged_functions:24,source_groups:17,replacement_occurrences:53,python_or_ast_invocation:0,proof_invocation:0,accepted_binary_decode:0,accepted_rebuild:0,original_rerun:0,activation:0}};
}
