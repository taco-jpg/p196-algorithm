function checkNative61StructuralAndIntake(input,H){
  const checks=[];const check=(label,ok,detail=null)=>checks.push({label,ok:!!ok,...(!ok?{detail}: {})});
  const canon=x=>Array.isArray(x)?JSON.stringify(x.map(v=>JSON.parse(canon(v)))):x&&typeof x==="object"?JSON.stringify(Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canon(x[k]))]))):JSON.stringify(x);
  const eq=(a,b)=>canon(a)===canon(b),utf8=s=>unescape(encodeURIComponent(s)).length;
  function identity(label,raw,pin){check(label+":git",H.gitBlobText(raw)===pin.git_blob);check(label+":bytes",utf8(raw)===pin.bytes);check(label+":sha256",H.sha256Text(raw)===pin.sha256);}
  function operations(label,start,ops,end){let v=start;for(let i=0;i<ops.length;i++){const o=ops[i];check(label+":forward-site:"+i,v.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);v=v.slice(0,o.offset_utf16)+o.after+v.slice(o.offset_utf16+o.before.length);}check(label+":forward-whole",v===end);for(let i=ops.length-1;i>=0;i--){const o=ops[i];check(label+":reverse-site:"+i,v.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);v=v.slice(0,o.offset_utf16)+o.before+v.slice(o.offset_utf16+o.after.length);}check(label+":reverse-whole",v===start);}
  for(const [label,v] of Object.entries(input.artifacts))identity(label,v.raw,v.pin);
  const old=input.artifacts.parent_controller.raw,now=input.artifacts.structural_controller.raw;
  const inverse=input.artifacts.structural_inverse.object;
  check("controller-inverse-parent",eq(inverse.parent,input.artifacts.parent_controller.pin));
  check("controller-inverse-current",eq(inverse.current,input.artifacts.structural_controller.pin));
  operations("controller",old,inverse.operations,now);
  check("historical-prefix-exact",old.slice(0,inverse.operations[0].offset_utf16)===now.slice(0,inverse.operations[0].offset_utf16));
  function funcs(raw){const m=[...raw.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)],out=new Map();for(const x of m){const ls=raw.slice(x.index).split("\n"),body=[];for(let i=0;i<ls.length;i++){if(i&&ls[i]&&/^\S/.test(ls[i]))break;body.push(ls[i]);}out.set(x[1],body.join("\n").trimEnd());}return out;}
  const of=funcs(old),nf=funcs(now);
  check("historical-function-count",of.size===161);check("current-function-count",nf.size===168);
  for(const [name,body] of of)check("historical-function-exact:"+name,nf.get(name)===body);
  const newNames=[...nf.keys()].filter(n=>!of.has(n));check("seven-new-function-names",eq(newNames,["original60_terminal_evidence_guard","continuation61_guard","current_main_execution_authority61","offline_history_observation61","verify_current_main_evidence_ancestry61","guard61","main61"]));
  const og=[...old.matchAll(/^([A-Za-z_][A-Za-z0-9_]*)\s*=(?!=).*$/gm)],ng=[...now.matchAll(/^([A-Za-z_][A-Za-z0-9_]*)\s*=(?!=).*$/gm)];
  check("historical-global-count",og.length===761);check("new-global-count",ng.length-og.length===53);
  for(let i=0;i<og.length;i++)check("historical-assignment-line:"+i,og[i][0]===ng[i][0]);
  check("terminal60-helper-exact",nf.get("original60_terminal_evidence_guard")===input.artifacts.terminal60_helper.raw.trimEnd());
  const ancestry=nf.get("verify_current_main_evidence_ancestry61"),br=input.artifacts.bound_report.object;
  check("old60-ancestry-bounds-unchanged",of.get("verify_current_main_evidence_ancestry60").includes("1<=len(prefix)<=512")&&of.get("verify_current_main_evidence_ancestry60").includes("len(records)<=640"));
  check("new61-ancestry-bounds",ancestry.includes("1<=len(prefix)<=640")&&ancestry.includes("1<=len(suffix)<=128")&&ancestry.includes("len(records)<=768"));
  check("bound-report-dimensions",eq(br.before,{prefix:512,suffix:128,total:640})&&eq(br.after,{prefix:640,suffix:128,total:768})&&br.measured_prefix===538&&br.measured_total===657);
  let ancestryBefore=ancestry;for(const o of [...br.operations].reverse()){check("bound-delta-site:"+o.label,ancestryBefore.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);ancestryBefore=ancestryBefore.slice(0,o.offset_utf16)+o.before+ancestryBefore.slice(o.offset_utf16+o.after.length);}
  operations("ancestry-only-two-bounds",ancestryBefore,br.operations,ancestry);
  for(const s of ['prefix[-len(prior60["records"]):]==prior60["records"]','len(prior60["records"])==501','records=prefix+suffix','metadata["sha"]==record["commit"]','[x["sha"] for x in metadata["parents"]]==record["parents"]','records[i+1]["commit"] in record["parents"]','parents==[chain["checkpoint_parent"]]'])
    check("ancestry-required:"+s,ancestry.includes(s));
  const ti=input.artifacts.transport_inverse.object;
  for(const part of ["transport","workflow"]){const p=ti[part];identity(part+"-original",p.before_full,p.original);identity(part+"-current",p.after_full,p.current);operations(part,p.before_full,p.operations,p.after_full);check(part+"-standalone-exact",p.after_full===input.artifacts[part].raw);}
  check("transport-eleven-sites",ti.transport.operations.length===11);check("workflow-one-site",ti.workflow.operations.length===1);
  const authority=nf.get("current_main_execution_authority61");
  const matches=authority.match(/^\s+changes=(\[\[.*\]\])$/m);const scriptChanges=matches?JSON.parse(matches[1]):[];
  check("transport-checker-eleven-sites",eq(scriptChanges,ti.transport.operations.map(x=>[x.before,x.after])));
  check("transport-actual60-run",input.artifacts.transport.raw.includes('activation["previous_original_run"] == 52850415918'));
  check("transport-actual60-job",input.artifacts.transport.raw.includes('activation["previous_original_job"] == 163606354547'));
  const invoke=nf.get("invoke"),main=nf.get("main61"),guard=nf.get("guard61");
  check("source-consumption-before-process",invoke.indexOf('save(folder/"SOURCE_CONSUMED.json"')<invoke.indexOf("emit_cloud_files(folder)")&&invoke.indexOf("emit_cloud_files(folder)")<invoke.indexOf("subprocess.Popen"));
  check("no-source-auto-reentry",invoke.includes('"reentry_allowed":False')&&invoke.includes('"unknown_outcome_requires_preservation":True'));
  check("one-compiler-job",invoke.includes('"-j","1"')&&invoke.includes('env["LEAN_NUM_THREADS"]="1"'));
  check("compiler-token-stripping",invoke.includes('"GITHUB_TOKEN","GH_TOKEN"'));
  check("guard-before-runtime",main.indexOf("guard61(")<main.indexOf("install_runtime(")&&main.indexOf("guard61(")<main.indexOf("restore(")&&main.indexOf("guard61(")<main.indexOf("invoke("));
  check("main-fixed-resources",main.includes('"timeout_seconds":1200')&&main.includes('"address_space_bytes":6442450944')&&main.includes('"jobs":1'));
  check("no-provider-compilation",main.includes('"accepted_provider_invocations":0'));
  check("historical60-guard-archived-routing",guard.includes("counts60=continuation60_guard(archived60,archived59,record59,rows59,registry1038,consumed710)"));
  check("new61-evidence-current-routing",guard.includes("m,record60,archived60,registry1038,consumed710")&&guard.includes("counts61=continuation61_guard(m,archived60,record60,rows60,registry1053,consumed732)"));
  const sel=input.artifacts.selection.object,inv=input.artifacts.intake_inventory.object,bundle=input.artifacts.source_bundle.object;
  const rows=sel.subjects,expected=input.expected.subjects,reg=input.registry.object,consumed=new Set(input.ledger.object.consumed_source_ids),regBy=new Map(reg.map(x=>[x.module,x]));
  check("registry1053",reg.length===1053);check("consumed732",consumed.size===732);
  check("subject-count76",rows.length===76&&expected.length===76&&bundle.sources.length===76);
  check("selection-inventory-subjects-exact",eq(rows,inv.subjects));
  for(const [k,v] of Object.entries({subjects:76,ordered_audits:545,source_bytes:1065051,measured_original60_repairs:7,unchanged_original60_explicit_uninvoked:50,new_mathematical_modules:19}))check("inventory-count:"+k,inv.counts[k]===v);
  check("all-subjects-unique",new Set(rows.map(x=>x.module)).size===76&&new Set(rows.map(x=>x.source.git_blob)).size===76);
  const available=new Set(["Std","Lean",...regBy.keys()]);let cohortEdges=0,acceptedEdges=0,sdkEdges=0;
  const selected=new Map(rows.map(x=>[x.module,x]));
  for(let i=0;i<rows.length;i++){
    const s=rows[i],e=expected[i],b=bundle.sources[i];check("candidate-index:"+i,s.index===i);
    for(const field of ["module","relative_source","source","imports","audits","literal_ordered_audits","options"])check("reviewer-candidate-exact:"+i+":"+field,eq(s[field],e[field]));
    check("no-accepted-source:"+i,!reg.some(r=>r.source.git_blob===s.source.git_blob));check("no-accepted-module:"+i,!regBy.has(s.module));check("no-consumed-source:"+i,!consumed.has(s.source.git_blob));
    for(const imp of s.imports){check("topological-import:"+i+":"+imp,available.has(imp));if(selected.has(imp))cohortEdges++;else if(regBy.has(imp))acceptedEdges++;else sdkEdges++;}
    available.add(s.module);
    for(const field of ["module","relative_source","source","imports","audits"])check("source-bundle-core:"+i+":"+field,eq(s[field],b[field]));
    identity("selected-body:"+i,b.full_source,s.source);
    const imports=[...b.full_source.matchAll(/^import\s+([^\n\r]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
    const auditLines=b.full_source.split("\n").filter(x=>x.startsWith("#print axioms "));
    const optionLines=b.full_source.split("\n").filter(x=>x.startsWith("set_option "));
    check("literal-imports:"+i,eq(imports,s.imports));check("literal-audits:"+i,eq(auditLines,s.literal_ordered_audits));check("literal-options:"+i,eq(optionLines,s.options));
  }
  check("direct-import-counts",cohortEdges===100&&acceptedEdges===70&&sdkEdges===5);
  check("audit-sum545",rows.reduce((n,s)=>n+s.audits.length,0)===545);check("source-byte-sum1065051",rows.reduce((n,s)=>n+s.source.bytes,0)===1065051);
  const records=input.record.object.dispositions,oldRows=input.originalSelection.subjects,byOld=new Map(rows.filter(x=>x.original60_index!==undefined).map(x=>[x.original60_index,x]));
  for(const r of records){
    const s=byOld.get(r.index);
    if(r.classification==="CONSUMED_COMPLETE_PASS")check("old60-pass-not-selected:"+r.index,!s);
    else if(r.classification==="CONSUMED_COMPLETE_REJECTED")check("old60-rejected-fresh-only:"+r.index,!!s&&s.status==="MEASURED_ORIGINAL60_REPAIR_UNINVOKED"&&s.source.git_blob!==r.source.git_blob&&eq(s.original_source,r.source));
    else{check("old60-uninvoked-selected-exact:"+r.index,!!s&&s.status==="ORIGINAL60_EXPLICIT_UNINVOKED_ELIGIBLE"&&eq(s.source,r.source));if(s)for(const key of ["module","relative_source","source","imports","audits"])check("old60-uninvoked-contract:"+r.index+":"+key,eq(s[key],oldRows[r.index][key]));}
  }
  const repairs=input.artifacts.repair_inverses.object.subjects;
  check("exact-seven-repair-indices",eq(repairs.map(x=>x.original_index),[2,11,18,21,38,45,49]));
  for(const r of repairs){
    const s=rows[r.current_index];check("repair-position:"+r.original_index,eq(s.source,r.successor_source)&&s.original60_index===r.original_index);
    identity("repair-old:"+r.original_index,r.complete_original_source,r.original_source);identity("repair-current:"+r.original_index,r.complete_current_source,r.successor_source);
    check("repair-one-region:"+r.original_index,r.operations.length===1);
    let current=r.complete_original_source;
    for(const o of r.operations){const prefix=[...current].slice(0,o.offset_chars).join("");const rest=[...current].slice(o.offset_chars).join("");check("repair-python-offset:"+r.original_index,rest.startsWith(o.old));check("repair-byte-offset:"+r.original_index,utf8(prefix)===o.offset_bytes);current=prefix+o.replacement+rest.slice(o.old.length);}
    check("repair-whole-forward:"+r.original_index,current===r.complete_current_source);
    for(const o of [...r.operations].reverse()){const prefix=[...current].slice(0,o.offset_chars).join("");const rest=[...current].slice(o.offset_chars).join("");check("repair-reverse-site:"+r.original_index,rest.startsWith(o.replacement));current=prefix+o.old+rest.slice(o.replacement.length);}
    check("repair-whole-reverse:"+r.original_index,current===r.complete_original_source);check("repair-contract-exact:"+r.original_index,eq(r.original_contract,r.successor_contract));
  }
  const graph=input.artifacts.closure.object.graph,nodeBy=new Map(graph.nodes.map(x=>[x.module,x])),derived=new Set(),edges=[],visiting=new Set();let cycle=false,missing=[];
  function walk(module){if(visiting.has(module)){cycle=true;return;}if(derived.has(module))return;const n=selected.get(module)??regBy.get(module);if(!n){missing.push(module);return;}visiting.add(module);derived.add(module);for(const imp of n.imports){const sdk=imp==="Std"||imp==="Lean"||imp.startsWith("Std.")||imp.startsWith("Lean.");edges.push({from:module,to:imp,kind:sdk?"SDK":"PROJECT"});if(!sdk)walk(imp);}visiting.delete(module);}
  for(const s of rows)walk(s.module);
  check("graph699",derived.size===699&&graph.nodes.length===699&&nodeBy.size===699);check("accepted-cone623",graph.nodes.filter(n=>n.kind==="ACCEPTED1053_RESTORE_ONLY").length===623);
  for(const n of graph.nodes){const expectedNode=selected.get(n.module)??regBy.get(n.module);check("graph-node-present:"+n.module,derived.has(n.module)&&!!expectedNode);check("graph-node-source:"+n.module,eq(n.source,expectedNode?.source));check("graph-node-imports:"+n.module,eq(n.imports,expectedNode?.imports));if(regBy.has(n.module))check("graph-accepted-object-exact:"+n.module,eq(n.provider,regBy.get(n.module)));}
  const edgeKey=x=>x.from+"|"+x.to+"|"+x.kind;
  check("whole-graph-edges-exact",eq(edges.map(edgeKey).sort(),graph.edges.map(edgeKey).sort()));check("whole-graph-no-cycles",!cycle&&graph.cycles.length===0);check("whole-graph-no-missing",missing.length===0&&graph.missing.length===0);
  const positions=new Map(graph.topological_modules.map((x,i)=>[x,i]));check("graph-topological-node-set",positions.size===699&&[...derived].every(x=>positions.has(x)));
  for(const e of graph.edges.filter(x=>x.kind==="PROJECT"))check("graph-topological-edge:"+edgeKey(e),positions.get(e.to)<positions.get(e.from));
  return {schema:"P196_NATIVE61_INDEPENDENT_STRUCTURAL_AND_INTAKE_CHECKS_V1",qualification:"Text, byte, identity and dependency comparisons only; no controller, guard, provider, Lean source or certificate execution. Final bound control/data peer remains open.",counts:{checks:checks.length,passed:checks.filter(x=>x.ok).length,findings:checks.filter(x=>!x.ok).length},findings:checks.filter(x=>!x.ok),checks};
}
