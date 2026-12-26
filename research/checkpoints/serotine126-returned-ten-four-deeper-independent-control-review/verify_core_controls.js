
function review(input,H){
 const checks=[]; const ck=(id,ok,details)=>{checks.push({id,status:ok?"PASS":"FAIL",...(details===undefined?{}:{details})});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const normalizePin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob_sha1||p.git_blob});
 const pinEq=(text,p)=>eq(H.pin(text),normalizePin(p));
 const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
 const b=input.baseline_controller, c=input.controller, w=input.workflow, bw=input.baseline_workflow, d=input.delta;
 for(const [label,before,after,ds]of [["controller",b,c,d.controller],["workflow",bw,w,d.workflow]]){
   ck(label+".baseline_pin",pinEq(before,ds.baseline)); ck(label+".current_pin",pinEq(after,ds.current));
   let forward=before;
   for(const [i,p]of ds.ordered_substitutions.entries()){let count=forward.split(p.before).length-1;ck(label+".patch."+i+".occurrences",count===p.occurrences,{id:p.id,actual:count,expected:p.occurrences});forward=forward.split(p.before).join(p.after);}
   ck(label+".full_forward",forward===after);
   let inverse=after;for(const p of [...ds.ordered_substitutions].reverse()){ck(label+".inverse."+p.id+".occurrences",inverse.split(p.after).length-1===p.occurrences);inverse=inverse.split(p.after).join(p.before);} ck(label+".full_inverse",inverse===before);
 }
 ck("delta.exact_patch_counts",d.controller.ordered_substitutions.length===14&&d.workflow.ordered_substitutions.length===5);
 function regions(text){
  const lines=text.match(/[^\n]*\n|[^\n]+$/g)||[], offsets=[];let off=0;
  for(const line of lines){offsets.push(off);off+=line.length;}
  const result=[];
  for(let i=0;i<lines.length;i++){const m=lines[i].match(/^( *)(def|class) ([A-Za-z0-9_]+)/);if(!m)continue;
    let end=lines.length;for(let j=i+1;j<lines.length;j++){if(!lines[j].trim())continue;const n=lines[j].match(/^ */)[0].length;if(n<=m[1].length){end=j;break;}}
    const parent=result.filter(x=>x.start<i&&x.end>i).sort((x,y)=>y.indent-x.indent)[0];
    result.push({name:(parent?parent.name+".":"")+m[3],kind:m[2],indent:m[1].length,start:i,end,body:text.slice(offsets[i],end<lines.length?offsets[end]:text.length)});
  }return result;
 }
 const br=regions(b),cr=regions(c); const bindings=input.functions;
 ck("regions.count",br.length===35&&cr.length===35);
 ck("regions.names",eq(br.map(x=>x.name),cr.map(x=>x.name))&&eq(cr.map(x=>x.name),bindings.regions.map(x=>x.name)));
 for(let i=0;i<cr.length;i++){const x=cr[i],y=br[i],r=bindings.regions[i]; if(!r){ck("regions.extra."+x.name,false);continue;}
  ck("region."+x.name+".before",pinEq(y.body,r.before));ck("region."+x.name+".after",pinEq(x.body,r.after));ck("region."+x.name+".identity",r.byte_identical===(x.body===y.body));}
 const main=cr.filter(x=>x.kind==="def"&&!x.name.startsWith("NativeGate.stage."));
 ck("regions.main_count",main.length===32);
 ck("regions.changed_set",eq(cr.filter((x,i)=>x.kind==="def"&&!x.name.startsWith("NativeGate.stage.")&&x.body!==br[i].body).map(x=>x.name),bindings.changed_whole_callables));
 const protectedNames=["restore_original_imports","provider_module","prepare","native_limits","child_limits","observed_axioms","NativeGate.__init__","NativeGate.require_integrity","NativeGate.direct_dependencies","NativeGate.stage","NativeGate.stage.kill_group","NativeGate.stage.interrupt","execute"];
 ck("regions.protected_byte_exact",protectedNames.every(n=>cr.find(x=>x.name===n)?.body===br.find(x=>x.name===n)?.body));
 const s=input.scope,contract=input.contract,project=input.project,inventory=input.inventory,peer=input.baseline_peer;
 ck("baseline.genuine_status",peer.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&peer.checks_failed===0&&peer.blockers.length===0&&peer.reviewed_commit===d.baseline_engine);
 ck("baseline.controller_binding",pinEq(b,peer.controller));ck("baseline.workflow_binding",pinEq(bw,peer.workflow));
 ck("baseline.provider_binding",pinEq(input.provider,peer.original_provider));
 ck("baseline.import_binding",pinEq(input.intake_text,peer.original_import_bindings));
 ck("baseline.graft_binding",pinEq(input.grafts_text,peer.original_graft_bindings));
 ck("scope.counts",s.new_module_count===3&&s.new_endpoint_count===6&&s.old_module_count===1&&s.new_native_stages===9);
 ck("scope.inactive",s.status==="UNFROZEN"&&s.source_commit===null&&s.activation_base===null&&s.root_control_review===null&&s.independent_control_review===null);
 ck("scope.no_old_native",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>s[k]===0)&&s.canonical_verifier_invoked===false);
 ck("scope.descriptor",H.pin(canonical(s.targets)).sha256===contract.target_descriptor_sha256&&contract.target_descriptor_sha256==="510490684d93604123cca3215218e2bc3ea08781ae9c4bf11162e5b5b7db5797");
 ck("scope.fixed_modules",eq(s.targets.map(x=>x.module),JSON.parse(c.match(/EXPECTED_MODULES=(\[[\s\S]*?\n\])/)[1])));
 ck("scope.fixed_endpoints",eq(s.targets.flatMap(x=>x.endpoints),JSON.parse(c.match(/EXPECTED_ENDPOINTS=(\[[\s\S]*?\n\])/)[1])));
 ck("scope.imports_foundation_only",s.targets.every(x=>eq(x.imports,["P196.Foundations.LychrelDigitSums"])));
 ck("scope.source_api_status",s.source_api_review==="SOURCE_API_PASS_NATIVE_PENDING"&&s.target_sources_unchanged&&s.authentic_original_receipt_binding&&s.pending119_dependencies.length===0);
 const expRoles=["controller","original_provider","workflow","project_closure","original_import_bindings","original_graft_bindings"];
 ck("contract.six_roles",eq(Object.keys(contract.roles),expRoles));
 ck("contract.schema",contract.required_schema==="p196-r95-returned-ten-four-deeper-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 ck("contract.counts",contract.new_module_count===3&&contract.new_endpoint_count===6&&contract.old_module_count===1&&contract.new_native_stages===9);
 for(const name of expRoles)ck("role."+name+".actual",pinEq(input.role_texts[name],contract.roles[name]));
 ck("project.counts",project.new_module_count===3&&project.new_endpoint_count===6&&project.old_module_count===1&&project.new_native_stages===9);
 ck("project.order",eq(project.project_order,["P196.Foundations.LychrelDigitSums",...s.targets.map(x=>x.module)]));
 ck("project.targets",eq(project.new_modules,s.targets.map(({module,imports,endpoints})=>({module,imports,endpoints}))));
 let seen=new Set;for(const node of [...project.old_modules,...project.new_modules]){const deps=node.imports.filter(x=>x.startsWith("P196."));ck("project.edge."+node.module,eq(project.project_edges[node.module],deps)&&deps.every(x=>seen.has(x)));seen.add(node.module);}
 ck("project.no_unselected_or_rebuild",project.unselected_dependencies.length===0&&project.native_reexecution_of_old===0&&project.old_modules.length===1&&project.old_modules[0].new_native_calls===0);
 const beforeScope=JSON.parse(input.metadata.whole_frames.find(x=>x.name==="scope.json").before);
 for(const k of ["mode","old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries","canonical_verifier_invoked","pending119_dependencies","target_sources_unchanged","authentic_original_receipt_binding"])ck("scope.retained."+k,eq(s[k],beforeScope[k]));
 for(const f of input.metadata.whole_frames){ck("metadata."+f.name+".before_origin",input.metadata_before[f.name]===f.before&&pinEq(f.before,f.before_pin));ck("metadata."+f.name+".after",input.metadata_current[f.name]===f.after&&pinEq(f.after,f.after_pin));}
 ck("inventory.counts",inventory.new_module_count===3&&inventory.new_endpoint_count===6&&inventory.modules.length===3);
 const parsedTypes=[];
 for(const [i,t]of s.targets.entries()){
  const a=input.targets[i],body=a.source,audit=a.audit,r=a.review;
  for(const role of ["source","audit"]){const pin={bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]};
   ck("target."+i+"."+role+".origin_equal",a[role]===a[role+"_origin"]);ck("target."+i+"."+role+".pin",pinEq(a[role],pin));
   ck("target."+i+"."+role+".review_binding",r[role].commit===t[role+"_origin_commit"]&&r[role].path===t[role+"_origin_path"]&&pinEq(a[role],r[role]));
  }
  ck("target."+i+".review_actual",a.review_text===a.review_origin_text&&pinEq(a.review_text,t.original_source_review));
  ck("target."+i+".review_contract",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.blockers.length===0&&r.native_acceptance===false&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
  ck("target."+i+".review_pair_module",r.reviewed_commit===t.source_origin_commit&&r.module===t.module&&eq(r.endpoints,t.endpoints));
  const imports=x=>[...x.matchAll(/^import (.+)$/gm)].map(m=>m[1].trim());
  ck("target."+i+".source_imports",eq(imports(body),t.imports));ck("target."+i+".audit_import",eq(imports(audit),[t.module]));
  ck("target."+i+".namespace",eq([...body.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[t.module])&&eq([...body.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[t.module]));
  const start=body.indexOf("namespace "+t.module+"\n"),end=body.lastIndexOf("end "+t.module),commands=[...body.matchAll(/^#print axioms (.+)$/gm)],acs=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  ck("target."+i+".commands_inside_namespace",commands.every(m=>start<m.index&&m.index<end));
  ck("target."+i+".source_commands",eq(commands.map(m=>m[1]),t.source_axiom_commands)&&eq(commands.map(m=>m[1].includes(".")?m[1]:t.module+"."+m[1]),t.endpoints));
  ck("target."+i+".audit_commands",eq(acs,t.audit_axiom_commands)&&eq(acs,t.endpoints));
  const publicMap={},rawPublic={},expanded={},rawExpanded={};
  for(const m of body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const name=t.module+"."+m[1],at=m.index+m[0].length;const type=body.slice(at,body.indexOf(":=",at));rawPublic[name]=type;publicMap[name]=type.trim();}
  const examples=[...audit.matchAll(/^example\b/gm)];
  ck("target."+i+".example_count",examples.length===t.explicit_imported_types&&examples.length===t.endpoints.length);
  examples.forEach((m,j)=>{const at=m.index+m[0].length,type=audit.slice(at,audit.indexOf(":=",at));rawExpanded[t.endpoints[j]]=type;expanded[t.endpoints[j]]=type.trim();});
  ck("target."+i+".endpoint_order",eq(Object.keys(publicMap),t.endpoints));
  ck("target."+i+".complete_types",eq(publicMap,expanded)&&eq(publicMap,r.full_public_types)&&eq(expanded,r.full_expanded_types));
  ck("target."+i+".inventory_types",eq(inventory.modules[i].full_public_types,publicMap)&&eq(inventory.modules[i].full_expanded_types,expanded));
  ck("target."+i+".inventory_raw_layout",eq(inventory.modules[i].raw_public_types,rawPublic)&&eq(inventory.modules[i].raw_expanded_types,rawExpanded));
  ck("target."+i+".source_no_forbidden_tokens",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(body.replace(/^#print axioms .+$/gm,"").replace(/--.*$/gm,"").replace(/\/-[\s\S]*?-\//g,"")));
  parsedTypes.push({module:t.module,endpoints:t.endpoints,full_public_types:publicMap,full_expanded_types:expanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded});
 }
 ck("corrected_four_seventeen_origin",s.targets[1].source_origin_commit==="ad037a96c75a22e0a2e5825a42232105405ce3e3"&&s.targets[1].original_source_review.commit==="f0082f84e08f63dac68529069273a2ec398f6a4a");
 ck("strict_resource_flags",c.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&c.includes("CAP=8*1024**3")&&c.includes("BUDGET=1200"));
 ck("strict_axiom_allowlist",c.includes('ALLOWED={"propext","Classical.choice","Quot.sound"}'));
 ck("receipt_cardinality",c.includes('assert len(self.receipts)==9 and len(self.accepted)==3')&&c.includes('"endpoint_count":6,"explicit_imported_types":6')&&c.includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9'));
 ck("compile_replay_full_audit_order",/compiled=self\.stage\(index,"compile",target\)[\s\S]*self\.stage\(index,"replay",target\)[\s\S]*audited=self\.stage\(index,"audit",target\)[\s\S]*assert audit_axioms==compile_axioms/.test(c));
 ck("same_object_enforced",c.includes('assert after_object==before_object, "same-object replay/audit changed an object"')&&c.includes('assert after_object[other]==before_object[other], "object changed outside its single compile stage"'));
 ck("official_checker_command",c.includes('command=[self.checker,"-v",module]'));
 ck("no_old_compilation_selection",c.includes('for item in [old[FOUNDATION]]:')&&c.includes('assert set(old)=={FOUNDATION}'));
 ck("freeze_field_allowlist",c.includes('FREEZE_FIELDS={"status","source_commit","activation_base","root_control_review","independent_control_review"}'));
 ck("workflow_readonly_permissions",w.includes("permissions:\n  contents: read\n  actions: read"));
 ck("workflow_native_limits",w.includes("ulimit -v 8388608")&&w.includes("ulimit -t 1200")&&w.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
 ck("workflow_collect_always",w.includes("if: always()")&&w.includes("prepare_returned_ten_four_deeper_gate.py collect"));
 return {checks,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL"),regions:cr.map(({name,body,kind})=>({name,kind,pin:H.pin(body)})),parsedTypes};
}
export { review };
