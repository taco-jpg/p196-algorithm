function reviewSeventhPreparation(x,G,H){
 const C=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function ck(name,ok,detail){C.push({name,status:ok?"PASS":"FAIL",detail});if(!ok)throw Error(name)}
 const text=p=>{const s=x.bodies[p.git_blob];if(typeof s!=="string")throw Error("Missing full body "+p.git_blob);return s;};
 const parse=p=>JSON.parse(text(p)),same=(a,b)=>a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes,correct=(s,p)=>same(G.textPin(s),p);
 const h=x.handoff,api=x.api;
 for(const p of x.manifest.artifacts)ck("Full ordinary identity "+p.git_blob,correct(text(p),p),{bytes:p.bytes,path:p.path});
 ck("Exactly94 full ordinary bodies",x.manifest.artifacts.length===94&&x.manifest.primary_payload_count===94,94);
 ck("Exact ordinary bytes",x.manifest.artifacts.reduce((a,p)=>a+p.bytes,0)===8264536,8264536);
 for(const name of ["driver","workflow","assembler"]){
  const inv=x.inverses[name];let s=text(inv.baseline);
  for(const [n,g]of inv.groups.entries()){
   const positions=g.positions_utf16||g.starts_utf16||(Number.isInteger(g.start_utf16)?[g.start_utf16]:null);
   ck(name+" declared region count "+n,positions&&positions.length===(g.count??1),positions?.length);
   const before=s;for(const p of [...positions].reverse()){ck(name+" original region "+n+":"+p,s.slice(p,p+g.before.length)===g.before,p);s=s.slice(0,p)+g.after+s.slice(p+g.before.length);}
   let back=s;const afterPositions=positions.map((p,i)=>p+i*(g.after.length-g.before.length));
   for(const p of [...afterPositions].reverse()){ck(name+" inverse region "+n+":"+p,back.slice(p,p+g.after.length)===g.after,p);back=back.slice(0,p)+g.before+back.slice(p+g.after.length);}
   ck(name+" exact inverse group "+n,back===before,g.name);
  }
  ck(name+" exact complete derivative",s===text(inv.current),inv.current);
 }
 for(const f of x.inverses.json.families){
  const original=parse(f.before),a=JSON.parse(JSON.stringify(original));
  for(const [i,g]of f.groups.entries()){
   let o=a;for(const k of g.path.slice(0,-1))o=o[k];const last=g.path[g.path.length-1],has=Object.prototype.hasOwnProperty.call(o,last);
   ck(f.name+" exact JSON prior "+i,has===g.before_present&&(!has||eq(o[last],g.before)),g.path);
   if(g.after_present)o[last]=JSON.parse(JSON.stringify(g.after));else delete o[last];
  }
  ck(f.name+" complete JSON after",eq(a,parse(f.after)),f.after);
  for(const g of [...f.groups].reverse()){let o=a;for(const k of g.path.slice(0,-1))o=o[k];const last=g.path[g.path.length-1];if(g.before_present)o[last]=JSON.parse(JSON.stringify(g.before));else delete o[last];}
  ck(f.name+" complete JSON inverse",eq(a,original),f.before);
 }
 const driver=text(h.controls.driver),old=text(x.inverses.driver.baseline),wf=text(h.controls.workflow),outer=parse(h.controls.outer_plan),plan=parse(h.controls.proof_plan),descriptor=parse(h.controls.source_descriptor),required=parse(h.scope.complete_records);
 ck("Complete function inventory42",api.functions.length===42&&api.function_count===42,42);
 for(const f of api.functions){
  ck("Exact current whole function "+f.name,driver.slice(f.after.start_utf16,f.after.end_utf16)===f.after.text&&correct(f.after.text,f.after.pin),f.after.pin);
  ck("Exact executed whole function "+f.name,old.slice(f.before.start_utf16,f.before.end_utf16)===f.before.text&&correct(f.before.text,f.before.pin),f.before.pin);
  ck("Unchanged callable header "+f.name,f.before.header===f.after.header&&correct(f.after.header,f.after.header_pin),f.after.header);
  ck("Accurate whole-function classification "+f.name,f.whole_unchanged===(f.before.text===f.after.text),f.whole_unchanged);
 }
 ck("31 complete bodies retained",api.functions.filter(f=>f.whole_unchanged).length===31&&api.changed_function_count===11,31);
 const actual=JSON.parse(x.bodies["a8697c361f4b7792863a24e82b6d6c379ebcf333"]),admission=JSON.parse(x.bodies["4c4f7cf43b6241a160b932460bf96300f943fcd4"]),source=text(h.scope.source),target="P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile";
 ck("Actual625 map preserved",Object.keys(actual).length===625&&G.textPin(x.bodies["a8697c361f4b7792863a24e82b6d6c379ebcf333"]).sha256===plan.native_input.modules_sha256,plan.native_input);
 ck("Exactly105 full accepted records",required.count===105&&Object.keys(required.records).length===105&&required.all_original104_records_exact===true,105);
 ck("No inferred union or source acceptance",required.input_union===false&&required.canonical_map_created===false&&required.new_target_accepted===false&&h.actual_source_freeze===null&&h.native_result===null,true);
 ck("Input hashes exactly bound",eq(required.input,plan.native_input)&&eq(outer.accepted_input,plan.native_input)&&same(required.admission,h.scope.accepted_input_root),plan.native_input);
 for(const [name,record]of Object.entries(required.records))ck("Complete accepted record "+name,eq(record,actual[name]),name);
 ck("Sole new target outside actual map",eq(plan.target_order,[target])&&!(target in actual)&&Object.keys(plan.modules).length===1,target);
 const md=plan.modules[target],sd=descriptor.targets[0];
 ck("Original mathematical source preserved",correct(source,h.scope.source)&&md.sha256===h.scope.source.sha256&&md.bytes===h.scope.source.bytes&&sd.git_blob===h.scope.source.git_blob,h.scope.source);
 ck("Imports and options preserved",eq(source.match(/^import (\S+)$/gm)?.map(v=>v.slice(7)),md.imports)&&eq(source.match(/^set_option .+$/gm),md.options),md.imports);
 ck("Exactly two endpoints",md.endpoints.length===2&&eq(md.endpoints,sd.endpoints)&&descriptor.scope.endpoint_count===2,md.endpoints);
 ck("Original exact source statements",sd.intended_types.length===2&&sd.intended_types.every(t=>source.split(t.source_header).length===2),sd.intended_types.map(t=>t.endpoint));
 ck("Forbidden proof shortcuts absent",!/\b(?:sorry|admit|axiom|native_decide|implemented_by)\b/.test(source),true);
 const seen=new Set();function visit(n){if(seen.has(n))return;ck("Accepted project supplier exists "+n,!!actual[n],n);seen.add(n);for(const d of actual[n].imports)if(d.startsWith("P196."))visit(d);}
 for(const n of md.imports){ck("Direct project import "+n,n.startsWith("P196."),n);visit(n);}
 ck("Exact transitive closure105",seen.size===105&&eq([...seen].sort(),Object.keys(required.records).sort())&&eq([...seen].sort(),sd.required_project_dependency_names),seen.size);
 const sixth="P196.NeutralNineCap.EightBulkPhaseNineSixthProfile";
 ck("Accepted Sixth exact record reused",seen.has(sixth)&&eq(actual[sixth],admission.added.exact_record),actual[sixth].object_sha256);
 ck("No pending external providers",h.scope.pending_sources.length===0&&required.pending_external_source_dependencies.length===0&&sd.pending_same_cohort.length===0,true);
 ck("Exact current625 validator",h.controls.unchanged_actual625_validator.git_blob==="279f66538bac846a5d49278ae81989fc8f0a1c80"&&plan.intake_sha256===h.controls.unchanged_actual625_validator.sha256,h.controls.unchanged_actual625_validator);
 ck("Exact output transport39b5",h.controls.unchanged_actual625_transport.git_blob==="39b5d8e10f8d772e7acc0b05b42ee113174d4fd7",h.controls.unchanged_actual625_transport);
 ck("Full source review and2156 checks selected",h.scope.source_genuine.git_blob==="8dacad1002dc59b5d6c8267084551e5d87c21b96"&&!!x.bodies[h.scope.source_checks.git_blob],h.scope.source_genuine);
 ck("Historical peer-custody locator not invented",descriptor.source_peer_final_custody_locator===null&&descriptor.source_peer_final_custody_qualification.includes("No invented custody pin."),descriptor.source_peer_final_custody_qualification);
 for(const token of [
 'receipt["pairs"] == len(modules) == 625',
 'receipt["accepted_target_count"] == 1 and receipt["reused_existing_pair_count"] == 624',
 'receipt["new_mathematical_results_in_this_intake"] == 0',
 'all(receipt[key] == 0 for key in ("compilers_invoked", "checkers_invoked", "graph_queries_invoked"))',
 'accepted[name] == record',
 'len(seen) == 105',
 'stage["no_accepted_proof_repetition"] is True',
 'stage["all_public_types_preserved"] is True'
 ])ck("Runtime invariant "+token,driver.includes(token),true);
 ck("Fixed source-preparation resource bounds",eq(outer.limits,{address_space_bytes:8589934592,cpu_affinity_count:1,cpu_seconds:1200,wall_seconds:1260}),outer.limits);
 ck("Specific branch and workflow",outer.branch===h.branch&&outer.workflow_path===h.workflow_path&&wf.includes(h.branch)&&wf.includes(h.workflow_path),h.branch);
 const trees=new Map();function collect(o){if(!o||typeof o!=="object")return;if(Array.isArray(o)){for(const y of o)collect(y);return;}if(typeof o.sha==="string"&&Array.isArray(o.tree)&&typeof o.truncated==="boolean"){ck("Complete canonical metadata "+o.sha,!o.truncated&&G.treeHash(o.tree)===o.sha,o.tree.length);trees.set(o.sha,o);}for(const y of Object.values(o))if(y&&typeof y==="object")collect(y);}
 collect(x.wholeInputs);collect(x.provenance);
 for(const n of x.canonical.complete_nodes){const v={sha:n.actual_sha,tree:n.actual_entries,truncated:false};ck("Fresh root canonical node "+n.path,G.treeHash(v.tree)===v.sha,v.sha);trees.set(v.sha,v);}
 function leaf(path){const p=path.split("/");let t=h.candidate.tree;for(let i=0;i<p.length;i++){const node=trees.get(t);if(!node)throw Error("Missing canonical node "+path+":"+t);const item=node.tree.find(e=>e.path===p[i]);if(!item)return null;if(i===p.length-1)return item;if(item.type!=="tree")return null;t=item.sha;}}
 ck("Exactly135 runtime paths",x.runtime.total===135&&x.runtime.paths.length===135,135);
 for(const p of x.runtime.paths){const v=leaf(p.path);ck("Exact runtime leaf "+p.path,!!v&&v.type==="blob"&&v.mode==="100644"&&v.sha===p.git_blob&&(v.size===undefined||v.size===p.bytes),{git_blob:p.git_blob,bytes:p.bytes});}
 ck("Complete additive candidate verified",x.canonical.status==="PASS"&&x.canonical.failures.length===0&&x.canonical.additions.length===75&&x.canonical.complete_nodes.length===25&&x.canonical.candidate===h.candidate.commit,x.canonical.check_count);
 ck("No source freeze or native result claimed",h.actual_source_commit===null&&h.actual_source_tree===null&&h.actual_source_bundle===null&&h.actual_source_plan===null&&h.actual_source_freeze===null&&h.native_result===null,true);
 return {schema:"p196.e8.seventh-carry625-preparation-root-independent-checks.v1",status:"PASS",checks:C,passed:C.length,failed:0,canonical_checks_separate:x.canonical.check_count,source_compiled:false,new_mathematical_credit:0};
}
