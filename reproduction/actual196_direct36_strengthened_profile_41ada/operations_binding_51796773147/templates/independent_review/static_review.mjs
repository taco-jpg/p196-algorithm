export function validateNativeOperations(b,H){
 const checks=[];const ok=(label,value)=>checks.push({label,pass:value===true});const eq=(a,c)=>JSON.stringify(a)===JSON.stringify(c);const bytes=s=>encodeURIComponent(s).replace(/%[0-9A-F]{2}/g,"x").length;
 const positions=(s,t)=>{const out=[];for(let i=0;(i=s.indexOf(t,i))>=0;i+=t.length)out.push(i);return out;};
 const body=(s,n)=>{const a=s.split("\n"),i=a.findIndex(x=>x.startsWith("def "+n+"("));if(i<0)throw Error("Missing function "+n);let j=i+1;while(j<a.length&&(!a[j].trim()||/^\s/.test(a[j])))j++;return a.slice(i,j).join("\n").trimEnd();};
 ok("exact manifest source count",b.manifest.files.length===39&&b.manifest.source_files===39);ok("exact complete packet file count",Object.keys(b.files).length===40);
 for(const r of b.manifest.files){const a=b.files[r.path];ok("Git blob "+r.path,a?.sha===r.git_blob);ok("byte length "+r.path,a?.size===r.bytes);}
 for(const [p,s]of Object.entries(b.texts)){const r=b.manifest.files.find(r=>r.path===p);ok("raw SHA "+p,!!r&&H(s)===r.sha256);ok("raw UTF8 length "+p,!!r&&bytes(s)===r.bytes);}
 const diffs=[...b.derivation.programs,...b.derivation.workflows];const editCounts=[13,18,23,5,5];
 for(let q=0;q<diffs.length;q++){const d=diffs[q],target=b.texts[d.path];const origin=b.manifest.files.find(r=>r.git_blob===d.original_git_blob);let source=b.texts[origin.path];ok(d.path+" original exact hash",H(source)===d.original_sha256);ok(d.path+" exact edit count",d.operations.length===editCounts[q]);
  for(let i=0;i<d.operations.length;i++){const o=d.operations[i];ok(d.path+" edit"+i+" before offsets",eq(positions(source,o.before),o.offsets_before));ok(d.path+" edit"+i+" occurrences",o.offsets_before.length===o.occurrences&&o.offsets_after.length===o.occurrences);source=source.split(o.before).join(o.after);ok(d.path+" edit"+i+" recorded after offsets",eq(o.offsets_before.map((p,j)=>p+j*(o.after.length-o.before.length)),o.offsets_after)&&o.offsets_after.every(p=>source.slice(p,p+o.after.length)===o.after));}
  ok(d.path+" forward exact bytes",source===target);
  for(let i=d.operations.length-1;i>=0;i--){const o=d.operations[i];ok(d.path+" inverse"+i+" recorded after offsets",o.offsets_after.every(p=>source.slice(p,p+o.after.length)===o.after));for(const at of [...o.offsets_after].reverse()){ok(d.path+" inverse"+i+" exact slice"+at,source.slice(at,at+o.after.length)===o.after);source=source.slice(0,at)+o.before+source.slice(at+o.after.length);}ok(d.path+" inverse"+i+" before offsets",eq(positions(source,o.before),o.offsets_before));}
  ok(d.path+" inverse exact original bytes",source===b.texts[origin.path]);
 }
 ok("exact helper set count",b.readback.helper_byte_checks.length===22&&b.readback.unchanged_helpers===22);
 for(const r of b.readback.helper_byte_checks){const [kind,name]=r.name.split(".");const file=kind==="intake"?"intake_preparation":kind;const a=body(b.texts[file+".py.template"],name),c=body(b.texts["references/parent_operations/"+file+".py"],name);ok("helper identical "+r.name,a===c);ok("helper raw body hash "+r.name,H(a)===r.sha256);}
 const s=b.texts["operations_support.py.template"],binder=b.texts["bind_operations.py.template"];const pins=JSON.parse(s.match(/PINS = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
 ok("helper pins equal declared readback",eq(pins,b.readback.parent_sha256));
 for(const [key,path]of Object.entries({parent_manifest_sha256:"references/parent_operations/manifest.json",parent_prepare_sha256:"references/parent_operations/prepare.py",parent_preparation_sha256:"references/parent_actual/parent_preparation.json",parent_source_review_sha256:"references/parent_actual/parent_review.json",parent_terminal_sha256:"references/parent_actual/parent_terminal_readback.json",core_manifest_sha256:"operations_references/core_source_manifest.json",core_driver_sha256:"operations_references/core_driver.py.txt",core_binding_sha256:"operations_references/core_binding.json",core_enablement_sha256:"operations_references/constructor_enablement.json"})){ok("pinned reference "+key,b.manifest.files.find(r=>r.path===path)?.sha256===pins[key]);}
 const templatePins=JSON.parse(binder.match(/TEMPLATE_PINS = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);for(const r of templatePins){const m=b.manifest.files.find(t=>t.path===r.path);ok("binder exact template pin "+r.path,m?.sha256===r.sha256&&m?.bytes===r.bytes);}
 ok("support context refuses before reads",body(s,"context").indexOf("need(digest_value(CONTEXT_SHA256)")<body(s,"context").indexOf("strict_json(")&&s.includes("CONTEXT_SHA256 = None"));
 ok("binder null context refuses before input parsing",binder.includes("ACTUAL_CONTEXT_SHA256 = None")&&binder.includes("ACTUAL_CONTEXT_REVIEW_SHA256 = None")&&body(binder,"main").indexOf("need(is_sha(ACTUAL_CONTEXT_SHA256)")<body(binder,"main").indexOf("argparse.ArgumentParser"));
 ok("actual Joint remains null",b.context.primary_sha256.joint_witness===null&&b.boundary.new_proof_scope.actual_Joint_primary===null&&b.manifest.Joint_actual_primary===null);
 ok("dynamic source count unbound",b.context.source_files===null&&b.boundary.actual_source_file_count===null);
 ok("context evidence unbound",b.context.evidence_files===null);
 for(const r of Object.values(b.context.enabled_sources)){ok("unbound source "+r.path,r.sha256===null&&r.bytes===null);}
 for(const key of ["gate_identity","copy_readback","integration_review","runtime_manifest"]){ok("unbound metadata "+key,b.context[key].sha256===null&&b.context[key].bytes===null);}
 ok("six inherited proof groups retained",b.boundary.inherited_proof_groups===6&&s.includes('"inactive_tail_gate", "inactive_profile_gate", "reverse_profile_gate"'));
 ok("five actual modules 29 endpoints",b.boundary.new_proof_scope.modules===5&&b.boundary.new_proof_scope.endpoints===29);
 ok("82 imports 83 closure",b.boundary.new_proof_scope.Joint_imports===82&&b.boundary.new_proof_scope.Joint_closure===83);
 ok("50 source groups",b.context.source_groups===50&&b.boundary.source_groups===50);
 ok("exact three future driver changes",b.enablement.allowed_driver_edits.length===3&&b.enablement.other_driver_edits_allowed===false&&b.boundary.only_driver_enablement_edits===3);
 ok("binding remainder unchanged",b.enablement.binding_other_fields_canonical_sha256===pins.binding_remainder_sha256&&b.boundary.binding_remainder_sha256===pins.binding_remainder_sha256);
 ok("original unit controls identity",b.context.controls.unit_receipt_sha256==="354d6be23fa7caf57339520e5176b98ae5686cb91de73668ac315d356c82f434");
 ok("original shared controls identity",b.context.controls.shared_receipt_sha256==="717147606bd1518a596159458fdcd1c8e7d48f15ddb48ff3f7633f61fb885ea4");
 ok("original shared hosted report role",b.context.controls.shared_invocation_sha256==="936b8101655f2a82542ac3250623ec46a661a058ecf41f9c41bfe83ae2a3b9f8");
 ok("original shared actual review",b.context.controls.shared_actual_review_sha256==="5d6dce81a31f3b17e6aa41af329d811d7b838c82e0b773032341a87ef5e18260");
 ok("source-only packet zero work",b.manifest.gate_runtime_execution===false&&b.manifest.Python_AST_executed===false&&b.manifest.proof_calls===0&&b.manifest.control_calls===0&&b.manifest.adapter_emissions===0&&b.manifest.workflow_activations===0&&b.manifest.ref_writes===0);
 return {schema:"p196-strengthened-native-operations-independent-static-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks:checks.length,failed:checks.filter(c=>!c.pass),rows:checks,Python_AST_calls:0,YAML_parser_calls:0,Lean_calls:0,checker_calls:0,control_calls:0,solver_calls:0,native_queries:0};
}
