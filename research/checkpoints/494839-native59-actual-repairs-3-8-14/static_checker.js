function checkRepair59(api,helpers,context){
 const {textPin,equal,parse}=helpers,out=[];
 function check(label,ok,details=null){out.push({label,passed:!!ok,details});if(!ok)throw Error(label);}
 const whole=new Map(api.whole_sources.map(w=>[w.module,w]));
 for(const s of api.subjects){
  const old=api.original_sources.find(w=>w.module===s.module),cur=whole.get(s.module);
  check(s.module+" old identity",equal(textPin(old.full_source),old.source));
  check(s.module+" new identity",equal(textPin(cur.full_source),s.source));
  for(const key of ["imports","options","literal_ordered_audits"]){
   const pattern=key==="imports"?/^import (.+)$/gm:key==="options"?/^set_option .+$/gm:/^#print axioms .+$/gm;
   const extract=raw=>[...raw.matchAll(pattern)].map(x=>key==="imports"?x[1]:x[0]);
   check(s.module+" unchanged "+key,equal(extract(old.full_source),extract(cur.full_source)));
   check(s.module+" declared "+key,equal(extract(cur.full_source),s[key]));
  }
  const ods=parse(s.module,old.source,old.full_source),nds=parse(s.module,s.source,cur.full_source);
  check(s.module+" declaration count",ods.length===nds.length);
  ods.forEach((d,i)=>check(s.module+" header "+d.name,equal([d.name,d.kind,d.visibility,d.full_type],[nds[i].name,nds[i].kind,nds[i].visibility,nds[i].full_type])));
  const inv=api.whole_source_inverse_body.repair_rows.find(r=>r.index===s.original59_index);
  let f=old.full_source;for(const [i,op]of inv.operations.entries()){check(s.module+" forward span "+i,f.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);f=f.slice(0,op.offset_utf16)+op.after+f.slice(op.offset_utf16+op.before.length);}
  check(s.module+" whole forward",f===cur.full_source);
  let r=cur.full_source;for(const [i,op]of inv.operations.slice().reverse().entries()){check(s.module+" inverse span "+i,r.slice(op.offset_utf16,op.offset_utf16+op.after.length)===op.after);r=r.slice(0,op.offset_utf16)+op.before+r.slice(op.offset_utf16+op.after.length);}
  check(s.module+" whole inverse",r===old.full_source);
  const ev=api.original_evidence.owned_originals.find(e=>e.index===s.original59_index);
  for(const key of ["receipt","consumed","stdout","stderr"])check(s.module+" evidence hash "+key,equal(textPin(ev[key].raw),ev[key].pin));
  check(s.module+" receipt source",equal(ev.receipt.data.source,old.source));
  check(s.module+" rejected",ev.receipt.data.status==="REJECTED"&&ev.receipt.data.original_invocations===1&&ev.receipt.data.adoptable_object===false);
  check(s.module+" empty stderr",ev.stderr.raw==="");
  check(s.module+" source consumed",ev.consumed.data.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&ev.consumed.data.reentry_allowed===false);
  check(s.module+" frozen target",equal(ev.consumed.data.target,api.original_evidence.selected_original_targets.find(t=>t.index===s.original59_index)));
  check(s.module+" batch receipt",equal(ev.receipt.data,api.original_evidence.full_batch.results.find(t=>t.source.git_blob===old.source.git_blob)));
  check(s.module+" fresh identity",!context.observedConsumed.has(s.source.git_blob));
  check(s.module+" not accepted",!context.priorSources.has(s.source.git_blob));
 }
 for(const w of api.whole_sources){
  check(w.module+" whole-source identity",equal(textPin(w.full_source),w.source));
  check(w.module+" actual imports",equal([...w.full_source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),w.imports));
 }
 for(const d of [...api.own_declarations,...api.retained_defining_contracts]){
  const w=whole.get(d.module);
  check(d.qualified_name+" exact declaration",!!w&&w.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
  check(d.qualified_name+" nonempty header",d.full_type.trim().length>0&&d.full_declaration.startsWith(d.full_type));
  check(d.qualified_name+" declaration identity",equal(textPin(d.full_declaration),{git_blob:d.declaration_identity.git_blob,bytes:d.declaration_identity.bytes,sha256:d.declaration_identity.sha256}));
 }
 for(const a of api.private_helper_bindings){
  const use=whole.get(a.use_module),def=whole.get(a.defining_module),target=whole.get(a.target_module);
  check(a.use_module+" alias line "+a.alias,use.full_source.includes(a.full_local_binding));
  check(a.alias+" exact elaborator",def.full_source.includes(a.full_elaborator));
  check(a.alias+" private target",a.target_declaration.visibility==="private"&&target.full_source.includes(a.target_declaration.full_declaration));
  for(const [kind,route]of [["alias",a.import_route],["target",a.target_route]])for(let i=1;i<route.length;i++)check(a.alias+" "+kind+" route "+i,context.moduleMap[route[i-1]].imports.includes(route[i]));
 }
 for(const s of api.supplier_evidence){
  check(s.module+" original receipt hash",equal(textPin(s.receipt.raw),s.receipt.pin));
  check(s.module+" original stdout hash",equal(textPin(s.stdout.raw),s.stdout.pin));
  check(s.module+" original marker hash",equal(textPin(s.consumed.raw),s.consumed.pin));
  check(s.module+" batch exact",equal(s.receipt.data,s.original_batch_result));
  check(s.module+" pass receipt",s.receipt.data.status==="PASS"&&s.receipt.data.exit_code===0&&s.receipt.data.original_invocations===1&&s.receipt.data.adoptable_object===true);
  const obj=s.receipt.data.candidate_object,p=s.published_original_object;
  check(s.module+" object publication",equal(obj,{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256})&&p.published_git_blob===p.git_blob);
  check(s.module+" ordered audit names",equal(s.receipt.data.printed_axioms.map(x=>x.declaration),context.moduleMap[s.module].audits));
  s.receipt.data.printed_axioms.forEach((a,i)=>check(s.module+" clean audit "+i,a.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
 }
 const seen=new Set(api.current_boundary.external_modules);
 for(const n of api.current_boundary.project_cone){for(const imp of n.imports)check(n.module+" topological import "+imp,seen.has(imp));seen.add(n.module);}
 for(const p of api.current_boundary.prior_registry_projection)check(p.module+" exact prior provider",equal(p,context.priorRegistry.find(x=>x.module===p.module)));
 check("40 unchanged headers",api.all_original_decl_headers_preserved===40);
 check("16 ordered audits",api.subjects.reduce((n,s)=>n+s.audits.length,0)===16);
 check("no review execution",Object.entries(api.execution).every(([k,v])=>v===0||v===false));
 return {schema:"P196_NATIVE59_ACTUAL_3_8_14_STATIC_CHECKS_V1",checks:out,count:out.length,failed:out.filter(x=>!x.passed).length};
}
