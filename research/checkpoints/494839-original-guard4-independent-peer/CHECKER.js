function checkGuard4(I,H){
const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,b)=>checks.push({name,pass:!!b}),hash=H.textPin;
const pin=(name,raw,p)=>eq(name,hash(raw),{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),get=p=>I.available[typeof p==="string"?p:p.git_blob],json=p=>JSON.parse(get(p));
function block(raw,name){const ls=raw.split("\n"),p=ls.findIndex(l=>new RegExp("^(?:def|class) "+name+"(?:\\(|:)").test(l));if(p<0)throw Error("Missing "+name);let q=p+1;for(;q<ls.length;q++)if(ls[q]&&!/^\s|^#/.test(ls[q]))break;return ls.slice(p,q).join("\n").trimEnd();}
function assignment(raw,name){const rows=raw.split("\n").filter(l=>new RegExp("^"+name+"=").test(l));if(rows.length!==1)throw Error("Assignment "+name);return JSON.parse(rows[0].slice(rows[0].indexOf("=")+1));}
function applyOperations(label,raw,ops){let t=raw;for(const[i,o]of ops.entries()){eq(label+".before."+i,t.slice(o.offset,o.offset+o.before.length),o.before);t=t.slice(0,o.offset)+o.after+t.slice(o.offset+o.before.length);}let r=t;for(const[i,o]of [...ops].reverse().entries()){eq(label+".after."+i,r.slice(o.offset,o.offset+o.after.length),o.after);r=r.slice(0,o.offset)+o.before+r.slice(o.offset+o.after.length);}eq(label+".reverse",r,raw);return t;}
const names=s=>[...s.matchAll(/^(?:def|class) (\w+)/gm)].map(x=>x[1]);
const m=JSON.parse(I.manifest),s=JSON.parse(I.selection),a=JSON.parse(I.authority),v=JSON.parse(I.inverse),wi=JSON.parse(I.workflowInverse),it=JSON.parse(I.interface),template=JSON.parse(I.template),types=JSON.parse(I.types),bundle=JSON.parse(I.bundle);
const r1=json(m.restoration),r2=json(m.guard2_restoration),r3=json(m.guard3_restoration),p1=json(r1.original_manifest),p2=json(r2.original_manifest),p3=json(r3.original_manifest),b1=json(r1.batch),b2=json(r2.batch),b3=json(r3.batch);

pin("parent controller identity",I.parentController,v.parent);
pin("current controller identity",I.controller,v.current);
eq("complete historical before",v.complete_before,I.parentController);
eq("complete current after",v.complete_after,I.controller);
eq("whole forward",applyOperations("controller",I.parentController,v.operations),I.controller);
eq("whole operation count",v.operations.length,5);
eq("parent block count",names(I.parentController).length,25);
eq("current block count",names(I.controller).length,26);
eq("all historical block names retained",names(I.controller).filter(n=>names(I.parentController).includes(n)),names(I.parentController));
eq("one added function",names(I.controller).filter(n=>!names(I.parentController).includes(n)),["restore_original_guard3_passes"]);
eq("exact three changed existing functions",names(I.parentController).filter(n=>block(I.parentController,n)!==block(I.controller,n)),["activation_guard","validate_inputs","main"]);
eq("SafeRedirect class retained",block(I.controller,"SafeRedirect"),block(I.parentController,"SafeRedirect"));
eq("21 donor functions",v.unchanged_functions.length,21);
for(const d of v.unchanged_functions){eq("unchanged function "+d.name,block(I.parentController,d.name),block(I.controller,d.name));pin("donor function pin "+d.name,block(I.controller,d.name)+"\n",d.pin);}
eq("activation filename only",block(I.controller,"activation_guard"),block(I.parentController,"activation_guard").replace("original-guard3-ACTIVATE.json","original-guard4-ACTIVATE.json"));
for(const n of ["validate_inputs","main"]){eq(n+" component forward",applyOperations(n,block(I.parentController,n),v.component_operations[n]),block(I.controller,n));}
pin("new third restorer component",block(I.controller,"restore_original_guard3_passes")+"\n",v.added_function.source);
eq("new restorer exact already reviewed source",block(I.controller,"restore_original_guard3_passes")+"\n",get(v.added_function.source));
eq("failure tail literal",I.controller.slice(I.controller.indexOf('\nif __name__ == "__main__":')),I.parentController.slice(I.parentController.indexOf('\nif __name__ == "__main__":')));
pin("workflow parent",I.parentWorkflow,wi.parent);pin("workflow current",I.workflow,wi.current);
eq("workflow complete before",wi.complete_before,I.parentWorkflow);eq("workflow complete after",wi.complete_after,I.workflow);
eq("workflow twelve-operation forward",applyOperations("workflow",I.parentWorkflow,wi.operations),I.workflow);
eq("workflow exact edit count",wi.operations.length,12);
eq("repository",assignment(I.controller,"REPO"),"taco-jpg/p196-algorithm");
eq("task global",assignment(I.controller,"TASK"),m.task);
eq("workflow path global",assignment(I.controller,"WORKFLOW_PATH"),m.workflow_path);
eq("checkpoint path global",assignment(I.controller,"CHECKPOINT_ROOT"),m.checkpoint_root);
eq("manifest global",assignment(I.controller,"MANIFEST_PIN"),hash(I.manifest));
eq("authority global",assignment(I.controller,"AUTHORITY_PIN"),hash(I.authority));
eq("disabled author status",assignment(I.controller,"PLAN_STATUS"),"DISABLED_PENDING_ROOT_FREEZE");
ok("official SDK exact",I.controller.includes('OFFICIAL_SDK_MODULES=("Std","Lean")'));


const expectedCounts={restored_fresh_objects:12,restored_object_bytes:20784576,restored_original_ordered_axioms:195,prior_core_public_types:19,prior_guard3_public_types:39,prior_imported_public_types:58,dependency_cache_sources:0,new_guard_sources:8,source_processes_max:8,dependency_ordered_axioms:0,new_guard_ordered_axioms:66,total_source_ordered_axioms:66,source_bytes:60546,imported_type_audits_max:8,core_public_types:0,new_public_types:118};
eq("manifest exact counts",m.counts,expectedCounts);
eq("selection exact counts",s.counts,expectedCounts);
eq("authority exact counts",a.counts,expectedCounts);
eq("interface exact counts",it.counts,expectedCounts);
eq("unchanged process limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
for(const k of ["selection","counts","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","source_reviews"])eq("authority joins "+k,m[k],a[k]);
for(const k of ["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","source_bundle","public_types","source_reviews"])eq("selection joins "+k,m[k],s[k]);
eq("manifest identity in authority",a.manifest,hash(I.manifest));eq("selection identity in manifest",m.selection,hash(I.selection));
eq("source bundle identity",m.source_bundle,hash(I.bundle));eq("type contracts identity",m.public_types,hash(I.types));
eq("authority owner",a.owner,"root494839");eq("task agreement",[a.task,s.task,it.task,template.task],[m.task,m.task,m.task,m.task]);
eq("disabled authority",a.status,"DISABLED_PENDING_ROOT_FREEZE");eq("not execution-authorized",a.execution_authorized,false);
eq("dependency cache authorization",a.dependency_cache_rebuild_authorized,false);
eq("one entry maximum",a.source_invocations_per_identity_in_this_run,1);
eq("zero provider reexecution",a.restored_provider_compiler_invocations,0);
eq("no historical ledger mutation",a.historical_registry_or_ledger_writes,0);
eq("no historical-object identity assertion",a.historical_objects_copied,0);
eq("no prior type audit reexecution",a.prior_imported_type_audit_reexecutions,0);
eq("no retry",a.automatic_retry_allowed,false);
eq("no separate official checker",a.separate_official_object_checker,false);
eq("workflow single run",a.workflow_run_number,1);eq("attempt one",a.run_attempt,1);
eq("all source peers closed metadata",m.source_reviews.all_selected_source_peers_closed,true);
eq("prior1 runtime literal",m.runtime,p1.runtime);eq("prior2 runtime literal",m.runtime,p2.runtime);eq("prior3 runtime literal",m.runtime,p3.runtime);
for(const[n,p]of [["prior1",p1],["prior2",p2],["prior3",p3]])eq(n+" limits literal",p.limits,m.limits);
eq("Guard2 inherited restorer",p2.restoration,m.restoration);eq("Guard3 inherited restorer1",p3.restoration,m.restoration);eq("Guard3 inherited restorer2",p3.guard2_restoration,m.guard2_restoration);
const ledger=json(m.current_consumption_context),history=json(m.historical_dependency_authority);
eq("earlier consumption count",ledger.count,803);eq("consumption list exact cardinality",ledger.consumed_source_ids.length,803);eq("consumption uniqueness",new Set(ledger.consumed_source_ids).size,803);
eq("historical reference status",history.status,"ALL_47_TRANSITIVE_NONSTD_PROVIDER_PAIRS_MATCH_PREVIOUS_ACCEPTANCE");eq("historical47 count",history.records.length,47);eq("historical47 no provider calls",history.provider_native_calls,0);
const runExpected=[
 {run:52932851288,head:"56565d7b06b2dcefe605af6047f0139a7272a8fd",indices:[0,1,2,3,4,5,6,7],statuses:["PASS","PASS","PASS","PASS","PASS","PASS","PASS","REJECTED"],uninvoked:[8,9,10,11,12,13,14,15,16]},
 {run:52936714817,head:"c0bf360d6f944af9b646794a78ab0c9a099430eb",indices:[0,1,2,3],statuses:["PASS","PASS","REJECTED","REJECTED"],uninvoked:[4,5,6,7]},
 {run:52939475273,head:"1b8dd7f25b463b8a494349ea2b124aa01b0043f0",indices:[0,1,2,4,5],statuses:["PASS","PASS","REJECTED","PASS","REJECTED"],uninvoked:[3]}
];
for(const[i,b]of[b1,b2,b3].entries()){
 const e=runExpected[i],r=[r1,r2,r3][i];eq("original run "+i,b.run_id,e.run);eq("original head "+i,b.head,e.head);eq("original attempt "+i,b.attempt,1);
 eq("original manifest "+i,b.manifest,r.original_manifest);eq("original selection "+i,b.selection,r.original_selection);
 eq("original invoked positions "+i,b.results.map(x=>x.index),e.indices);eq("original statuses "+i,b.results.map(x=>x.status),e.statuses);
 eq("original explicit uninvoked positions "+i,b.uninvoked.map(x=>x.index),e.uninvoked);
 ok("original explicit zero-entry "+i,b.uninvoked.every(x=>x.status==="EXPLICIT_UNINVOKED"&&x.compiler_invocations===0));
}
eq("prior Core19 audit exact",m.prior_core_public_type_audit,r2.prior_core_type_audit);
eq("prior Guard3 39 audits exact",m.prior_guard3_public_type_audits,r3.prior_public_type_audits);
eq("original2 type audit exact",b2.imported_type_audit_results,[r2.prior_core_type_audit.receipt]);
eq("original3 type audit exact",b3.imported_type_audit_results,r3.prior_public_type_audits.map(x=>x.receipt));
eq("restoration source rows",[r1.rows.length,r2.rows.length,r3.rows.length],[7,2,3]);
const restored=[...r1.rows,...r2.rows,...r3.rows],ready=new Set(["Std","Lean"]);
eq("restored unique modules",new Set(restored.map(x=>x.module)).size,12);
eq("restored bytes",restored.reduce((a,x)=>a+x.object.bytes,0),20784576);
eq("restored source audit total",restored.reduce((a,x)=>a+x.audits.length,0),195);
for(const[i,r]of restored.entries()){ok("restored dependency closure "+r.module,r.imports.every(n=>ready.has(n)));eq("restored no compiler call "+i,r.source_compiler_calls_in_followup,0);ready.add(r.module);}
const ids=m.build_order.map(x=>x.source.git_blob),entered=new Set([...b1.results,...b2.results,...b3.results].map(x=>x.source.git_blob));
eq("exact eight source identities",ids,I.expected.subjects.map(x=>x.source.git_blob));eq("all subject IDs unique",new Set(ids).size,8);
eq("authority IDs",a.source_ids,ids);eq("authority guard IDs",a.new_guard_source_ids,ids);eq("empty dependency IDs",a.dependency_cache_source_ids,[]);
ok("no selected identity consumed before",ids.every(x=>!ledger.consumed_source_ids.includes(x)&&!entered.has(x)));
eq("bundle subject count",bundle.rows.length,8);eq("bundle byte total",bundle.source_byte_total,60546);
eq("source total bytes",m.build_order.reduce((a,t)=>a+t.source.bytes,0),60546);eq("source audit total",m.build_order.reduce((a,t)=>a+t.audits.length,0),66);
for(const[i,t]of m.build_order.entries()){
 const e=I.expected.subjects[i],r=bundle.rows[i],raw=get(t.source);
 pin("actual subject identity "+i,raw,t.source);eq("subject catalog identity "+i,t.source,e.source);eq("subject catalog module "+i,t.module,e.module);
 eq("subject index "+i,[t.index,t.new_subject_index],[i,i]);eq("subject role "+i,t.role,"new_guard_source");eq("subject path "+i,t.relative_source,t.module.replaceAll(".","/")+".lean");
 eq("subject imports "+i,t.imports,e.imports);eq("subject exact audit names "+i,t.audits,e.audits);ok("subject topological imports "+i,t.imports.every(n=>ready.has(n)));
 eq("subject options "+i,raw.split("\n").filter(x=>x.startsWith("set_option ")),t.options);
 eq("subject literal audit lines "+i,raw.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits);
 eq("bundle full subject bytes "+i,r.full_source,raw);eq("bundle identity "+i,r.source,t.source);eq("bundle module "+i,r.module,t.module);eq("bundle role "+i,r.role,t.role);
 ok("subject no proof bypass "+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(raw));
 if(i<3){
  const oi=[2,3,5][i],p=p3.build_order[oi];eq("measured original index "+i,t.original_guard3_index,oi);
  eq("whole historical descriptor "+i,t.historical_guard3_descriptor,p);eq("historical source "+i,t.original_guard3_source,p.source);
  for(const k of ["imports","options","audits","literal_ordered_audits"])eq("historical unchanged "+i+" "+k,t[k],p[k]);
  if(i===1){const u=b3.uninvoked[0];eq("unchanged noentry source",t.source,u.source);eq("unchanged noentry module",t.module,u.module);eq("unchanged noentry disposition",t.original_guard3_disposition,"EXPLICIT_UNINVOKED");eq("unchanged noentry status",t.status,"UNCHANGED_EXPLICIT_UNINVOKED");eq("unchanged noentry partition",t.partition,"guard3_explicit_uninvoked");}
  else{
   const z=t.measured_repair,vv=json(z.inverse),old=get(t.original_guard3_source),br=b3.results.find(x=>x.index===oi);
   eq("measured old status "+i,br.status,"REJECTED");eq("measured old identity "+i,br.source,t.original_guard3_source);
   eq("measured fresh status "+i,t.status,"FRESH_MEASURED_REPAIR_UNCOMPILED");eq("measured partition "+i,t.partition,"measured_guard3_repair");
   eq("measured inverse old identity "+i,vv.original,t.original_guard3_source);eq("measured inverse fresh identity "+i,vv.successor,t.source);
   eq("measured inverse complete old "+i,i===0?vv.original_source:vv.complete_original,old);
   eq("measured inverse complete fresh "+i,i===0?vv.successor_source:vv.complete_successor,raw);
   let whole=old;for(const[k,o]of vv.operations.entries()){eq("measured unique span "+i+"."+k,whole.split(o.before).length-1,1);whole=whole.replace(o.before,o.after);}eq("measured whole forward "+i,whole,raw);
   eq("measured operation cardinality "+i,vv.operations.length,i===0?1:3);
   for(const key of ["receipt","stdout"]){const pp=vv.evidence[key];eq("measured evidence pin "+i+" "+key,{git_blob:pp.git_blob,bytes:pp.bytes,sha256:pp.sha256},z["original_"+key]);pin("measured evidence actual bytes "+i+" "+key,get(z["original_"+key]),z["original_"+key]);}
  }
 }else if(i<6){
  const api=json(t.author_api),s0=api.subjects.find(x=>x.module===t.module);
  eq("image exact API source "+i,s0.source,t.source);eq("image exact whole source "+i,s0.source_text,raw);eq("image API imports "+i,s0.imports,t.imports);
  eq("image resolved audit names "+i,api.audits.filter(x=>x.module===t.module).map(x=>x.expected_stdout_name),t.audits);
  eq("image partition "+i,t.partition,"new_forward_image");eq("image uncompiled "+i,t.status,"FRESH_NEW_SOURCE_UNCOMPILED");
 }else{
  const api=json(t.author_api);eq("H2 exact source identity "+i,api.source,t.source);eq("H2 module "+i,api.module,t.module);eq("H2 imports "+i,api.imports,t.imports);
  eq("H2 exact audits "+i,api.audits,i===6?t.literal_ordered_audits:t.audits);eq("H2 uncompiled "+i,t.status,"FRESH_NEW_SOURCE_UNCOMPILED");eq("H2 partition "+i,t.partition,"new_two_step_refinement");
 }
 ready.add(t.module);
}

  function leanMask(raw){
    let out="",mode="",depth=0;
    for(let i=0;i<raw.length;i++){
      const c=raw[i],d=raw[i+1];
      if(mode==="line"){out+=c==="\n"?"\n":" ";if(c==="\n")mode="";continue;}
      if(mode==="str"){if(c==="\\"){out+=" ";if(i+1<raw.length){i++;out+=raw[i]==="\n"?"\n":" ";}}else{out+=c==="\n"?"\n":" ";if(c==='"')mode="";}continue;}
      if(depth){if(c==="/"&&d==="-"){out+="  ";i++;depth++;}else if(c==="-"&&d==="/"){out+="  ";i++;depth--;}else out+=c==="\n"?"\n":" ";continue;}
      if(c==="-"&&d==="-"){mode="line";out+="  ";i++;}
      else if(c==="/"&&d==="-"){depth=1;out+="  ";i++;}
      else if(c==='"'){mode="str";out+=" ";}
      else out+=c;
    }
    if(depth||mode==="str")throw Error("Unclosed Lean lexical mask");
    return out;
  }
  const allLeanDeclarations=new Map();
  function leanAudits(raw,module){
    const ls=leanMask(raw).split("\n"),stack=[],decl=new Map(),printed=[];let ns="";
    for(const l of ls){
      let t=l.match(/^\s*namespace\s+(\S+)\s*$/);
      if(t){stack.push(ns);ns=t[1].startsWith("_root_.")?t[1].slice(7):(ns?ns+".":"")+t[1];continue;}
      if(/^\s*section(?:\s+\S+)?\s*$/.test(l)){stack.push(ns);continue;}
      if(/^\s*end(?:\s+\S+)?\s*$/.test(l)){if(!stack.length)throw Error("Unmatched end "+module);ns=stack.pop();continue;}
      t=l.match(/^\s*(?:@\[[^\n]*\]\s*)?((?:(?:private|protected|noncomputable)\s+)*)(?:def|abbrev|theorem|lemma|structure|inductive|class|opaque)\s+([^\s(:{]+)/);
      if(t)decl.set((ns?ns+".":"")+t[2],/\bprivate\b/.test(t[1]));
      t=l.match(/^\s*#print axioms\s+(\S+)\s*$/);
      if(t)printed.push({literal:t[1],ns});
    }
    if(stack.length)throw Error("Unclosed scope "+module);
    for(const [name,isPrivate] of decl)allLeanDeclarations.set(name,isPrivate);
    return printed.map(p=>{
      let ns=p.ns,candidates=[];while(ns){candidates.push(ns+"."+p.literal);ns=ns.includes(".")?ns.slice(0,ns.lastIndexOf(".")):"";}
      candidates.push(p.literal.replace(/^_root_\./,""));const found=candidates.find(x=>allLeanDeclarations.has(x));
      if(!found)throw Error("Audit declaration unresolved "+module+" "+p.literal);
      return allLeanDeclarations.get(found)?"_private."+module+".0."+found:found;
    });
  }
  function topToken(raw,token){
    const masked=leanMask(raw);let d=0;
    for(let i=0;i<masked.length;i++){
      if(!d&&masked.startsWith(token,i))return i;
      if("({[".includes(masked[i]))d++;else if(")}]".includes(masked[i]))d--;
    }return -1;
  }
  function header(raw,row){
    let chunk=raw.slice(row.source_start_utf16);
    let ends=[topToken(chunk,":="),topToken(chunk," where"),topToken(chunk,"\n  |")].filter(x=>x>=0);
    if(!ends.length)throw Error("Missing declaration delimiter "+row.name);
    return chunk.slice(0,Math.min(...ends)).trimEnd().replace(/^@\[[^\n]*\]\s*/,"");
  }
  function expectedExample(full,row){
    if(row.name==="P196.OriginalArithmeticGuard.Word")return "example : Type := @"+row.name;
    let tail=full.replace(/^(?:(?:noncomputable|protected)\s+)?(?:def|abbrev|theorem|lemma|structure|inductive)\s+[^\s(:{]+\s*/,"");
    let p=topToken(tail,":");if(p<0)throw Error("Missing result type "+row.name);
    let bs=tail.slice(0,p).trim(),res=tail.slice(p+1).trim();
    return "example : "+(bs?"∀ "+bs+", ":"")+res+" := @"+row.name;
  }

const norm=x=>x.trim().replace(/\s+/g," ");
function scopesForExamples(raw){
 const lines=leanMask(raw).split("\n"),scopes=[],stack=[];let ns="",off=0;
 for(const line of lines){let q=line.match(/^namespace\s+(\S+)\s*$/);
  if(q){stack.push(ns);ns=q[1].startsWith("_root_.")?q[1].slice(7):(ns?ns+".":"")+q[1];}
  else if(/^section(?:\s+\S+)?\s*$/.test(line))stack.push(ns);
  else if(/^end(?:\s+\S+)?\s*$/.test(line)){if(!stack.length)throw Error("Unmatched driver end");ns=stack.pop();}
  if(/^example\s*:/.test(line))scopes.push({offset:off,namespace:ns});
  off+=line.length+1;
 }
 if(stack.length)throw Error("Unclosed driver scope");return scopes;
}
function namespaceBefore(raw,offset){const ls=leanMask(raw.slice(0,offset)).split("\n"),stack=[];let ns="";for(const line of ls){let q=line.match(/^namespace\s+(\S+)\s*$/);if(q){stack.push(ns);ns=q[1].startsWith("_root_.")?q[1].slice(7):(ns?ns+".":"")+q[1];}else if(/^section(?:\s+\S+)?\s*$/.test(line))stack.push(ns);else if(/^end(?:\s+\S+)?\s*$/.test(line)){if(!stack.length)throw Error("Unmatched source end");ns=stack.pop();}}return ns;}
const overrides={
 "P196.OriginalForwardImage.Mask":"example : ∀ (n : Nat), Type := @P196.OriginalForwardImage.Mask",
 "P196.OriginalForwardImage.NFA":"example : ∀ (S : Type), Type := @P196.OriginalForwardImage.NFA",
 "P196.OriginalForwardImage.SmallState":"example : Type := @P196.OriginalForwardImage.SmallState",
 "P196.OriginalForwardImage.ImageState":"example : ∀ (N : Nat), Type := @P196.OriginalForwardImage.ImageState"
};
eq("new public types exact distribution",types.new_modules.map(x=>x.rows.length),[18,9,10,27,16,24,12,2]);
eq("complete 118 type declarations",types.new_modules.reduce((n,x)=>n+x.rows.length,0),118);
eq("type core19 retained",types.core.rows.length,19);
eq("prior typed modules distribution",types.prior_guard3_passed_modules.map(x=>x.rows.length),[15,18,6]);
eq("driver type counts",types.drivers.map(x=>x.public_type_count),[18,9,10,27,16,24,12,2]);
eq("manifest all drivers",m.new_source_public_type_audits,types.drivers);
eq("manifest whole module-driver map",m.public_type_audits_by_module,Object.fromEntries(m.build_order.map((x,i)=>[x.module,types.drivers[i]])));
const oldTypes=json(p3.public_types);
eq("prior Core type contracts literal",types.core,oldTypes.core);
eq("prior PASS type contracts literal",types.prior_guard3_passed_modules,[0,1,4].map(i=>oldTypes.new_modules[i]));
let overrideCount=0;
for(const[i,t]of m.build_order.entries()){
 const e=I.expected.subjects[i],tr=types.new_modules[i],raw=get(t.source),d=types.drivers[i],driver=get(d.source);
 eq("type module identity "+i,tr.module,t.module);eq("type source identity "+i,tr.source,t.source);
 eq("whole independently extracted named headers "+i,tr.rows.map(r=>({name:r.name,kind:r.kind,source_start_utf16:r.source_start_utf16,full_type:r.full_type})),e.public_types.map(r=>({name:r.qualified_name,kind:r.kind,source_start_utf16:r.source_start_utf16,full_type:r.full_type})));
 eq("source fully resolved audits "+i,leanAudits(raw,t.module),t.audits);
 pin("type driver actual identity "+i,driver,d.source);
 eq("type driver sole import "+i,[...leanMask(driver).matchAll(/^import\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/)),[t.module]);
 eq("selected driver descriptor "+i,t.public_type_audit,d);eq("driver declared type count "+i,d.public_type_count,tr.rows.length);eq("driver audit list "+i,d.audits,t.audits);
 eq("driver exact ordered printed commands "+i,driver.split("\n").filter(x=>x.startsWith("#print axioms ")),t.audits.map(x=>"#print axioms "+x));
 const examples=[...driver.matchAll(/^example\s*:[\s\S]*?\s*:=\s*@([A-Za-z0-9_.']+)/gm)],scopes=scopesForExamples(driver);
 eq("driver exact example count "+i,examples.length,tr.rows.length);eq("driver example namespace count "+i,scopes.length,tr.rows.length);
 const masker=leanMask(driver),forbidden=/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval|#reduce|def|theorem|lemma|opaque|instance)\b/m;
 ok("type driver no proof body or execution "+i,!forbidden.test(masker));
 for(const[j,row]of tr.rows.entries()){
  const full=header(raw,row);eq("independent outer declaration header "+row.name,full,row.full_type);
  const override=overrides[row.name]; let expected=override||expectedExample(full,row);
  if(row.name.startsWith("P196.OriginalForwardImage.NFA.")){ok("source namespace variable S "+row.name,raw.includes("namespace NFA\nvariable {S : Type}"));ok("declaration uses namespace S "+row.name,full.split(/[^A-Za-z0-9_]/).includes("S"));expected=expected.replace("example : ∀ ","example : ∀ {S : Type} ");}
  eq("complete driver example type "+row.name,norm(examples[j][0]),norm(expected));
  eq("complete driver reference "+row.name,examples[j][1],row.name);
  const ns=namespaceBefore(raw,row.source_start_utf16);
  eq("driver original namespace "+row.name,scopes[j].namespace,ns);
  if(row.example)eq("metadata example full text "+row.name,norm(row.example),norm(expected));
  if(row.namespace)eq("metadata namespace "+row.name,row.namespace,ns);
  if(override){overrideCount++;eq("explicit inferred-type override "+row.name,norm(row.explicit_type_audit_override),norm(override));}
  else ok("no unexpected type override "+row.name,!row.explicit_type_audit_override);
 }
}
eq("exact four inferred-type overrides",overrideCount,4);
eq("prior Core audit not part of new driver set",types.drivers.some(d=>d.module==="P196OriginalGuardAudit.Core"),false);
for(const x of types.prior_guard3_passed_modules)ok("prior PASS not recompiled/audited "+x.module,!m.build_order.some(t=>t.module===x.module)&&!types.drivers.some(d=>get(d.source).split("\n")[0]==="import "+x.module));


const ai=JSON.parse(I.packet.authorIndex),api=JSON.parse(I.packet.authorAPI),map=JSON.parse(I.packet.map),append=JSON.parse(I.packet.append),di=JSON.parse(I.packet.dataInverse),wp=JSON.parse(I.packet.workflowPeerIndex),wr=JSON.parse(I.packet.workflowPeerReview);
const currentRaws={controller:I.controller,authority:I.authority,manifest:I.manifest,selection:I.selection,workflow:I.workflow,activation_template:I.template,controller_inverse:I.inverse,workflow_inverse:I.workflowInverse,restoration:get(m.guard3_restoration),restoration_helper:get(v.added_function.source),restoration_inverse:get(v.added_function.whole_inverse)};
for(const[k,raw]of Object.entries(currentRaws)){pin("interface exact "+k,raw,it.pins[k]);eq("API interface pin "+k,api.pins[k],it.pins[k]);if(ai[k])eq("index current "+k,ai[k],it.pins[k]);}
eq("API source subjects",api.source_subjects,m.build_order);eq("API source carrier",api.full_source_custody,m.source_bundle);eq("API type carrier",api.all_public_type_contracts,m.public_types);
eq("API counts",api.counts,m.counts);eq("API preservation source peers",api.preservation.source_peers,m.source_reviews);
eq("API exact function count",api.functions.length,25);eq("API exact function names",api.functions.map(x=>x.name),names(I.controller).filter(x=>x!=="SafeRedirect"));
for(const f of api.functions){eq("API complete function source "+f.name,f.whole_source,hash(I.controller));pin("API function text pin "+f.name,block(I.controller,f.name)+"\n",f.whole_body);eq("API function signature "+f.name,f.signature,block(I.controller,f.name).split("\n")[0]);}
eq("API literal donor list",api.preservation.top_level_function_names,v.unchanged_functions.map(x=>x.name));
eq("API process counts",api.compiler_process_counts,{dependency_provider:0,new_source_max:8,new_imported_type_audit_max:8,prior_imported_type_audit:0,automatic_retries:0});
eq("API no source/control evaluation",api.source_or_controller_execution,false);
const expectedNodes=[...restored.map(x=>({module:x.module,role:"copied_prior_PASS",source:x.source,object:x.object,imports:x.imports})),...m.build_order.map(x=>({module:x.module,role:"new_subject",source:x.source,index:x.index,imports:x.imports}))];
eq("complete dependency nodes",api.dependency_graph.nodes,expectedNodes);eq("dependency node count",api.dependency_graph.node_count,20);
const nodeMap=Object.fromEntries(expectedNodes.map(x=>[x.module,x])),edges=[];
for(const x of expectedNodes)for(const dep of x.imports){const y=nodeMap[dep];edges.push({from:x.module,to:dep,supplier:y?{role:y.role,source:y.source,object:y.object||null,index:y.index===undefined?null:y.index}:{role:"official_lean_sdk"}});}
eq("complete dependency edges",api.dependency_graph.edges,edges);eq("dependency edge count",api.dependency_graph.edge_count,27);eq("no missing",api.dependency_graph.missing,[]);eq("no cycles",api.dependency_graph.cycles,[]);
eq("root freeze exact documented protocol",api.root_freeze,it.freeze_protocol);eq("root activation exact protocol",api.root_activation,it.activation_protocol);
eq("disabled template status",template.status,"DISABLED_TEMPLATE_NOT_AN_ACTIVATION");eq("disabled stage placeholder",template.stage_commit,"ROOT_PREPARED_COMMIT_SHA");
for(const k of ["controller","authority","manifest","selection","workflow"])eq("disabled template exact "+k,template[k],it.pins[k]);
eq("disabled template no retry",template.automatic_retry_allowed,false);
eq("whole data inverse documents",di.documents.map(x=>x.name),["selection","manifest","authority","public_types","source_bundle"]);
const documentRaw={selection:I.selection,manifest:I.manifest,authority:I.authority,public_types:I.types,source_bundle:I.bundle};
for(const d of di.documents){
 pin("data original whole identity "+d.name,d.complete_before,d.original);pin("data current whole identity "+d.name,d.complete_after,d.current);eq("data current actual bytes "+d.name,d.complete_after,documentRaw[d.name]);
 let obj=JSON.parse(d.complete_before);
 for(const[o,x]of d.top_level_operations.entries()){
  eq("data key before presence "+d.name+"."+o,Object.prototype.hasOwnProperty.call(obj,x.key),x.before_present);
  if(x.before_present)eq("data key old value "+d.name+"."+o,obj[x.key],x.before);
  if(x.after_present)obj[x.key]=x.after;else delete obj[x.key];
 }
 eq("data full object forward "+d.name,obj,JSON.parse(d.complete_after));
 for(const[o,x]of [...d.top_level_operations].reverse().entries()){
  eq("data key after presence "+d.name+"."+o,Object.prototype.hasOwnProperty.call(obj,x.key),x.after_present);
  if(x.after_present)eq("data key new value "+d.name+"."+o,obj[x.key],x.after);
  if(x.before_present)obj[x.key]=x.before;else delete obj[x.key];
 }
 eq("data full object inverse "+d.name,obj,JSON.parse(d.complete_before));
}
eq("author map entry count",map.entries.length,46);eq("author append entry count",append.entries.length,5);eq("author append base identity",append.base_map,hash(I.packet.map));
const allEntries=[...map.entries,...append.entries],pathMap=new Map(allEntries.map(x=>[x.path,x]));
eq("no duplicate artifact path",pathMap.size,51);
ok("no live activation in author map",allEntries.every(x=>x.path!==m.activation_path));
for(const e of allEntries){eq("map regular blob "+e.path,[e.mode,e.type],["100644","blob"]);pin("map exact whole text "+e.path,get(e.sha),{git_blob:e.sha,bytes:e.bytes,sha256:e.sha256});}
for(const t of m.build_order)eq("mapped subject "+t.module,pathMap.get(m.checkpoint_root+"/sources/"+t.relative_source+".txt").sha,t.source.git_blob);
for(const d of types.drivers)eq("mapped driver "+d.module,pathMap.get(m.checkpoint_root+"/types/"+d.relative_source+".txt").sha,d.source.git_blob);
eq("mapped controller",pathMap.get(m.checkpoint_root+"/CONTROLLER.py").sha,hash(I.controller).git_blob);eq("mapped workflow",pathMap.get(m.workflow_path).sha,hash(I.workflow).git_blob);
eq("delegated workflow peer closed",wp.status,"CLOSED");eq("delegated peer exact workflow",wp.workflow,hash(I.workflow));eq("delegated peer exact inverse",wp.inverse,hash(I.workflowInverse));eq("delegated peer exact interface",wp.interface,hash(I.interface));eq("delegated peer findings",wp.findings,0);eq("delegated peer check count",wp.check_count,83);eq("delegated peer full review",wp.review,hash(I.packet.workflowPeerReview));eq("delegated review exact controller",wr.controller,hash(I.controller));


const frozenAuthority=JSON.parse(I.frozenAuthority),fa=hash(I.frozenAuthority),fc=hash(I.frozenController),fw=hash(I.frozenWorkflow);
eq("Root frozen authority exact identity",fa,{git_blob:"aa1dbb1445fd93256d3e481089d0d5dd191c8cd2",bytes:6901,sha256:"d37de1d92ef40c35be8f33a19fb76a8e79e6008ae0a4fef4aa6df261a9589447"});
eq("Root frozen controller exact identity",fc,{git_blob:"d94e4036cfc7675e577eac12bdb9c87aa8073836",bytes:78600,sha256:"72578519a4ab90c4136341ff5e7f8912cbdd29bb91be9b6243578a5971d270d4"});
eq("Root frozen workflow exact identity",fw,{git_blob:"cef636c97f0a7cdb643d37330b93a98d62bd77bb",bytes:3883,sha256:"b23489467a603524151e0a700cf365a1990b0d0d4e5e834dceefc8248607dadc"});
eq("Root authority changed keys",Object.keys(a).filter(k=>!H.equal(a[k],frozenAuthority[k])),["status","execution_authorized"]);
eq("Root authority same key set",Object.keys(frozenAuthority),Object.keys(a));
eq("Root status",frozenAuthority.status,"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE");eq("Root authorized",frozenAuthority.execution_authorized,true);
const freezeGroups=[
 {label:"authority",before:I.authority,after:I.frozenAuthority,edits:[['"status": "DISABLED_PENDING_ROOT_FREEZE"','"status": "ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'],['"execution_authorized": false','"execution_authorized": true']]},
 {label:"controller",before:I.controller,after:I.frozenController,edits:[['PLAN_STATUS="DISABLED_PENDING_ROOT_FREEZE"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"'],['AUTHORITY_PIN='+JSON.stringify(hash(I.authority)),'AUTHORITY_PIN='+JSON.stringify(fa)]]},
 {label:"workflow",before:I.workflow,after:I.frozenWorkflow,edits:[['CONTROLLER_PIN='+JSON.stringify(hash(I.controller)),'CONTROLLER_PIN='+JSON.stringify(fc)]]}
];
for(const g of freezeGroups){let x=g.before;for(const[i,[old,newer]]of g.edits.entries()){eq("Root freeze unique original "+g.label+"."+i,x.split(old).length-1,1);x=x.replace(old,newer);}eq("Root freeze complete forward "+g.label,x,g.after);for(const[i,[old,newer]]of [...g.edits].reverse().entries()){eq("Root freeze unique successor "+g.label+"."+i,x.split(newer).length-1,1);x=x.replace(newer,old);}eq("Root freeze complete reverse "+g.label,x,g.before);}
eq("Root frozen body names exact",names(I.frozenController),names(I.controller));
for(const n of names(I.controller))eq("Root frozen body literal "+n,block(I.frozenController,n),block(I.controller,n));
eq("Root frozen manifest literal",assignment(I.frozenController,"MANIFEST_PIN"),hash(I.manifest));
eq("Root frozen authority link",assignment(I.frozenController,"AUTHORITY_PIN"),fa);
eq("Root frozen status assignment",assignment(I.frozenController,"PLAN_STATUS"),"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE");
eq("Root workflow frozen controller linkage",JSON.parse(I.frozenWorkflow.split("\n").find(x=>x.trimStart().startsWith("CONTROLLER_PIN=")).trim().slice("CONTROLLER_PIN=".length)),fc);
eq("Root freeze changed no source selection",frozenAuthority.selection,hash(I.selection));
eq("Root freeze changed no manifest",frozenAuthority.manifest,hash(I.manifest));

return {checks,freezeGroups:freezeGroups.map(g=>({label:g.label,before:hash(g.before),after:hash(g.after),edits:g.edits}))};
}
