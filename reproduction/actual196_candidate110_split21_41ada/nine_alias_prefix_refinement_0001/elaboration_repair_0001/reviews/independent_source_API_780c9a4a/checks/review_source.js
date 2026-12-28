function reviewNineAliasProofTextRepair(K){
 const R=p=>load(K+"_raw:"+p),J=p=>load(K+"_json:"+p),H=Function(load("candidate_recovery_hash_helper_raw"))(),checks=[];
 const stable=v=>Array.isArray(v)?v.map(stable):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])])):v;
 const eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(stable(a))===JSON.stringify(stable(b)),actual:a,expected:b});
 const yes=(id,v)=>eq(id,!!v,true);
 const current=R("source"),old=R("oldSource"),delta=J("delta"),api=J("sourceAPI"),diag=J("diagnosis"),sections=J("diagnostics").sections,log=R("history/compiler_stage_log.raw"),receipt=J("history/compiler_stage_receipt.json"),custody=J("history/complete_custody_manifest.json"),inv=J("reference/accepted_import_inventory.json"),ready=J("history/prior_Root_source_readiness.json"),full=J("reference/Adaptive_Root_FULL.json");
 const scan=raw=>{
  const found=Array.from(raw.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)/gm));
  return found.map((m,i)=>{
   let end=i+1<found.length?found[i+1].index:raw.indexOf("\nend ",m.index);if(end<0)end=raw.length;
   const text=raw.slice(m.index,end),di=text.indexOf(":="),wi=text.indexOf(" where"),cut=di<0?wi:wi<0?di:Math.min(di,wi);
   if(cut<0)throw Error("Unsupported declaration boundary "+m[3]);
   return {name:m[3],kind:m[2],private:!!m[1],start:m.index,end,text,header:text.slice(0,cut),body:text.slice(cut)};
  });
 };
 let observed;
 try{
  const before=scan(old),after=scan(current);
  eq("17 declarations retained",after.length,17);eq("5 definitions retained",after.filter(x=>x.kind==="def").length,5);eq("12 theorems retained",after.filter(x=>x.kind==="theorem").length,12);
  eq("declaration order unchanged",after.map(x=>[x.private,x.kind,x.name]),before.map(x=>[x.private,x.kind,x.name]));
  const changed=[];
  for(let i=0;i<after.length;i++){
   const a=after[i],b=before[i],record=api.declarations[i];
   eq("unchanged exact declaration header "+a.name,a.header,b.header);
   eq("current API declaration "+a.name,[a.name,a.kind,a.private,a.header.trim()],[record.name,record.kind,record.private,record.header.trim()]);
   if(a.kind==="def")eq("unchanged exact definition "+a.name,a.text,b.text);
   else if(!delta.changed_bodies.includes(a.name))eq("unchanged exact proof body "+a.name,a.body,b.body);
   if(a.body!==b.body)changed.push(a.name);
  }
  eq("only two changed proof bodies",changed,["projected_new_tag_fixed","next_projection"]);
  eq("all source before first declaration unchanged",current.slice(0,after[0].start),old.slice(0,before[0].start));
  eq("imports unchanged",Array.from(current.matchAll(/^import (.+)$/gm),m=>m[1]),Array.from(old.matchAll(/^import (.+)$/gm),m=>m[1]));
  eq("declared current source imports",api.source_imports,Array.from(current.matchAll(/^import (.+)$/gm),m=>m[1]));
  eq("all options unchanged",Array.from(current.matchAll(/^set_option (.+)$/gm),m=>m[1]),Array.from(old.matchAll(/^set_option (.+)$/gm),m=>m[1]));
  const prints=Array.from(current.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),oldPrints=Array.from(old.matchAll(/^#print axioms (.+)$/gm),m=>m[1]);
  eq("five print commands preserved",prints,oldPrints);eq("current ordered audit names",prints,api.ordered_audit_endpoints);eq("five printed endpoints",prints.length,5);
  eq("19 exact source operations",delta.edits.length,19);
  let assembled="",offset=0;
  for(const [i,e]of delta.edits.entries()){
   eq("edit "+i+" exact old span",old.slice(e.old_utf16_offset,e.old_utf16_offset+e.before.length),e.before);
   eq("edit "+i+" exact current span",current.slice(e.new_utf16_offset,e.new_utf16_offset+e.after.length),e.after);
   eq("edit "+i+" only reflexivity suffix",e.after,e.before+" <;> rfl");
   eq("edit "+i+" UTF8 old location",H.utf8Bytes(old.slice(0,e.old_utf16_offset)).length,e.old_utf8_offset);
   eq("edit "+i+" UTF8 current location",H.utf8Bytes(current.slice(0,e.new_utf16_offset)).length,e.new_utf8_offset);
   eq("edit "+i+" cumulative character shift",e.new_utf16_offset,e.old_utf16_offset+8*i);
   eq("edit "+i+" source line unchanged",current.slice(0,e.new_utf16_offset+e.after.length).split("\n").length,e.old_end_line);
   const owner=before.find(b=>b.start<=e.old_utf16_offset&&e.old_utf16_offset<b.end);
   eq("edit "+i+" affected declaration",owner?.name,e.declaration);
   assembled+=old.slice(offset,e.old_utf16_offset)+e.after;offset=e.old_utf16_offset+e.before.length;
  }
  assembled+=old.slice(offset);eq("entire exact forward repair",assembled,current);
  let inverse=current;
  for(const e of [...delta.edits].reverse())inverse=inverse.slice(0,e.new_utf16_offset)+e.before+inverse.slice(e.new_utf16_offset+e.after.length);
  eq("entire exact inverse repair",inverse,old);
  eq("152 inserted bytes",load(K+"_pin:source").bytes-load(K+"_pin:oldSource").bytes,152);
  eq("no newline edits",current.split("\n").length,old.split("\n").length);
  eq("no sorry/admit/axiom/native_decide added",Array.from(current.matchAll(/\b(?:sorry|admit|axiom|native_decide)\b/g),m=>m[0]),Array.from(old.matchAll(/\b(?:sorry|admit|axiom|native_decide)\b/g),m=>m[0]));
  const errors=Array.from(log.matchAll(/^.*NineAliasPrefixRefinement0001\.lean:(\d+):(\d+): error: ([^\n]+)\n/gm));
  eq("nineteen actual compiler errors",errors.length,19);eq("only unsolved goals diagnostics",errors.map(x=>x[3]),Array(19).fill("unsolved goals"));
  eq("actual diagnostic lines mapped",errors.map(x=>Number(x[1])),delta.edits.map(e=>e.error_line));
  for(let i=0;i<errors.length;i++){
    const m=errors[i],s=sections[i],e=delta.edits[i],end=i+1<errors.length?errors[i+1].index:log.indexOf("'Agent104.",m.index);
    eq("diagnostic "+i+" exact saved compiler slice",s.diagnostic,log.slice(m.index,end));
    eq("diagnostic "+i+" location", [s.line,s.column],[Number(m[1]),Number(m[2])]);
    eq("diagnostic "+i+" repair location/declaration",[s.repair_line,s.declaration,s.addition],[e.old_end_line,e.declaration," <;> rfl"]);
    yes("diagnostic "+i+" exact original simp branch",old.split("\n")[s.line-1].includes("simp ["));
  }
  eq("compiler status preserved",receipt.status,"COMPILER_ERROR");eq("compiler failure return code",receipt.returncode,1);
  eq("compiler exact original source",receipt.source_sha256,load(K+"_pin:oldSource").sha256);
  eq("compiler exact saved log",receipt.compiler_log_sha256,load(K+"_pin:history/compiler_stage_log.raw").sha256);
  eq("compiler protected inputs unchanged",receipt.protected_inputs_unchanged,true);
  eq("compiler protected map unchanged",receipt.protected_inputs_after,receipt.protected_inputs_before);
  eq("no accepted object export",custody.files.some(x=>x.role==="compiler_stage_object"),false);
  const snapshot=custody.files.find(x=>x.role==="compiler_stage_source_snapshot");
  eq("failed snapshot exact source",{bytes:snapshot.bytes,sha256:snapshot.sha256,git_blob:snapshot.git_blob},delta.old);
  eq("custody actual tuple",custody.actual,diag.actual);
  eq("old actual original/decoder closed",[custody.original_requests,custody.decoder_invocations,custody.archive_requests,custody.original_and_decoder_permanently_closed],[1,1,0,true]);
  eq("old official helper never invoked",J("history/coordinator_failure.json").official_helper_invocations,0);
  eq("old failed scope parent",load(K+"_inputs").parent,diag.complete_custody.commit);
  const failedAxioms=Array.from(log.matchAll(/^'([^']+)' depends on axioms: \[([\s\S]*?)\]/gm)).map(m=>({endpoint:m[1],axioms:m[2].split(",").map(x=>x.trim())}));
  eq("four failed endpoint prints retain sorryAx",failedAxioms.map(x=>x.endpoint),prints.slice(0,4));
  yes("every affected print rejected",failedAxioms.every(x=>x.axioms.includes("sorryAx")));
  yes("bounds-only print does not accept failed module",log.includes("'"+prints[4]+"' does not depend on any axioms")&&receipt.returncode===1);
  eq("current source status uncompiled",api.source_status,"UNCOMPILED");
  eq("current actual values null",Object.values(api.current_actual),Array(7).fill(null));
  eq("15 current accepted imports",ready.accepted_imports,15);eq("16 prospective closure",ready.total_closure,16);eq("zero pending FULL",ready.pending_full_imports,0);
  eq("current import inventory exact count",inv.modules.length,15);
  const normalized=inv.modules.map(x=>({module:x.module,source:{bytes:x.source_bytes,sha256:x.source_sha256,git_blob:x.source_git_blob},object:{bytes:x.object_bytes,sha256:x.object_sha256},direct_imports:x.direct_p196_imports}));
  const accepted=ready.current_import_inventory.modules.map(x=>({module:x.module,source:{bytes:x.source.bytes,sha256:x.source.sha256,git_blob:x.source.git_blob},object:{bytes:x.object.bytes,sha256:x.object.sha256},direct_imports:x.direct_imports}));
  eq("unchanged import pairs adopt Root readiness",normalized,accepted);
  eq("Adaptive normalization donor FULL",full.full_kernel_acceptance,true);
  eq("Adaptive exact source pin",{bytes:full.source_bytes,sha256:full.source_sha256,git_blob:full.source_git_blob},load(K+"_pin:reference/AdaptiveThirdPrefixRegister0001.lean"));
  eq("Adaptive FULL identity from sourceAPI",api.accepted_normalization_pattern.Root_FULL_record,load(K+"_pin:reference/Adaptive_Root_FULL.json"));
  const adaptiveLines=R("reference/AdaptiveThirdPrefixRegister0001.lean").split("\n");
  for(const n of api.accepted_normalization_pattern.source_lines)yes("accepted tactic precedent line "+n,adaptiveLines[n-1].includes("simp [")&&adaptiveLines[n-1].endsWith(" <;> rfl"));
  const target=inv.modules.at(-1);
  eq("Adaptive accepted object metadata",[target.object_bytes,target.object_sha256,target.object_git_blob],[full.object_bytes,full.object_sha256,full.object_git_blob]);
  eq("prior source/API source identity",J("history/prior_independent_source_API.json").source,delta.old);
  eq("prior Root readiness source identity",ready.source,delta.old);
  eq("current proposed limits",api.proposed_limits,{compile_seconds:120,kernel_seconds:120,axiom_seconds:60,address_space_bytes:8589934592,threads:1,stack_kib:262144,warnings_fatal:true,new_source_measured:false});
  observed={declarations:after.map(({name,kind,private:priv,header})=>({name,kind,private:priv,header})),definitions:after.filter(x=>x.kind==="def").map(x=>x.name),theorems:after.filter(x=>x.kind==="theorem").map(x=>x.name),changed_bodies:changed,endpoints:prints,actual_error_lines:errors.map(x=>Number(x[1])),actual_failed_axioms:failedAxioms,all_headers_unchanged:after.every((x,i)=>x.header===before[i].header),all_definitions_unchanged:after.filter(x=>x.kind==="def").every(x=>x.text===before.find(y=>y.name===x.name).text),other_theorem_bodies_unchanged:after.filter(x=>x.kind==="theorem"&&!changed.includes(x.name)).every(x=>x.body===before.find(y=>y.name===x.name).body),forward_exact:assembled===current,inverse_exact:inverse===old};
 }catch(e){checks.push({id:"reviewer selector exception",pass:false,error:String(e),stack:e.stack});}
 const out={schema:"p196.nine_alias.independent.proof_repair_text_and_failure_checks.v1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS_PENDING_CLASSIFICATION",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,observed,source_evaluation:0,compiler_calls:0,finite_table_evaluation:0,proof_replays:0,decoder_calls:0,original_calls:0};
 store(K+"_sourceChecks",out);store(K+"_sourceChecksRaw",JSON.stringify(out,null,2)+"\n");store(K+"_observed",observed);return out;
}