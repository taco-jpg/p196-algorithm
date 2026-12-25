function verifyProfile16(input,built,utf8,sha){
 const checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const apply=(s,ps,reverse=false)=>{for(const p of reverse?[...ps].reverse():ps){const a=reverse?p.after:p.before,z=reverse?p.before:p.after,at=s.indexOf(a);ck((reverse?"inverse ":"forward ")+p.label,at>=0&&s.indexOf(a,at+a.length)<0);if(!reverse)ck("offset "+p.label,utf8(s.slice(0,at)).length===p.offset_utf8);s=s.slice(0,at)+z+s.slice(at+a.length);}return s;};
 ck("controller whole forward",apply(input.controller,built.controller_patches)===built.controller);ck("controller whole inverse",apply(built.controller,built.controller_patches,true)===input.controller);
 ck("workflow whole forward",apply(input.workflow,built.workflow_patches)===built.workflow);ck("workflow whole inverse",apply(built.workflow,built.workflow_patches,true)===input.workflow);
 const spans=t=>{const ms=[...t.matchAll(/^(def|class) ([A-Za-z_][A-Za-z0-9_]*)[^\n]*/gm)];return ms.map((m,i)=>({name:m[2],text:t.slice(m.index,ms[i+1]?.index??t.length)}));};
 const bs=spans(input.controller),ns=spans(built.controller);ck("top-level declaration order exact",eq(bs.map(x=>x.name),ns.map(x=>x.name)));
 for(let i=0;i<bs.length;i++)if(!["load_scope","bind_control_review","preflight","NativeGate"].includes(bs[i].name))ck("unchanged top-level "+bs[i].name,bs[i].text===ns[i].text);
 const methods=t=>{const s=spans(t).find(x=>x.name==="NativeGate").text,ms=[...s.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)[^\n]*/gm)];return ms.map((m,i)=>({name:m[1],text:s.slice(m.index,ms[i+1]?.index??s.length)}));};
 const bm=methods(input.controller),nm=methods(built.controller);ck("NativeGate method order exact",eq(bm.map(x=>x.name),nm.map(x=>x.name)));
 for(let i=0;i<bm.length;i++)if(bm[i].name!=="execute")ck("unchanged NativeGate."+bm[i].name,bm[i].text===nm[i].text);
 ck("NativeGate.execute exactly three cardinality substitutions",built.controller_patches.filter(p=>["completed stage cardinality","acceptance type cardinality","acceptance process cardinality"].includes(p.label)).length===3);
 const oldPrefix=input.controller.slice(input.controller.indexOf("EXPECTED_OLD_MODULES="),input.controller.indexOf("CLOSURE_SHA=")),newPrefix=built.controller.slice(built.controller.indexOf("EXPECTED_OLD_MODULES="),built.controller.indexOf("CLOSURE_SHA="));ck("original modules, strict flags, allowed axioms and resources exact",oldPrefix===newPrefix);
 ck("standard object binding preserved",built.controller.includes('item["sha256"]=="7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1"'));
 ck("old source/object receipt count remains fourteen",built.controller.includes('"old_source_object_files_unchanged":14'));
 const allOld=input.scope.targets.map(t=>t.module);ck("accepted finite targets absent from selection",allOld.every(m=>!built.targets.some(t=>t.module===m)));
 ck("accepted scalar absent from selection",built.targets.every(t=>!t.module.endsWith(".OuterSevenFourNineFifthPredecessorArithmetic")));
 ck("new 2/2/6 old7 cardinality",built.scope.targets.length===2&&built.scope.new_module_count===2&&built.scope.new_endpoint_count===2&&built.scope.new_native_stages===6&&built.scope.old_module_count===7);
 ck("unfrozen with genuine future approval null",built.scope.status==="UNFROZEN"&&built.scope.source_commit===null&&built.scope.activation_base===null&&built.scope.root_control_review===null&&built.scope.independent_control_review===null);
 ck("zero old proof actions",built.scope.old_builds===0&&built.scope.old_replays===0&&built.scope.new_tool_builds===0&&built.scope.new_trace_files===0&&built.scope.new_ledger_entries===0);
 ck("all seven original module bindings exact",eq(input.project.old_modules,built.project.old_modules));
 ck("project scope count exact",built.project.project_order.length===9&&built.project.new_modules.length===2&&built.project.old_module_count===7);
 const seen=new Set();for(const n of [...built.project.old_modules,...built.project.new_modules]){const deps=n.imports.filter(x=>x.startsWith("P196."));ck("topological exact edges "+n.module,eq(deps,built.project.project_edges[n.module])&&deps.every(x=>seen.has(x)));seen.add(n.module);}
 ck("no unselected project dependencies",built.project.unselected_dependencies.length===0);
 ck("actual Foundation and Std imports",eq(built.targets.map(t=>t.imports),[["P196.Foundations.LychrelDigitSums"],["Std"]]));
 for(let i=0;i<built.targets.length;i++){
   const t=built.targets[i],x=input.newInputs[i],r=x.review.parsed;
   ck("genuine source review schema "+i,r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.blockers.length===0&&r.native_acceptance===false);
   ck("review module endpoints "+i,r.module===t.module&&eq(r.endpoints,t.endpoints)&&r.reviewed_commit===t.source_origin_commit);
   for(const role of ["source","audit"]){
     const z=x[role],p=r[role];
     ck("exact "+role+" pins "+i,p.commit===z.ref&&p.path===z.path&&p.bytes===z.pin.bytes&&p.sha256===z.pin.sha256&&p.git_blob_sha1===z.pin.git_blob&&utf8(z.content).length===z.pin.bytes&&sha(utf8(z.content))===z.pin.sha256);
     const local=t[role+"_path"].slice(input.prefix.length+1);ck("verbatim "+role+" copy "+i,built.sources[local]===z.content);
   }
   ck("verbatim genuine review copy "+i,built.sources[t.original_source_review.local_file]===x.review.content);
   ck("qualified command inventory "+i,eq(t.source_axiom_commands,t.endpoints)&&eq(t.audit_axiom_commands,t.endpoints)&&t.explicit_imported_types===1);
   ck("one actual expanded type "+i,built.inventory.types.filter(q=>q.module===t.module).length===1&&r.full_expanded_audit_matches_public_type_byte_for_byte);
   const type=built.inventory.types.find(q=>q.module===t.module);ck("full type maps byte exact "+i,r.full_public_types[type.endpoint]===type.full_public_type&&r.full_expanded_types[type.endpoint]===type.full_expanded_type&&type.full_public_type===type.full_expanded_type);
 }
 const parsePins=t=>JSON.parse(t.match(/INPUT_PINS=(\{[\s\S]*?\n\})\nCONTROL_PATHS=/)[1]),op=parsePins(input.controller),np=parsePins(built.controller);
 for(const k of ["LEGACY_IMPORTS.json","ORIGINAL_GIT_BINDINGS.json","INTAKE.json"])ck("unchanged original input pin "+k,eq(op[k],np[k]));
 for(const [k,obj]of [["PROJECT_CLOSURE.json",built.project],["FULL_TYPE_INVENTORY.json",built.inventory]]){const raw=JSON.stringify(obj,null,2)+"\n";ck("new metadata input pin "+k,np[k].bytes===utf8(raw).length&&np[k].sha256===sha(utf8(raw)));}
 ck("unchanged per-target three-stage sequence",nm.find(x=>x.name==="execute").text.includes('compiled=self.stage(index,"compile",target)')&&nm.find(x=>x.name==="execute").text.includes('self.stage(index,"replay",target)')&&nm.find(x=>x.name==="execute").text.includes('audited=self.stage(index,"audit",target)'));
 ck("unchanged workflow run commands",eq(input.workflow.split("\n").filter(x=>x.includes("python3 ")||x.includes("ulimit ")||x.includes("taskset ")),built.workflow.split("\n").filter(x=>x.includes("python3 ")||x.includes("ulimit ")||x.includes("taskset "))));
 return {schema:"p196-profile-finite16-static-bindings-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks,source_mathematics_reproved:false,original_payload_reads:0,original_validators_invoked:0,native_invocations:0};
}

function verifyProfile16Metadata(pairs,delta,utf8,sha,gitBlob) {
  const clone=x=>JSON.parse(JSON.stringify(x));
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const equal=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const ordered=(value,template)=>{
    if(Array.isArray(template))return template.map((t,i)=>ordered(value[i],t));
    if(template&&typeof template==="object")return Object.fromEntries(Object.keys(template).map(k=>[k,ordered(value[k],template[k])]));
    return value;
  };
  const apply=(value,patches,reverse)=>{
    const out=clone(value);
    for(const p of reverse?[...patches].reverse():patches){
      const parts=p.path.split("/").slice(1).map(x=>x.replace(/~1/g,"/").replace(/~0/g,"~"));
      let obj=out;for(const k of parts.slice(0,-1)){if(!Object.hasOwn(obj,k))throw Error("missing parent "+p.path);obj=obj[k];}
      const k=parts.at(-1),exists=reverse?p.after_exists:p.before_exists,old=reverse?p.after:p.before;
      if(Object.hasOwn(obj,k)!==exists||(exists&&!equal(obj[k],old)))throw Error("value guard "+p.path);
      if(reverse?p.before_exists:p.after_exists)obj[k]=clone(reverse?p.before:p.after);else delete obj[k];
    }
    return out;
  };
  const pin=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha(b),git_blob:gitBlob(b)};};
  const checks=[];
  for(const [name,p] of Object.entries(pairs)){
    for(const reverse of [false,true]){
      const source=reverse?p.after:p.before,target=reverse?p.before:p.after;
      const transformed=apply(JSON.parse(source),delta.files[name].changes,reverse),targetValue=JSON.parse(target);
      if(!equal(transformed,targetValue))throw Error("value reconstruction "+name);
      const rebuilt=JSON.stringify(ordered(transformed,targetValue),null,2)+"\n";
      const pass=rebuilt===target&&equal(pin(target),reverse?delta.files[name].before:delta.files[name].after);
      checks.push({name:name+(reverse?" complete inverse":" complete forward"),pass});
      if(!pass)throw Error(checks.at(-1).name);
    }
  }
  return {schema:"p196-profile-finite16-metadata-checks-v1",status:"PASS",checks_passed:checks.length,checks_failed:0,checks};
}
