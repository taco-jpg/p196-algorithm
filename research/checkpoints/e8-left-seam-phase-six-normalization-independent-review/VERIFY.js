// Pure static verifier; supply complete ordinary UTF8 bodies I, the pinned inputs document, H and G integrity helpers.
// No compiler, original-artifact, opaque-body, runtime, branch or ref operation is performed.
(function verify(I, expected, H, G) {
  const checks=[];
  const canon=x=>JSON.stringify(H.canon(x));
  const ok=(name,condition,detail={})=>{checks.push({check:name,result:condition?"PASS":"FAIL",detail});if(!condition)throw Error(name);};
  const pin=t=>G.textPin(t);
  const equal=(name,a,b)=>ok(name,canon(a)===canon(b));
  const count=(t,s)=>t.split(s).length-1;
  const J=k=>JSON.parse(I[k]);
  for(const [role,p] of Object.entries(expected.sources)){
    ok("complete ordinary input "+role,typeof I[role]==="string");
    equal("input identity "+role,pin(I[role]),p);
  }
  const old=I.baseline,src=I.source,a=J("api"),o=J("old_api"),u=J("source_unit"),delta=J("inverse"),d=J("dependencies"),fail=J("failure_binding");
  equal("subject source unit",pin(I.source_unit),expected.subject);
  equal("unit current source",u.source,pin(src));
  equal("unit complete current API",u.complete_source_API,pin(I.api));
  equal("unit original source",u.original_source,pin(old));
  equal("unit original API",u.original_complete_source_API,pin(I.old_api));
  equal("unit delta",u.exact_delta,pin(I.inverse));
  equal("unit failure",u.actual_failure,pin(I.failure_binding));
  equal("delta before",delta.before,pin(old));equal("delta after",delta.after,pin(src));
  ok("one exact changed region",delta.replacements.length===1);
  const r=delta.replacements[0];
  const fixedBefore="  have ports := returning_phase_two_six_left_ports\n    k R hk h 6 (by decide) (by decide)\n";
  const fixedAfter="  have ports :\n      lowAt (fullRow k R 6) (rightFrameAt 6).lowIn 8=1 ∧\n      highAt (fullRow k R 6) (rightFrameAt 6).highIn 8=0 :=\n    returning_phase_two_six_left_ports k R hk h 6 (by decide) (by decide)\n";
  equal("exact old ports expression",r.before,fixedBefore);equal("exact normalized ports expression",r.after,fixedAfter);
  ok("one old occurrence",r.count===1&&count(old,r.before)===1);
  ok("one new occurrence",count(src,r.after)===1);
  equal("whole forward identity",old.replace(r.before,r.after),src);
  equal("whole reverse identity",src.replace(r.after,r.before),old);
  ok("only 118 UTF8 bytes added",pin(src).bytes-pin(old).bytes===118);
  const position=old.indexOf(r.before);
  equal("complete preceding source unchanged",old.slice(0,position),src.slice(0,position));
  equal("complete following source unchanged",old.slice(position+r.before.length),src.slice(position+r.after.length));
  function mask(s){
    let out=s.split(""),depth=0,string=false;
    for(let i=0;i<s.length;i++){
      if(depth){if(s.slice(i,i+2)==="/-"){out[i]=out[i+1]=" ";depth++;i++;}
        else if(s.slice(i,i+2)==="-/"){out[i]=out[i+1]=" ";depth--;i++;}
        else if(s[i]!=="\n")out[i]=" ";continue;}
      if(string){if(s[i]==="\\"){out[i]=" ";if(i+1<s.length){out[i+1]=" ";i++;}}
        else {if(s[i]!=="\n")out[i]=" ";if(s[i]==='"')string=false;}continue;}
      if(s.slice(i,i+2)==="/-"){out[i]=out[i+1]=" ";depth=1;i++;continue;}
      if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){out[i]=" ";i++;}i--;continue;}
      if(s[i]==='"'){out[i]=" ";string=true;}
    }
    if(depth||string)throw Error("unclosed lexical item");
    return out.join("");
  }
  function declarations(s){
    const m=mask(s),starts=[...m.matchAll(/^(?:(private|protected) )?(theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z0-9_'.]+)/gm)];
    const boundaries=[...m.matchAll(/^(?:(?:private|protected) )?(?:theorem|lemma|def|abbrev|structure|inductive|instance|macro|namespace|end|open|set_option|section|#print)\b/gm)].map(x=>x.index);
    const docs=[...s.matchAll(/^\/-(?:-|\!)/gm)].map(x=>x.index);
    return starts.map(x=>{
      const finish=Math.min(s.length,...boundaries.filter(p=>p>x.index),...docs.filter(p=>p>x.index));
      const definition=s.slice(x.index,finish).trimEnd(),mm=m.slice(x.index,x.index+definition.length);
      let depth=0,body=-1;
      for(let i=0;i<mm.length;i++){
        if("([{".includes(mm[i]))depth++;
        if(")]}".includes(mm[i]))depth--;
        if(depth===0&&(mm.slice(i,i+2)===":="||(["structure","inductive"].includes(x[2])&&/^where\b/.test(mm.slice(i))))){body=i;break;}
      }
      if(body<0)body=mm.indexOf("\n  |");
      if(body<0)throw Error("body marker "+x[3]);
      const header=definition.slice(0,body).trimEnd();
      return {name:x[3],kind:x[2],private:x[1]==="private",start_utf16:x.index,type_end_utf16:x.index+header.length,end_utf16:x.index+definition.length,header,definition,header_pin:pin(header),definition_pin:pin(definition)};
    });
  }
  const before=declarations(old),after=declarations(src),left=declarations(I.left_current);
  equal("independent full own declaration inventory",after,a.declarations);
  equal("independent baseline declaration inventory",before,o.declarations);
  ok("five declarations",after.length===5&&a.declaration_count===5);
  let changed=[];
  for(let i=0;i<after.length;i++){
    equal("own header unchanged "+after[i].name,before[i].header,after[i].header);
    equal("own kind/private unchanged "+after[i].name,[before[i].kind,before[i].private],[after[i].kind,after[i].private]);
    if(before[i].definition!==after[i].definition)changed.push(after[i].name);
    else equal("whole own declaration unchanged "+after[i].name,before[i].definition,after[i].definition);
  }
  equal("only changed declaration",changed,["returning_phase_six_zero_first_cap"]);
  const pubs=after.filter(x=>!x.private);
  ok("three public declarations",pubs.length===3&&a.public_endpoint_count===3);
  for(let i=0;i<pubs.length;i++){
    const p=a.public_types[i],q=pubs[i];
    equal("public name "+q.name,p.name,a.namespace+"."+q.name);
    equal("public exact type "+q.name,p.type,q.header);
    equal("public type pin "+q.name,p.type_pin,q.header_pin);
    equal("public definition pin "+q.name,p.definition_pin,q.definition_pin);
    equal("public source offsets "+q.name,[p.start_utf16,p.type_end_utf16,p.end_utf16],[q.start_utf16,q.type_end_utf16,q.end_utf16]);
    equal("public original type unchanged "+q.name,p.type,o.public_types[i].type);
  }
  const imports=s=>[...mask(s).matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]);
  const options=s=>[...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]);
  equal("one unchanged import",imports(src),["P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts"]);
  equal("API import inventory",a.imports,imports(src));
  equal("source imports unchanged",imports(src),imports(old));
  equal("resource/options unchanged",options(src),options(old));
  equal("exact four options",options(src),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]);
  equal("API exact options",a.options,options(src));
  const prints=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  equal("three prints unchanged",prints(src),prints(old));
  equal("exact printed endpoint mapping",a.printed_endpoints,prints(src).map(n=>a.namespace+"."+n));
  ok("no forbidden raw gate tokens",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(src));
  const allowedAPIChanges=new Set(["schema","status","source","declarations","public_types","source_history","current_native_result"]);
  for(const k of Object.keys(o))if(!allowedAPIChanges.has(k))equal("unchanged API root "+k,a[k],o[k]);
  equal("API current source",a.source,pin(src));
  equal("API historical source",a.source_history.original_source,pin(old));
  equal("API historical complete body",a.source_history.original_complete_API,pin(I.old_api));
  equal("API delta",a.source_history.exact_delta,pin(I.inverse));
  equal("API exact failure",a.source_history.observed_failure,pin(I.failure_binding));
  ok("no current native acceptance",a.native_acceptance===false&&a.current_native_result===null&&u.native_acceptance===false&&u.current_native_context===null&&u.current_native_result===null);
  equal("all unit action counts zero",Object.values(u.actions),Object.values(u.actions).map(()=>0));
  equal("unchanged supplier declarations",a.complete_supplier_declarations,o.complete_supplier_declarations);
  equal("unchanged supplier source list",a.supplier_source_files,o.supplier_source_files);
  ok("41 full supplier declarations / nine full sources",a.complete_supplier_declarations.length===41&&a.supplier_source_files.length===9);
  const currentLeftAttachments=[];
  for(const f of a.supplier_source_files)equal("complete supplier source identity "+f.role,pin(I["supplier_"+f.role]),{git_blob:f.git_blob,sha256:f.sha256,bytes:f.bytes});
  for(const s of a.complete_supplier_declarations){
    const body=I["supplier_"+s.role];
    equal("supplier source pin "+s.qualified_name,pin(body),s.source);
    equal("supplier complete body slice "+s.qualified_name,body.slice(s.start_utf16,s.end_utf16),s.definition);
    equal("supplier complete type slice "+s.qualified_name,body.slice(s.start_utf16,s.type_end_utf16),s.header);
    equal("supplier body pin "+s.qualified_name,pin(s.definition),s.definition_pin);
    equal("supplier header pin "+s.qualified_name,pin(s.header),s.header_pin);
    ok("supplier complete body unique "+s.qualified_name,count(body,s.definition)===1);
    ok("supplier declaration begins at line boundary "+s.qualified_name,s.start_utf16===0||body[s.start_utf16-1]==="\n");
    ok("supplier declaration end at line boundary "+s.qualified_name,s.end_utf16===body.length||body[s.end_utf16]==="\n");
    if(s.role==="left"){
      const now=left.find(x=>x.name===s.name);ok("current LEFT declaration exists "+s.name,!!now);
      equal("current LEFT consumed header exact "+s.name,now.header,s.header);
      equal("current LEFT consumed complete body exact "+s.name,now.definition,s.definition);
      currentLeftAttachments.push({qualified_name:s.qualified_name,historical_source:s.source,current_source:pin(I.left_current),current_start_utf16:now.start_utf16,current_type_end_utf16:now.type_end_utf16,current_end_utf16:now.end_utf16,header:now.header,definition:now.definition,header_pin:now.header_pin,definition_pin:now.definition_pin});
    }
  }
  ok("three complete consumed current LEFT declarations",currentLeftAttachments.length===3);
  equal("unchanged seven alias records",a.private_aliases,o.private_aliases);
  ok("seven private aliases",a.private_aliases.length===7);
  for(const x of a.private_aliases){
    const s=a.complete_supplier_declarations.find(y=>y.qualified_name===x.target&&y.role===x.role);
    ok("alias supplier found "+x.token,!!s);
    equal("alias exact provider header "+x.token,x.header,s.header);
    equal("alias exact provider header pin "+x.token,x.header_pin,s.header_pin);
    equal("alias exact full provider pin "+x.token,x.complete_definition_pin,s.definition_pin);
    equal("alias complete macro-block slice "+x.token,src.slice(x.start_utf16,x.end_utf16),x.definition);
    equal("alias macro-block full pin "+x.token,pin(x.definition),x.definition_pin);
    const exact='macro "'+x.token+'" : term =>\n  pure (Lean.mkIdent (Lean.mkPrivateNameCore\n    `'+x.module+'\n    `'+x.target+'))';
    ok("alias exact qualified private name "+x.token,count(src,exact)===1);
  }
  const ports=currentLeftAttachments.find(x=>x.qualified_name.endsWith(".returning_phase_two_six_left_ports"));
  ok("supplier exact even/odd low expression",ports.header.includes("(if u%2=0 then 1 else 0)"));
  ok("supplier exact even/odd high expression",ports.header.includes("(if u%2=0 then 0 else 1)"));
  ok("closed phase-six normalization",6%2===0&&(6%2===0?1:0)===1&&(6%2===0?0:1)===0&&2<=6&&6<=6);
  ok("same actual return application",fixedAfter.endsWith("returning_phase_two_six_left_ports k R hk h 6 (by decide) (by decide)\n"));
  equal("actual source provider selected",u.unchanged_first_provider,pin(I.left_current).git_blob);
  equal("failure binding provider selected",fail.preceding_provider.source,pin(I.left_current).git_blob);
  equal("current LEFT review binds repaired source",J("current_left_genuine").source,pin(I.left_current));
  equal("current LEFT review binds historical source",J("current_left_genuine").baseline,pin(I.supplier_left));
  equal("historical Seam review binds old source",J("prior_seam_genuine").source,pin(old));
  equal("historical Seam review binds exact old API",J("prior_seam_genuine").api,pin(I.old_api));
  equal("historical Seam review binds dependency authority",J("prior_seam_genuine").dependencies,pin(I.dependencies));
  equal("failed build exact digest",fail.failed_stage.exact_log,pin(I.failed_build));
  equal("saved own RAW exact digest",fail.own_log.raw,pin(I.saved_native_raw));
  equal("failed source exact",fail.failed_stage.source,pin(old));
  equal("source repair exact in failure binding",fail.source_repair,pin(src));
  ok("native failed before acceptance",fail.status==="FAILED_NO_NEW_KERNEL_ACCEPTANCE"&&fail.failed_stage.exit_code===1&&fail.failed_stage.wall_timeout===false);
  const errors=[...I.failed_build.matchAll(/\.lean:(\d+):(\d+): error: (.+)$/gm)].map(x=>({line:Number(x[1]),column:Number(x[2]),message:x[3]}));
  equal("exact two observed errors",errors,[{line:106,column:47,message:"omega could not prove the goal:"},{line:125,column:67,message:"omega could not prove the goal:"}]);
  ok("failure line106 is unchanged pbound omega",old.split("\n")[105].includes("have pbound")&&old.split("\n")[105].includes("by omega"));
  ok("failure line125 is unchanged first_form omega",old.split("\n")[124].includes("9+(cell (fullRow k R 6) 8+1)%10 := by omega"));
  ok("saved countermodel retains low parity conditional",I.failed_build.includes("if 6 % 2 = 0 then 1 else 0"));
  ok("saved countermodel retains high parity conditional",I.failed_build.includes("if 6 % 2 = 0 then 0 else 1"));
  ok("failed sorryAx print retained",count(I.failed_build,"sorryAx")===2);
  const lines=I.saved_native_raw.split("\n").map(x=>x.replace(/^\d{4}-\d{2}-\d{2}T\S+Z /,""));let start=-1,end=-1,display=null;
  for(let i=0;i<lines.length;i++){try{const z=JSON.parse(lines[i]);if(z.display==="EXACT_COMPLETE_ORIGINAL_LOG_BYTES"&&z.stage==="strict-build-1"){start=i;display=z;}if(start>=0&&i>start&&z.display==="END_ORIGINAL_LOG"&&z.stage==="strict-build-1"){end=i;break;}}catch{}}
  ok("one complete strict-build-1 display found",start>=0&&end>start);
  ok("original display stop-command framing",lines[start+1].startsWith("::stop-commands::")&&/^::.+::$/.test(lines[end-1]));
  equal("saved full diagnostic extracted from own RAW",lines.slice(start+2,end-1).join("\n"),I.failed_build);
  equal("display recorded source hash",display.source_sha256,pin(old).sha256);
  equal("display recorded failed log hash",display.recorded_log_sha256,pin(I.failed_build).sha256);
  ok("display byte counts exact",display.displayed_bytes===2455&&display.observed_log_bytes===2455);
  equal("display actual failed seconds",display.seconds,fail.failed_stage.seconds);
  ok("display non-timeout failure / unchanged limits",display.exit_code===1&&display.wall_timeout===false&&display.cpu_limit_seconds===1200&&display.wall_limit_seconds===1210);
  equal("historical dependency source stays historical",d.source,pin(old));
  equal("API retained dependency full pin",a.dependencies,pin(I.dependencies));
  const authority=J("original_authority"),prior=J("prior_record_authority");
  equal("accepted original authority pin",d.original622_authority,pin(I.original_authority));
  equal("previous complete record authority pin",d.previous_closed_record_authority,pin(I.prior_record_authority));
  ok("original map exactly 622",Object.keys(authority).length===622);
  ok("exact100 complete accepted records",Object.keys(d.original622_records).length===100&&d.accepted_original_count===100);
  equal("100-key ordered inventory",d.original622_order,Object.keys(d.original622_records).sort());
  const toolchain=new Set(["Std","Lean.PrivateName"]);
  for(const m of d.original622_order){
    equal("complete accepted record from original622 "+m,d.original622_records[m],authority[m]);
    equal("complete accepted record from prior closure "+m,d.original622_records[m],prior.original622_records[m]);
    equal("logical accepted imports "+m,d.logical_modules[m].imports,d.original622_records[m].imports);
    ok("logical accepted kind "+m,d.logical_modules[m].kind==="ACCEPTED_ORIGINAL622");
    for(const im of d.original622_records[m].imports)ok("accepted import closure "+m+" -> "+im,toolchain.has(im)||Object.hasOwn(d.original622_records,im));
  }
  const target=a.module,leftModule=imports(src)[0],edges=Object.fromEntries(d.original622_order.map(m=>[m,d.original622_records[m].imports]));
  edges[leftModule]=imports(I.left_current);edges[target]=imports(src);
  const seen=new Set(),visiting=new Set(),order=[];
  function visit(m){if(toolchain.has(m))return;if(seen.has(m))return;if(visiting.has(m))throw Error("dependency cycle "+m);if(!edges[m])throw Error("missing module "+m);visiting.add(m);for(const im of edges[m])visit(im);visiting.delete(m);seen.add(m);order.push(m);}
  visit(target);
  equal("full transitive logical closure",Array.from(seen).sort(),[...d.original622_order,leftModule,target].sort());
  ok("exact102 logical modules",seen.size===102&&d.logical_module_count===102);
  equal("historical target import unchanged",d.logical_modules[target].imports,imports(src));
  equal("historical LEFT import unchanged",d.pending_suppliers[leftModule].imports,imports(I.left_current));
  equal("historical pending LEFT pin qualified",d.pending_suppliers[leftModule].source,pin(I.supplier_left));
  equal("historical target pin qualified",d.logical_modules[target].source,pin(old));
  ok("no dependency map union or native input invented",d.runtime_input_admission===null&&d.runtime_input_map===null&&d.accepted_object_union_created===false&&d.compile_plan===null);
  equal("toolchain imports exact",d.toolchain_imports,["Lean.PrivateName","Std"]);
  for(const f of a.supplier_source_files.filter(x=>x.role!=="left")){
    const matches=Object.entries(d.original622_records).filter(([m,r])=>r.source_sha256===f.sha256);
    ok("supplier accepted source record unique "+f.role,matches.length===1,{module:matches[0]?.[0]});
  }
  const currentDependencyAttachment={
    schema:"p196.e8.left-seam.phase-six-normalization.current-dependency-attachment.v1",
    status:"SOURCE_REVIEW_ONLY_NOT_RUNTIME_INPUT_ADMISSION",
    source:pin(src),direct_imports:imports(src),
    historical_dependency_document:pin(I.dependencies),
    original622_authority:d.original622_authority,
    accepted_original_count:100,
    complete_accepted_records:d.original622_records,
    current_left_provider:{module:leftModule,source:pin(I.left_current),repair_review:pin(I.current_left_genuine),actual_native_evidence:pin(I.failure_binding),native_status:fail.preceding_provider.status,imports:imports(I.left_current),accepted_object:null,recompile_requested:false},
    current_target:{module:target,source:pin(src),source_unit:pin(I.source_unit),public_endpoint_count:3,compiled:false},
    logical_order:order,logical_module_count:102,
    complete_consumed_current_left_declarations:currentLeftAttachments,
    historical_qualification:"Unmodified author API dependency24fd records historical LEFT3ca / Seam6d7013. This attachment explicitly substitutes only the source-only current selections LEFT462427 / Seam04b804 after exact consumed interfaces were verified. It creates no accepted object map or proof claim.",
    runtime_input_admission:null,runtime_input_map:null,native_result:null,accepted_object_union_created:false,
    actions:{compiler:0,original:0,opaque_body:0,ref:0,accepted_proof_rebuild:0}
  };
  return {schema:"p196.e8.left-seam.phase-six-normalization.independent-checks.v1",status:"PASS_SOURCE_REVIEW_ONLY_UNCOMPILED",check_count:checks.length,checks,independent_own_declarations:after,full_current_left_attachment:currentLeftAttachments,diagnostic_display:display,current_dependency_attachment:currentDependencyAttachment};
})
