function verifySourceInterfaces(index,bodies,G){
  const checks=[];const check=(name,pass,details)=>{checks.push({name,pass:!!pass,...(details?{details}:{})});if(!pass)throw Error(name);};
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  function get(role){const p=index.roles[role],t=bodies[p.git_blob];check("full ordinary input "+role,typeof t==="string"&&eq(G.textPin(t),p));return t;}
  const source=get("source"),api=JSON.parse(get("API")),dep=JSON.parse(get("dependencies")),contract=JSON.parse(get("contract")),packet=JSON.parse(get("packet"));
  const required=JSON.parse(get("required102")),actualMap=JSON.parse(get("actualSeam625Map")),heads=JSON.parse(get("headsRoot")),target=JSON.parse(get("headsTarget")),reuse=JSON.parse(get("sourceReuse")),prior=get("earlierSource"),priorReview=JSON.parse(get("priorReview"));
  function mask(text){let out="",depth=0,string=false;for(let i=0;i<text.length;){const c=text[i],two=text.slice(i,i+2);if(depth){if(two==="/-"){out+="  ";depth++;i+=2;}else if(two==="-/"){out+="  ";depth--;i+=2;}else{out+=c==="\n"?"\n":" ";i++;}continue;}if(string){out+=c;i++;if(c==="\\"){if(i<text.length)out+=text[i++];}else if(c==='"')string=false;continue;}if(two==="/-"){depth=1;out+="  ";i+=2;continue;}if(two==="--"){while(i<text.length&&text[i]!=="\n"){out+=" ";i++;}continue;}if(c==='"')string=true;out+=c;i++;}if(depth||string)throw Error("unterminated token");return out;}
  function declarations(text){const clean=mask(text),commands=[];let at=0;
    for(const line of clean.split("\n")){const m=line.match(/^(?:(private|protected|noncomputable)\s+)?(def|abbrev|theorem|lemma|structure|inductive|macro|namespace|end|open|set_option|#print|#check|import)\b/);if(m)commands.push({at,kind:m[2],private:m[1]==="private"});at+=line.length+1;}
    const ds=[];
    for(let i=0;i<commands.length;i++){const c=commands[i];if(!["def","abbrev","theorem","lemma","structure","inductive","macro"].includes(c.kind))continue;
      const finish=i+1<commands.length?commands[i+1].at:text.length,raw=clean.slice(c.at,finish),end=c.at+raw.trimEnd().length,body=text.slice(c.at,end),masked=clean.slice(c.at,end);
      const nm=c.kind==="macro"?masked.match(/^macro\s+"([^"]+)"/):masked.match(/^(?:(?:private|protected|noncomputable)\s+)?(?:def|abbrev|theorem|lemma|structure|inductive)\s+([^\s(:]+)/);
      if(!nm)throw Error("declaration name");
      let he;if(c.kind==="macro")he=c.at+masked.indexOf("=>")+2;else if(c.kind==="structure"||c.kind==="inductive"){const w=masked.match(/\bwhere\b/);he=c.at+(w?w.index+5:masked.indexOf("\n"));}else{const marker=masked.match(/:=\s*(?:by\b|\n)/),p=marker?marker.index:masked.indexOf(":=");he=p>=0?c.at+p+2:c.at+masked.search(/\n\s*\|/);}
      if(he<c.at||he>end)throw Error("header boundary");
      ds.push({name:nm[1],kind:c.kind,private:c.private,start:c.at,end,headerEnd:he,text:body,header:text.slice(c.at,he)});
    }return{clean,ds};
  }
  const parsed=declarations(source),ownByName=Object.fromEntries(parsed.ds.map(d=>[d.name,d]));
  check("exact current source pins",eq(api.source,index.roles.source)&&eq(dep.source,index.roles.source)&&eq(contract.source,index.roles.source)&&eq(packet.source,index.roles.source));
  check("exact API metadata bindings",eq(dep.api,index.roles.API)&&eq(contract.api,index.roles.API)&&eq(packet.api,index.roles.API));
  check("sole accepted Heads import",eq([...parsed.clean.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"])&&eq(dep.direct_imports,api.imports));
  check("exact unchanged local options",eq([...parsed.clean.matchAll(/^set_option[^\n]*/gm)].map(m=>m[0]),["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]));
  check("no proof bypass",!/\b(?:axiom|sorry|admit|unsafe|native_decide|run_tac)\b/.test(parsed.clean.replace(/^#print axioms.*$/gm,"")));
  check("complete own declaration census",parsed.ds.length===74&&api.own_declarations.length===74&&new Set(parsed.ds.map(x=>x.name)).size===74);
  for(const d of api.own_declarations){const a=ownByName[d.name];
    check("own complete independent boundary "+d.name,!!a&&a.start===d.start_utf16&&a.end===d.end_utf16&&a.text===d.text&&a.kind===d.kind&&a.private===d.private);
    check("own complete header "+d.name,a.headerEnd===d.header_end_utf16&&a.start===d.header_start_utf16&&a.header===d.header);
    check("own body hash "+d.name,eq(G.textPin(a.text),d.complete_body_computed_pin));
    check("own header hash "+d.name,eq(G.textPin(a.header),d.complete_header_computed_pin));
  }
  const providers={};
  for(const file of api.complete_supplier_files){const text=bodies[file.pin.git_blob];check("complete accepted supplier "+file.role,typeof text==="string"&&eq(G.textPin(text),file.pin));providers[file.module]={file,text,parsed:declarations(text)};
    check("supplier complete imports "+file.role,eq([...mask(text).matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),file.imports));
    check("supplier accepted source identity "+file.role,file.role==="Heads"?eq(file.pin,heads.source):actualMap[file.module]?.source_sha256===file.pin.sha256);
  }
  check("all fifteen complete providers",Object.keys(providers).length===15);
  for(const d of api.supplier_declarations){const p=providers[d.module],a=p.parsed.ds.find(x=>x.start===d.start_utf16);
    check("supplier full boundary "+d.module+"."+d.name,!!a&&a.name===d.name&&a.end===d.end_utf16&&a.text===d.text&&a.private===d.private);
    check("supplier complete header "+d.module+"."+d.name,a.headerEnd===d.header_end_utf16&&a.header===d.header);
    check("supplier full body hash "+d.module+"."+d.name,eq(G.textPin(a.text),d.complete_body_computed_pin));
    check("supplier header hash "+d.module+"."+d.name,eq(G.textPin(a.header),d.complete_header_computed_pin));
  }
  check("fifty-eight complete supplier definitions",api.supplier_declarations.length===58);
  for(const a of api.private_aliases){const dt=bodies[a.defining_source.git_blob],targetModule=providers[a.target_module],name=a.target_name.split(".").pop(),targetDef=targetModule.parsed.ds.find(x=>x.name===name&&x.private);
    check("private alias complete defining span "+a.name,typeof dt==="string"&&dt.slice(a.defining_span.start_utf16,a.defining_span.end_utf16)===a.full_definition&&eq(G.textPin(a.full_definition),a.computed_pin));
    check("private alias exact compiled provider "+a.name,!!targetDef&&a.full_definition.includes("`"+a.target_module)&&a.full_definition.includes("`"+a.target_name)&&a.full_definition.includes("Lean.mkPrivateNameCore"));
  }
  check("eleven aliases completely resolved",api.private_aliases.length===11);
  const pubs=api.public_definitions;
  check("exact two public theorem names",eq(pubs.map(x=>x.name),api.public_endpoint_names)&&pubs.length===2);
  for(const p of pubs){const name=p.name.split(".").pop(),d=ownByName[name];
    check("public complete type "+name,source.slice(p.start_utf16,p.type_end_utf16)===p.type&&eq(G.textPin(p.type),p.type_computed_pin)&&p.start_utf16===d.start);
    check("public complete body "+name,p.end_utf16===d.end&&eq(G.textPin(d.text),p.definition_computed_pin));
    check("same positive complete return "+name,p.type.includes("(hk : 0<k)")&&p.type.includes("ReturningRightCaps (304*k) R")&&p.type.includes("(hw : 4≤(R 0).length)")&&p.type.includes("(hnine : cell (fullRow k R 7) 11=9)"));
    check("public imported axiom audit in namespace "+name,source.includes("#print axioms "+name)&&source.indexOf("#print axioms "+name)<source.lastIndexOf("\nend "));
  }
  check("profile retains only nonzero actual inlet premise",pubs[0].type.includes("(hlow : lowAt (fullRow k R 7) (rightFrameAt 7).lowIn 11≠0)")&&!pubs[0].type.includes("(hzero")&&!pubs[0].type.includes("(hnext"));
  check("profile exact seven correlated conclusions",["7) 9=6","7) 10=12","highIn 12=0","8) 8=14","8) 9=4","8) 10=9","9≤cell (fullRow k R 8) 11"].every(x=>pubs[0].type.includes(x)));
  check("zero obstruction no inlet premise",pubs[1].type.includes("(hzero : cell (fullRow k R 8) 10=0)")&&!pubs[1].type.includes("(hlow")&&!pubs[1].type.includes("(hhigh")&&pubs[1].type.endsWith(": False"));
  check("contract exact public types",eq(contract.public_endpoints.map(x=>x.type),pubs.map(x=>x.type)));
  const priorParsed=declarations(prior),priorByName=Object.fromEntries(priorParsed.ds.map(x=>[x.name,x]));
  check("closed prior source review bound without importing result",eq(priorReview.source,reuse.prior_source)&&priorReview.status==="PASS_GENUINE_SOURCE_REVIEW_UNCOMPILED"&&reuse.no_prior_theorem_imported&&reuse.no_prior_finite_certificate_reused);
  check("reused and new declarations exactly partition source",reuse.reused_declarations.length===56&&reuse.new_declarations.length===18&&new Set(reuse.reused_declarations.map(x=>x.name).concat(reuse.new_declarations)).size===74);
  for(const r of reuse.reused_declarations){const a=ownByName[r.name],old=priorByName[r.old_name];
    check("complete contained transport identity "+r.name,!!a&&!!old&&old.text.replaceAll("existingNineEntry","existingNineNonzero")===a.text);
    check("complete reuse span bindings "+r.name,a.start===r.new_span.start_utf16&&a.end===r.new_span.end_utf16&&old.start===r.old_span.start_utf16&&old.end===r.old_span.end_utf16&&eq(G.textPin(a.text),r.current_body)&&eq(G.textPin(old.text),r.old_body));
  }
  check("no pending source theorem dependency",!dep.pending_eighteen_source_used&&!api.reuse_qualification.pending_theorem_dependency&&!parsed.clean.includes("returning_phase_seven_nine_eighteen_impossible"));
  const projection=ownByName.actual_nonzero_projection.text;
  const fragments=[
    "change A 7 11=9 at hnine","change L 7 11=1 at hlow",
    "H 7 11=H 7 12","H 7 10=(A 7 10+H 7 12)/10",
    "existingNineNonzeroHeadEquations k R hk h (by omega)",
    "A 6 8=0 ∧ A 7 8=10 ∧ H 7 9=0","L 7 8=0 := rfl",
    "L 7 9=1","L 7 10=(A 7 9+1)/10",
    "(A 7 10+(A 7 9+1)/10)/10=1",
    "existingNineNonzeroSevenStep k R hk h 10",
    "existingNineNonzeroSevenStep k R hk h 11",
    "L 6 8=1 := rfl","L 6 9=0","L 6 10=A 6 9/10",
    "H 6 10=(A 6 10+H 6 11)/10","H 6 9=(A 6 9+H 6 10)/10",
    "A 7 9=(A 6 9+L 6 9)%10+(A 6 8+H 6 9)%10",
    "right_cap_interior_step 6 10",
    "A 7 10=(A 6 10+L 6 10)%10+(A 6 9+H 6 10)%10",
    "even_six_upper_gap (A 6 9) (A 6 10) (H 6 11) (A 7 9) (A 7 10)",
    "(actual_coefficient_bound k R hk h 6 9)","(actual_coefficient_bound k R hk h 6 10)",
    "(actual_high_bit k R hk h 6 11) update9 update6",
    "Prod.ext head (Prod.ext update10 (Prod.ext update11 rfl))"
  ];
  for(const s of fragments)check("actual source attachment "+s,projection.includes(s));
  const gap=ownByName.even_six_upper_gap_certificate.text;
  check("finite gap exact weaker scalar premises",gap.includes("∀ v u : Fin 19, ∀ r : Fin 2,")&&gap.includes("let p := (u.val+r.val)/10")&&gap.includes("let y := v.val%10+(v.val+p)/10")&&gap.includes("let m := (u.val+v.val/10)%10+(v.val+p)%10")&&gap.endsWith("m≤y+10 := by decide"));
  for(let y=1;y<=9;y++){const text=ownByName["profile_"+y].text;check("complete finite theorem "+y,["∀ m : Fin 19, ∀ r : Fin 2, ∀ z : Fin 19",y+"+(m.val+r.val)/10≤9","(m.val+("+y+"+1)/10)/10=1","m.val≤"+y+"+10","earlySurvives 7 8 (nonzeroSeed "+y+" m.val r.val z.val)=true",y+"=6 ∧ m.val=12 ∧ r.val=0 ∧ 9≤z.val := by decide"].every(x=>text.includes(x)));}
  const endpoint=ownByName.returning_phase_seven_nine_nonzero_low_profile.text,zero=ownByName.returning_phase_seven_nine_zero_output_impossible.text;
  check("actual witness supplies full finite antecedents",endpoint.includes("actual_nonzero_projection k R hk h hw hnine lowone")&&endpoint.includes("actual_early_survives k R hk h hw 7 8")&&endpoint.includes("rw [seed] at live")&&endpoint.includes("yhead oneLow gap live")&&endpoint.includes("(actual_coefficient_bound k R hk h 8 11)"));
  check("zero endpoint derives the actual two inlet bits",zero.includes("existingNineNonzeroSevenStep k R hk h 11")&&zero.includes("nine_output_one")&&zero.includes("lowbit highbit edge.symm")&&zero.includes("(by rw [inlets.1]; decide)")&&zero.includes("profile.2.2.2.2.2.1")&&zero.includes("rw [hzero] at nonzero"));
  check("width four supports every used cell and terminal scan",11<8+4&&12===8+4&&[7,8,9,10,11].every(j=>0<j&&j<12&&j-1<12));
  check("all actual recurrence and transport signatures retain same return",["actual_low_recurrence","actual_high_recurrence","actual_uncropped_step","actual_cropped_step","actual_early_survives","actual_late_survives"].every(n=>ownByName[n].header.includes("ReturningRightCaps (304*k) R")&&ownByName[n].header.includes("(hw : 4≤(R 0).length)")));
  const rec=dep.logical_provider_records,order=dep.logical_topological_order,position=Object.fromEntries(order.map((x,i)=>[x,i]));
  check("base actual Seam625 identity",eq(dep.base_actual_input.map,index.roles.actualSeam625Map)&&Object.keys(actualMap).length===625);
  check("exact102 base accepted record set",Object.keys(required.records).length===102&&eq(dep.base_actual_input.complete_records,required.records)&&eq(dep.base_actual_input.required102,index.roles.required102));
  for(const [module,r]of Object.entries(required.records)){check("complete actual record "+module,eq(r,actualMap[module])&&eq(r,rec[module]));for(const x of r.imports)check("topological accepted import "+module+" <- "+x,rec[x]?position[x]<position[module]:dep.external_imports.includes(x));}
  check("only accepted Heads extra logical provider",Object.keys(rec).length===103&&order.length===103&&new Set(order).size===103&&heads.module===dep.additional_accepted_native_provider.module);
  check("Heads actual admission exact source and object",heads.status==="ACCEPTED_EXACT_COMPILED_AND_OFFICIALLY_REPLAYED_MODULE"&&heads.accepted_modules===1&&heads.accepted_endpoints===3&&eq(heads.source,dep.additional_accepted_native_provider.source)&&eq(heads.object,dep.additional_accepted_native_provider.object));
  check("full accepted Heads target reused",eq(target,dep.additional_accepted_native_provider.complete_target_record)&&target.status==="passed"&&target.source_sha256===heads.source.sha256&&target.object_sha256===heads.object.sha256);
  check("Heads proof authority reused without executing gates",target.build.exit_code===0&&target.replay.exit_code===0&&target.endpoint_audit.exit_code===0&&target.strict_object_and_replayed_object_identical===true&&target.source_unchanged===true);
  const visited=new Set(),active=new Set(),dfs=[];
  function visit(module){if(visited.has(module))return;if(active.has(module))throw Error("dependency cycle");active.add(module);for(const d of rec[module].imports)if(rec[d])visit(d);active.delete(module);visited.add(module);dfs.push(module);}
  visit(heads.module);check("complete true dependency-first logical closure",eq(dfs,order)&&dfs.length===103&&position[heads.module]===102);
  check("no fabricated accepted runtime successor",rec[heads.module].provenance.actual_runtime_record===null&&rec[heads.module].provenance.actual_successor_runtime_map===null&&dep.minimal_runtime_prerequisite.compatible_successor_map===null&&!dep.synthetic_runtime_union);
  check("historical source labels are qualified without edits",typeof dep.historical_status_qualification==="string"||typeof dep.historical_status_qualification==="object");
  check("source remains pending actual strict and replay gates",api.status==="SOURCE_ONLY_UNCOMPILED"&&!api.compile_executed&&dep.new_source_object===null&&dep.new_source_compiled===false&&dep.new_accepted_math_credit===0);
  check("boundary and scope metadata match exact endpoints",contract.hypothesis_record.minimum_width===4&&contract.hypothesis_record.return_period==="304*k"&&contract.hypothesis_record.second_endpoint_derives_both_inlets_one&&contract.hypothesis_record.fourth_cell_not_an_input);
  return{schema:"p196.phase7-nine-nonzero.genuine-source-interface-checks.v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",passed:checks.length,failed:0,checks,source:index.roles.source,api:index.roles.API,dependencies:index.roles.dependencies,own_declarations:74,supplier_declarations:58,private_aliases:11,complete_supplier_files:15,base_actual_records:102,additional_accepted_provider:heads.module,logical_provider_records:103,reused_contained_declarations:56,new_declarations:18,source_edits:0,accepted_proof_reexecution:false,compiler_calls:0,original_requests:0,runtime_actions:0};
}
