"use strict";
function checkAuthor(I,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=x=>JSON.stringify(x,null,2)+"\n";
 const check=(group,name,pass)=>checks.push({group,name,pass:pass===true});
 const R=Object.fromEntries(I.references.map(r=>[r.alias,r])),T=k=>{if(typeof R[k]?.text!=="string")throw Error("Missing input "+k);return R[k].text;},O=k=>JSON.parse(T(k)),P=k=>R[k].pin,pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),id=I.identity;
 check("references","unique_aliases",Object.keys(R).length===I.references.length);
 for(const r of I.references)check("references",r.alias,eq(H(r.text),r.pin)&&/^https:\/\/(?:raw\.githubusercontent\.com|api\.github\.com)\//.test(r.url));
 const src=T("current/native_transcript_parser.cjs"),old=T("baseline/native_transcript_parser.cjs"),S=O("current/STATIC_INPUTS.json"),OS=O("baseline/STATIC_INPUTS.json"),D=O("current/PARSER_DELTA.json");
 const sc=O("runtime/scope.json"),ft=O("runtime/FULL_TYPE_INVENTORY.json"),union=O("runtime/PROVIDER_UNION126.json"),code=T("runtime/prepare_next_history_gate.py"),oldCode=T("baseline/runtime-controller");
 const b=O("bound/ACTUAL_PARSER_BINDING.json"),api=O("bound/binding/API_BINDINGS.json"),contract=O("bound/binding/PARSER_CONTRACT.json"),rc=O("runtime/CONTROL_REVIEW_CONTRACT.json"),rb=O("runtime/ACTUAL_SOURCE_BINDING.json");
 const cm=O("metadata/core"),bm=O("metadata/bound"),rm=O("metadata/runtime"),rbm=O("metadata/runtime-bound"),dir=O("metadata/core-directory"),bd=O("metadata/bound-diff");
 check("authority","core_identity",cm.sha===id.core&&cm.tree.sha===id.coreTree&&eq(cm.parents.map(x=>x.sha),[id.runtimeBound]));
 check("authority","binding_identity",bm.sha===id.bound&&bm.tree.sha===id.boundTree&&eq(bm.parents.map(x=>x.sha),[id.core]));
 check("authority","runtime_identity",rm.sha===id.runtime&&rm.tree.sha===b.runtime_source.tree);
 check("authority","runtime_binding_parent",rbm.sha===id.runtimeBound&&eq(rbm.parents.map(x=>x.sha),[id.runtime]));
 check("authority","exact_core_additions",b.source_diff_files.length===9&&b.source_diff_files.every(x=>x.status==="added")&&eq(b.source_diff_files.map(x=>x.filename).sort(),I.core_files.map(f=>id.prefix+"/"+f).sort()));
 check("authority","exact_binding_additions",bd.files.length===3&&bd.files.every(x=>x.status==="added")&&eq(bd.files.map(x=>x.filename).sort(),I.bound_files.map(f=>id.prefix+"/"+f).sort()));
 for(const f of I.core_files){const leaf=dir.find(x=>x.name===f);check("authority","core_leaf/"+f,leaf?.sha===P("current/"+f).git_blob&&leaf?.size===P("current/"+f).bytes&&eq(b.source_files[f],{commit:id.core,path:id.prefix+"/"+f,...P("current/"+f)}));}
 for(const f of I.bound_files)check("authority","bound_leaf/"+f,bd.files.find(x=>x.filename===id.prefix+"/"+f)?.sha===P("bound/"+f).git_blob);
 check("binding","actual_parser_origin",eq(b.source_origin,{commit:id.core,path:id.prefix+"/native_transcript_parser.cjs",...P("current/native_transcript_parser.cjs")}));
 check("binding","actual_static_origin",eq(b.static_origin,{commit:id.core,path:id.prefix+"/STATIC_INPUTS.json",...P("current/STATIC_INPUTS.json")}));
 check("binding","api_resolves_self_reference",api.source_commit===id.core&&api.source_binding_pending===false&&eq(api.source_origin,b.source_origin)&&eq(api.static_origin,b.static_origin));
 check("binding","contract_resolves_self_reference",contract.current_parser_source_commit===id.core&&contract.current_parser_binding_pending===false&&contract.current_native_source===id.runtime&&contract.current_native_binding===id.runtimeBound);
 check("binding","actual_runtime_contract",rc.reviewed_commit===id.runtime&&rc.source_identity_binding_pending===false&&rb.source_commit===id.runtime&&rb.source_tree===rm.tree.sha);
 check("binding","current_descriptor",rc.target_descriptor_sha256===D.target_descriptor_sha256&&rb.target_descriptor_sha256===D.target_descriptor_sha256&&b.target_descriptor_sha256===D.target_descriptor_sha256&&code.includes('TARGET_DESCRIPTOR_SHA="'+D.target_descriptor_sha256+'"'));
 check("binding","controller_actual_role_leaf",eq(pin(rb.roles.controller),P("runtime/prepare_next_history_gate.py"))&&rb.roles.controller.actual_leaf.sha===P("runtime/prepare_next_history_gate.py").git_blob);
 check("delta","three_text_frames",D.parser_frames.length===3);
 let fwd=old;for(const f of D.parser_frames){check("delta","text_forward/"+f.id,fwd.split(f.before).length-1===f.count);fwd=fwd.split(f.before).join(f.after);}
 check("delta","complete_text_forward",fwd===src);
 let inv=src;for(const f of [...D.parser_frames].reverse()){check("delta","text_inverse/"+f.id,inv.split(f.after).length-1===f.count);inv=inv.split(f.after).join(f.before);}
 check("delta","complete_text_inverse",inv===old);
 check("delta","parser_whole_pins",eq(pin(D.baseline_parser),P("baseline/native_transcript_parser.cjs"))&&eq(D.current_parser_pin,P("current/native_transcript_parser.cjs")));
 check("delta","three_static_fields",eq(D.static_json_frames.map(x=>x.path),["/source_core","/controller_pin","/scope_template"]));
 let obj=JSON.parse(T("baseline/STATIC_INPUTS.json"));for(const f of D.static_json_frames){const k=f.path.slice(1);check("delta","static_forward/"+k,eq(obj[k],f.before));obj[k]=f.after;}
 check("delta","complete_static_forward",J(obj)===T("current/STATIC_INPUTS.json"));
 for(const f of [...D.static_json_frames].reverse()){const k=f.path.slice(1);check("delta","static_inverse/"+k,eq(obj[k],f.after));obj[k]=f.before;}
 check("delta","complete_static_inverse",J(obj)===T("baseline/STATIC_INPUTS.json"));
 check("delta","static_whole_pins",eq(pin(D.baseline_static),P("baseline/STATIC_INPUTS.json"))&&eq(D.current_static_pin,P("current/STATIC_INPUTS.json")));
 check("literal","generic25151",src.slice(0,25151)===old.slice(0,25151)&&eq(H(src.slice(0,25151)),D.generic_prefix_pin)&&D.generic_prefix_pin.git_blob==="30c6a501955854458c77529902222c84b7fa877c");
 for(const f of ["hash_runtime.cjs","run_parser.mjs","ACTUAL_INPUT_TEMPLATE.json"])check("literal",f,T("current/"+f)===T("baseline/"+f));
 const strip=s=>Object.fromEntries(Object.entries(s).filter(([k])=>!["source_core","controller_pin","scope_template"].includes(k)));
 check("literal","all_other_static_fields",eq(strip(S),strip(OS)));
 check("static","compiled_static_pin",src.includes("const NEXT_THREE_FIFTEEN_FOUR_STATIC_PIN = "+JSON.stringify(P("current/STATIC_INPUTS.json"))+";"));
 check("static","fixed_current_core_comparison",src.includes('fixed.source_core === "'+id.runtime+'"')&&!src.includes('fixed.source_core === "'+OS.source_core+'"'));
 check("static","complete_actual_scope",eq(S.scope_template,sc));
 check("static","complete_actual_types",eq(S.fullTypes,ft)&&eq(api.full_type_inventory,ft));
 check("static","complete_controller_pin",eq(S.controller_pin,P("runtime/prepare_next_history_gate.py"))&&S.source_core===id.runtime);
 check("static","prepared_not_frozen",sc.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>sc[k]===null));
 check("static","exact_five_freeze_fields",eq(S.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 check("static","fixed_counts",eq(S.fixed_counts,{modules:3,endpoints:7,native_stages:9,retained_providers:126,prospective_modules:129})&&sc.new_module_count===3&&sc.new_endpoint_count===7&&sc.new_native_stages===9&&sc.old_module_count===126);
 check("static","provider_union_pin",eq(S.provider_union_pin,P("runtime/PROVIDER_UNION126.json")));
 check("static","unchanged_other_two_targets",eq(sc.targets.slice(1),OS.scope_template.targets.slice(1)));
 check("types","ordered_three_modules_seven_endpoints",eq(sc.targets.map(x=>x.module),ft.modules.map(x=>x.module))&&ft.modules.length===3&&ft.modules.reduce((n,m)=>n+m.endpoints.length,0)===7);
 for(let i=0;i<ft.modules.length;i++){const m=ft.modules[i],target=sc.targets[i];check("types","complete_literal_maps/"+m.module,eq(m,OS.fullTypes.modules[i]));for(const ep of m.endpoints)check("types",ep,typeof m.full_public_types[ep]==="string"&&m.full_public_types[ep].length>0&&m.full_public_types[ep]===m.full_expanded_types[ep]&&m.raw_public_types[ep]===m.raw_expanded_types[ep]&&m.raw_public_types[ep].trim()===m.full_public_types[ep]&&m.explicit_argument_counts[ep]===m.argument_order[ep].length&&eq(target.argument_order[ep],m.argument_order[ep])&&target.explicit_argument_counts[ep]===m.explicit_argument_counts[ep]);}
 const target=sc.targets[0],g=O("current-genuine");
 check("repair","7182_source_pin",target.source_origin_commit==="7182dcd1ab6e36be04c38455d69b1af4a08c69b0"&&eq({bytes:target.source_bytes,sha256:target.source_sha256,git_blob:target.source_git_blob},P("repair/source")));
 check("repair","9136_original_audit_pin",target.audit_origin_commit==="9136c53499c34817ecf2c3707557957a317755b1"&&eq({bytes:target.audit_bytes,sha256:target.audit_sha256,git_blob:target.audit_git_blob},P("repair/audit")));
 check("repair","648308_genuine_pin",target.original_source_review.commit==="648308d8bf57f4763e562c8bb51da1c97eae6549"&&eq(pin(target.original_source_review),P("current-genuine")));
 check("repair","strict_review_current_authority",g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.source_origin===target.source_origin_commit&&g.audit_origin===target.audit_origin_commit&&g.explicit_imported_types===3);
 for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("repair","current_"+field,eq(g[field],ft.modules[0][field]));
 for(const ep of ft.modules[0].endpoints){const name=ep.split(".").pop(),raw=ft.modules[0].raw_public_types[ep];check("repair","source_header/"+name,T("repair/source").includes("theorem "+name+raw+":= by"));check("repair","audit_type/"+name,T("repair/audit").includes("example"+raw+":= by"));}
 const om=Object.fromEntries(union.providers.map(x=>[x.module,{bytes:x.object.bytes,sha256:x.object.sha256}]));
 check("providers","exact126_keys",union.providers.length===126&&union.provider_count===126&&eq(Object.keys(om).sort(),Object.keys(S.expectedOldObjects).sort()));
 for(const [name,p]of Object.entries(om))check("providers",name,eq(p,S.expectedOldObjects[name])&&eq(p,OS.expectedOldObjects[name]));
 const stage=s=>{const a=s.indexOf("    def stage("),z=s.indexOf("\n    def ",a+1);if(a<0||z<a)throw Error("Incomplete native stage");return s.slice(a,z+1);};
 check("native_contract","strict_stage5290_literal",stage(code)===stage(oldCode)&&eq(H(stage(code)),S.native_stage_pin)&&S.native_stage_pin.bytes===5290);
 check("native_contract","all_controller_callable_bodies_literal",code.search(/^def /m)>0&&code.slice(code.search(/^def /m))===oldCode.slice(oldCode.search(/^def /m)));
 check("native_contract","workflow_literal",T("runtime/research-serotine95-next-history.yml.txt")===T("baseline/runtime-workflow"));
 for(const key of ["preflight","prepare","native","collect"])check("native_contract","step/"+key,T("runtime/research-serotine95-next-history.yml.txt").includes("name: "+S.expected_step_names[key]));
 check("native_contract","workflow_name",T("runtime/research-serotine95-next-history.yml.txt").includes("name: "+S.expected_workflow_name));
 check("native_contract","inherited_official_checker_binding",S.expectedCheckerSha256===OS.expectedCheckerSha256&&S.expectedCheckerSha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&code.includes('self.checker=self.bound["toolchain"]["checker"]["path"]')&&oldCode.includes('self.checker=self.bound["toolchain"]["checker"]["path"]'));
 check("caller","same_function_signature",src.includes("function verifyNextThreeFifteenFourNativeTranscript(input, staticText, U)")&&api.signature==="verifyNextThreeFifteenFourNativeTranscript(input, staticText, U)");
 const t=O("current/ACTUAL_INPUT_TEMPLATE.json");
 check("caller","blank_actual_input",t.log===null&&Object.values(t.identity).every(v=>v===null)&&t.scope===null&&eq(Object.keys(t.terminalPin),["bytes","sha256"]));
 check("caller","terminal_pin_two_fields",src.includes('H.eq(input.terminalPin,\n      {bytes:terminal.bytes,sha256:terminal.sha256})'));
 check("caller","fail_closed_accepted_authority",src.includes("const verifiedNames = valid ? base.verified_accepted_modules : [];")&&src.includes("partition:valid ? base.partition : null"));
 check("caller","single_saved_original_adapter",T("current/run_parser.mjs").includes("args.length !== 3")&&T("current/run_parser.mjs").includes('flag:"wx"'));
 check("qualifications","baseline_source_genuine_reused_only",O("baseline-genuine").source_commit==="e2ea6c4f8f81f5afc8b4f2d960eda9a65f8baa20"&&O("baseline-genuine").status==="SOURCE_REVIEW_PASS_ACTUAL_INPUT_PENDING"&&contract.prior_parser_genuine.rerun===false);
 check("qualifications","author_not_independent_reviewer",contract.author_agent==="/root/verification_access"&&contract.independent_approval===false&&contract.peer_review_required===true&&b.independent_approval===false);
 check("qualifications","zero_prohibited_operations",Object.values(I.operations).every(x=>x===0)&&b.actual_parser_invocations===0&&b.synthetic_parser_invocations===0);
 const groups={};for(const x of checks){groups[x.group]??={passed:0,failed:0};groups[x.group][x.pass?"passed":"failed"]++;}
 return {schema:"p196-reflected-carry-retry-parser-author-checks-v1",status:checks.every(x=>x.pass)?"AUTHOR_SOURCE_API_PASS_ACTUAL_INPUT_PENDING":"AUTHOR_SOURCE_CHECK_FAILED",source_core:id.core,binding:id.bound,runtime_source:id.runtime,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,groups,checks,reference_count:I.references.length,reference_bytes:I.references.reduce((n,x)=>n+x.pin.bytes,0),operations:I.operations};
}
