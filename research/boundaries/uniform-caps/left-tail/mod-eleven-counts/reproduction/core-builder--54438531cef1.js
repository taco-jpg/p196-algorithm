function buildGenericOneCore(input, identityOf){
 const {base,scope,specs,providerSpecs,evidencePins,transportControllers,copyRuntime,helper,validator,hydrate,preflightReplacements}=input;
 const J=x=>JSON.stringify(x,null,2), changes=[];
 function plan(label,before,after){if(before===after)throw Error("Empty change "+label);const at=base.indexOf(before);if(at<0||base.indexOf(before,at+1)>=0)throw Error("Nonunique span "+label);changes.push({label,start:at,before,after,before_identity:identityOf(before),after_identity:identityOf(after)});}
 function fn(name){const r=new RegExp("^(?:def|class) "+name+"\\b[^\\n]*","m"),m=r.exec(base);if(!m)throw Error("Missing declaration "+name);const tail=base.slice(m.index+m[0].length),n=/^(?:def|class) [A-Za-z_][A-Za-z0-9_]*[^\n]*/m.exec(tail);return base.slice(m.index,n?m.index+m[0].length+n.index:base.length);}
 function subst(s,b,a){if(!s.includes(b)||s.indexOf(b)!==s.lastIndexOf(b))throw Error("Nonunique in-function change "+b);return s.replace(b,a);}
 function constSpan(name){const r=new RegExp("^"+name+" = json\\.loads\\(r'''[\\s\\S]*?'''\\)\\n","m"),m=r.exec(base);if(!m)throw Error("Missing constant "+name);return m[0];}
 const literal=(name,v)=>name+" = json.loads(r'''"+J(v)+"''')\n";
 const doc=base.slice(base.indexOf('"""'),base.indexOf('"""',base.indexOf('"""')+3)+3);
 plan("scope_docstring",doc,'"""One fresh generic finite inverse-certificate source over two exact original FULL PASS objects.\nSOURCE_ONLY_REVIEW_REQUIRED. Root alone freezes, activates and creates the original source binding.\nThe SubsetFibreInverse and SubsetFibrePrefixMatching objects are copied with their original\ncompiler, same-object official checker, imported audit, transport and physical readback evidence.\nHistorical source-denial snapshots and all runtime/source-entry guards remain in force.\n"""');
 const oldslug="original196-image449-two-source-minimal3-artifact-only";
 plan("prefix",'PREFIX = "research/checkpoints/'+oldslug+'"','PREFIX = "'+scope.prefix+'"');
 plan("temporary_namespace",'ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+oldslug+'-" + RUN)','ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+scope.slug+'-" + RUN)');
 plan("claim_marker",'CLAIM_MARKER = "ORIGINAL196_IMAGE449_TWO_SOURCE_MINIMAL3_ARTIFACT_ONLY_HOSTED_RESERVED"','CLAIM_MARKER = "'+scope.claim_marker+'"');
 plan("selected_source_tuple",/^TARGET_SOURCES = .+$/m.exec(base)[0],'TARGET_SOURCES = ('+JSON.stringify(scope.source_order[0])+',)');
 plan("monotone_excluded_sources",/^EXCLUDED_PRIOR_SOURCES = .+$/m.exec(base)[0],'EXCLUDED_PRIOR_SOURCES = ('+scope.excluded_prior_sources.map(s=>JSON.stringify(s)).join(", ")+')');
 plan("target_specs",constSpan("TARGET_SPECS"),literal("TARGET_SPECS",specs));
 plan("provider_specs",constSpan("PROVIDER_SPECS"),literal("GENERIC_PROVIDER_SPECS",providerSpecs));
 plan("historical_denial_snapshot_pins",constSpan("COPY_AUTHORITIES"),literal("DENIAL_SNAPSHOT_PINS",scope.denial_snapshots));
 if(JSON.stringify(JSON.parse(constSpan("COPY_RUNTIME").split("r'''")[1].split("'''")[0]))!==JSON.stringify(copyRuntime))throw Error("Runtime constant differs");
 const first=constSpan("FACTOR_PROVIDER"),last=constSpan("FACTOR_TRANSPORT_CONTROLLER");
 const constants=base.slice(base.indexOf(first),base.indexOf(last)+last.length);
 plan("generic_evidence_pins",constants,literal("GENERIC_EVIDENCE_PINS",evidencePins)+literal("GENERIC_TRANSPORT_CONTROLLERS",transportControllers));
 if(!/^def validate_accepted_generic_originals\(available\):/m.test(helper)||[...helper.matchAll(/^def /gm)].length!==1)throw Error("Exact one-function generic helper required");
 plan("original_pass_helper",fn("validate_accepted_factor"),helper.endsWith("\n\n")?helper:helper.replace(/\s*$/,"")+"\n\n");
 plan("generic_catalog_qualification",fn("validate_legacy_copy_catalog"),validator);
 plan("generic_raw_copy_installation",fn("hydrate_providers"),hydrate);
 let p=fn("preflight");for(const [b,a]of preflightReplacements)p=subst(p,b,a);plan("single_subject_preflight",fn("preflight"),p);
 plan("artifact_namespace",'name = "'+oldslug+'-" + RUN + "-" + label','name = "'+scope.slug+'-" + RUN + "-" + label');
 let context=fn("preserve_initial_context");context=subst(context,"EXACT_MINIMAL_TWO_PLUS_CARRY_ORIGINAL196_COPY_ONLY_REFERENCE","EXACT_GENERIC_TWO_ORIGINAL_FULL_PASS_COPY_ONLY_REFERENCE");context=subst(context,'"accepted_providers": 2, "original_FULL_PASS_providers": 1','"accepted_providers": 0, "original_FULL_PASS_providers": 2');plan("context_cardinality",fn("preserve_initial_context"),context);
 plan("one_original_binding_admission",fn("root_file_creation_authority"),subst(fn("root_file_creation_authority"),"if len(ids) > 2","if len(ids) > 1"));
 plan("two_copy_binding_wait",fn("await_root_bindings"),subst(fn("await_root_bindings"),"len(INITIAL_PROVIDER_MODULES) != 3","len(INITIAL_PROVIDER_MODULES) != 2"));
 let main=fn("main");main=subst(main,"EXACT_TWO_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION","EXACT_TWO_GENERIC_ORIGINAL_FULL_PASS_COPY_ONLY_HYDRATION");main=subst(main,"ORIGINAL_TWO_FRESH_MEASURED_REPAIR_SOURCE_CHECKS","ORIGINAL_ONE_FRESH_GENERIC_CERTIFICATE_SOURCE_CHECK");plan("scope_stage_labels",fn("main"),main);
 changes.sort((a,b)=>a.start-b.start);for(let i=1;i<changes.length;i++)if(changes[i-1].start+changes[i-1].before.length>changes[i].start)throw Error("Overlapping core spans");
 let code=base;for(const x of changes.slice().reverse())code=code.slice(0,x.start)+x.after+code.slice(x.start+x.before.length);
 let off=0;for(const x of changes){x.result_start=x.start+off;off+=x.after.length-x.before.length;}
 let undo=code;for(const x of changes.slice().reverse()){if(undo.slice(x.result_start,x.result_start+x.after.length)!==x.after)throw Error("Inverse bytes");undo=undo.slice(0,x.result_start)+x.before+undo.slice(x.result_start+x.after.length);}if(undo!==base)throw Error("Whole inverse differs");
 return{code,delta:{schema:"ORIGINAL196_GENERIC_ONE_EXACT_CONTROLLER_DELTA_V1",base:identityOf(base),result:identityOf(code),span_count:changes.length,spans:changes,forward_inverse_exact:true,scope:"One fresh generic source, two original FULL PASS RAW_GIT copies, no selected dependency edge. All source-entry, native, checker, HTTP, resource, denial and artifact gates are retained except explicit exact-scope cardinalities and provider evidence."}};
}