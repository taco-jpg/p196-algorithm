function buildFamilyRepairFourController(B,U,H) {
 const base=B.basis_controller.text, f=U.pythonFunctionSpans(base), catalog=JSON.parse(B.catalog.text);
 const specs=JSON.parse(B.target_specs.text),drivers=JSON.parse(B.driver_specs.text),review=JSON.parse(B.source_review_map.text);
 const stem="original196-quiet-gap-family-repair01-four-source-current30-artifact-only";
 const prefix="research/checkpoints/"+stem,owner=8308936759;
 const claim="ORIGINAL196_QUIET_GAP_FAMILY_REPAIR01_FOUR_CURRENT30_HOSTED_RESERVED";
 const admission="FFBA_ROOT_QUIET_GAP_FAMILY_REPAIR01_FOUR_CURRENT30_FIRST_ENTRY_ADMISSIONS_V1";
 const ops=[];
 function span(start,before,after,reason){if(base.slice(start,start+before.length)!==before)throw Error("span "+reason);ops.push({offset:start,before,after,reason});}
 function one(before,after,reason){const at=base.indexOf(before);if(at<0||base.indexOf(before,at+1)!==-1)throw Error("unique "+reason);span(at,before,after,reason);}
 function line(name,value,reason){const re=new RegExp("^"+name+" = [^\\r\\n]*","m"),m=base.match(re);if(!m)throw Error("line "+name);span(m.index,m[0],name+" = "+value,reason);}
 function json(name,value){const x=U.pythonJSONConstant(base,name);span(x.start,x.before,name+" = json.loads("+JSON.stringify(JSON.stringify(value))+")","constant "+name);}
 function body(name,fn){const x=f[name],after=fn(x.text);if(after===x.text)throw Error("unchanged "+name);span(x.start,x.text,after,"function "+name);}
 const rep=(s,a,b)=>{if(!s.includes(a))throw Error("missing "+a);return s.replaceAll(a,b);};
 one('"""Four reviewed family sources over thirty exact accepted copies.\nInert preparation; Root alone freezes, activates and creates original source bindings.\nOriginal qualification contexts, supplied full-type drivers and audit names remain exact.\n"""',
     '"""Two measured family proof repairs and two fresh reviewed children over thirty exact copies.\nInert preparation; Root alone freezes, activates and creates original source bindings.\nOriginal consumed histories, literal full-type drivers and copied qualifications remain exact.\n"""',"current selection description");
 line("PREFIX",JSON.stringify(prefix),"fresh namespace");
 line("ROOT",'Path(os.environ["RUNNER_TEMP"]) / ('+JSON.stringify(stem+"-")+' + RUN)',"fresh runtime directory");
 line("CLAIM_MARKER",JSON.stringify(claim),"fresh live claim marker");
 line("TARGET_SOURCES","("+catalog.sources.map(t=>JSON.stringify(t.source_identity.git_blob)).join(", ")+")","four fresh selected identities");
 const oldExcluded=[...base.match(/^EXCLUDED_PRIOR_SOURCES = [^\r\n]*/m)[0].matchAll(/"([0-9a-f]{40})"/g)].map(x=>x[1]);
 const oldSources=[...base.match(/^TARGET_SOURCES = [^\r\n]*/m)[0].matchAll(/"([0-9a-f]{40})"/g)].map(x=>x[1]);
 const excluded=[...new Set(oldExcluded.concat(oldSources))];
 if(catalog.sources.some(t=>excluded.includes(t.source_identity.git_blob)))throw Error("fresh identity excluded");
 line("EXCLUDED_PRIOR_SOURCES","("+excluded.map(x=>JSON.stringify(x)).join(", ")+")","retain exclusions and exclude all four original selected subjects");
 line("ROOT_ADMISSION_BEGIN",JSON.stringify("<!-- "+admission+" -->"),"fresh admission begin");
 line("ROOT_ADMISSION_END",JSON.stringify("<!-- /"+admission+" -->"),"fresh admission end");
 json("TARGET_SPECS",specs);json("TYPED_DRIVER_SPECS",drivers);json("SOURCE_REVIEW_SPEC",review);
 body("preflight",s=>{
  for(const[a,b]of [
   ["FOUR_FRESH_FAMILY_SOURCES_EXACT_CURRENT30_NO_REPLAY","FOUR_FRESH_FAMILY_REPAIR01_SOURCES_EXACT_CURRENT30_NO_REPLAY"],
   ['CATALOG["audit_vector"] != [10, 4, 4, 3]','CATALOG["audit_vector"] != [4, 4, 5, 8]'],
   ['CATALOG["imported_full_type_vector"] != [10, 6, 7, 3]','CATALOG["imported_full_type_vector"] != [6, 7, 9, 8]'],
   ['CATALOG["imported_audit_vector"] != [10, 4, 4, 3]','CATALOG["imported_audit_vector"] != [4, 4, 5, 8]'],
   ["Exact one-edge family dependency/type/audit vectors differ","Exact two-edge repaired-family dependency/type/audit vectors differ"],
   ['"imported_full_type_assertions": 26','"imported_full_type_assertions": 30']
  ])s=rep(s,a,b);return s;
 });
 body("root_file_creation_authority",s=>rep(s,"FFBA_ROOT_QUIET_GAP_FAMILY_FOUR_CURRENT30_FIRST_ENTRY_ADMISSIONS_V1",admission));
 body("upload_package",s=>rep(s,"original196-quiet-gap-family-four-source-current30-artifact-only-",stem+"-"));
 body("main",s=>rep(s,"ORIGINAL_FOUR_FRESH_FAMILY_SOURCE_CHECK","ORIGINAL_FOUR_FRESH_FAMILY_REPAIR01_SOURCE_CHECK"));
 ops.sort((a,b)=>a.offset-b.offset);
 for(let i=1;i<ops.length;i++)if(ops[i-1].offset+ops[i-1].before.length>ops[i].offset)throw Error("overlap");
 let controller=base;for(const op of ops.slice().reverse())controller=controller.slice(0,op.offset)+op.after+controller.slice(op.offset+op.before.length);
 let shift=0;const inverse=ops.map(op=>{const r={offset:op.offset+shift,before:op.after,after:op.before,reason:op.reason};shift+=op.after.length-op.before.length;return r;});
 let restored=controller;for(const op of inverse.slice().reverse()){if(restored.slice(op.offset,op.offset+op.before.length)!==op.before)throw Error("inverse span");restored=restored.slice(0,op.offset)+op.after+restored.slice(op.offset+op.before.length);}
 if(restored!==base)throw Error("inverse controller");
 const current=U.pythonFunctionSpans(controller),literal=[],adapted=[];
 if(Object.keys(current).join("\n")!==Object.keys(f).join("\n"))throw Error("function inventory changed");
 for(const name of Object.keys(f))(f[name].text===current[name].text?literal:adapted).push(name);
 if(JSON.stringify(adapted)!==JSON.stringify(["preflight","upload_package","root_file_creation_authority","main"]))throw Error("unexpected adapted body");
 const delta={schema:"P196_FAMILY_REPAIR01_FOUR_CURRENT30_REVERSIBLE_DELTA_V1",offset_unit:"JavaScript UTF16 code units",baseline:B.basis_controller.identity,result:H(controller),operation_count:ops.length,operations:ops,inverse_operations:inverse,functions:{total:Object.keys(f).length,literal,adapted,added:[]}};
 return{controller,delta,metadata:{schema:"P196_FAMILY_REPAIR01_FOUR_CURRENT30_CORE_METADATA_V1",stem,prefix,owner,claim,admission,excluded,source_ids:catalog.sources.map(t=>t.source_identity.git_blob),original_selected_sources:oldSources,functions:delta.functions,providers:B.providers.identity,selected_edges:catalog.selected_target_dependencies,native_limits_unchanged:true,source_claims:0,original_endpoints:0,native_execution:0}};
}
