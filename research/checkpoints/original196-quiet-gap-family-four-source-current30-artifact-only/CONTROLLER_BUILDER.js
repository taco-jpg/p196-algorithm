function buildFamilyFourController(B,U,H) {
 const base=B.current33_controller.text, f=U.pythonFunctionSpans(base), source=JSON.parse(B.catalog.text);
 const specs=JSON.parse(B.target_specs.text), drivers=JSON.parse(B.driver_specs.text), review=JSON.parse(B.source_review_map.text);
 const providers=JSON.parse(B.providers.text), selected=providers.accepted_pairs.concat(providers.compiled_proof_providers);
 const policy=JSON.parse(B.family_copy_policy.text), row=JSON.parse(B.family_provider_row.text);
 const stem="original196-quiet-gap-family-four-source-current30-artifact-only";
 const prefix="research/checkpoints/"+stem, owner=8308936759;
 const claim="ORIGINAL196_QUIET_GAP_FAMILY_FOUR_CURRENT30_HOSTED_RESERVED";
 const admission="FFBA_ROOT_QUIET_GAP_FAMILY_FOUR_CURRENT30_FIRST_ENTRY_ADMISSIONS_V1";
 const operations=[];
 function span(start,before,after,reason){if(base.slice(start,start+before.length)!==before)throw Error("span "+reason);operations.push({offset:start,before,after,reason});}
 function one(before,after,reason){const at=base.indexOf(before);if(at<0||base.indexOf(before,at+1)!==-1)throw Error("unique "+reason);span(at,before,after,reason);}
 function line(name,after,reason){const re=new RegExp("^"+name+" = [^\\r\\n]*","m"),m=base.match(re);if(!m)throw Error("line "+name);span(m.index,m[0],after,reason);}
 function json(name,value){const x=U.pythonJSONConstant(base,name);span(x.start,x.before,name+" = json.loads("+JSON.stringify(JSON.stringify(value))+")","constant "+name);}
 function body(name,transform){const x=f[name],after=transform(x.text);if(after===x.text)throw Error("unchanged "+name);span(x.start,x.text,after,"function "+name);}
 const replace=(s,a,b)=>{if(!s.includes(a))throw Error("missing body string "+a);return s.replaceAll(a,b);};
 one('"""Six fixed literal89 sources over thirty-three exact accepted copies.\nInert preparation; Root alone freezes, activates and creates original source bindings.\nAll supplied full-type drivers and fully qualified audit names remain exact.\n"""',
     '"""Four reviewed family sources over thirty exact accepted copies.\nInert preparation; Root alone freezes, activates and creates original source bindings.\nOriginal qualification contexts, supplied full-type drivers and audit names remain exact.\n"""',"module description");
 line("PREFIX",'PREFIX = '+JSON.stringify(prefix),"live prefix");
 line("ROOT",'ROOT = Path(os.environ["RUNNER_TEMP"]) / ('+JSON.stringify(stem+"-")+' + RUN)',"live runtime root");
 line("OWNER_ANCHOR","OWNER_ANCHOR = "+owner,"live owner only");
 line("CLAIM_MARKER","CLAIM_MARKER = "+JSON.stringify(claim),"live claim");
 line("TARGET_SOURCES","TARGET_SOURCES = ("+source.sources.map(t=>JSON.stringify(t.source_identity.git_blob)).join(", ")+")","four fresh sources");
 const excludedLine=base.match(/^EXCLUDED_PRIOR_SOURCES = [^\r\n]*/m)[0];
 const excluded=[...excludedLine.matchAll(/"([0-9a-f]{40})"/g)].map(m=>m[1]);
 const oldTargets=[...base.match(/^TARGET_SOURCES = [^\r\n]*/m)[0].matchAll(/"([0-9a-f]{40})"/g)].map(m=>m[1]);
 const newExcluded=[...new Set([...excluded,...oldTargets,...selected.map(p=>p.source.git_blob)])];
 if(source.sources.some(t=>newExcluded.includes(t.source_identity.git_blob)))throw Error("selected exclusion collision");
 line("EXCLUDED_PRIOR_SOURCES","EXCLUDED_PRIOR_SOURCES = ("+newExcluded.map(x=>JSON.stringify(x)).join(", ")+")","preserve prior exclusions plus original targets and copied family");
 line("ROOT_ADMISSION_BEGIN","ROOT_ADMISSION_BEGIN = "+JSON.stringify("<!-- "+admission+" -->"),"live admission begin");
 line("ROOT_ADMISSION_END","ROOT_ADMISSION_END = "+JSON.stringify("<!-- /"+admission+" -->"),"live admission end");
 json("TARGET_SPECS",specs);json("TYPED_DRIVER_SPECS",drivers);json("SOURCE_REVIEW_SPEC",review);
 const newGlobals=[
  ["ORIGINAL33_AUTHORITY_CATALOG_PIN",B.current33_providers.identity],
  ["FAMILY_CURRENT_PROVIDER_SPECS",selected],["FAMILY_PROVIDER_SPEC",row],
  ["FAMILY_COPY_POLICY_PIN",B.family_copy_policy.identity],["FAMILY_COPY_POLICY",policy],
  ["FAMILY_COPY_AUTHORITY_PINS",providers.authorities],["FAMILY_EVIDENCE_PINS",policy.original_evidence],
  ["FAMILY_PHYSICAL_EVIDENCE_PINS",policy.physical_evidence]
 ].map(([k,v])=>k+" = json.loads("+JSON.stringify(JSON.stringify(v))+")").join("\n")+
 "\nORIGINAL33_AUTHORITY_CATALOG = None\nFAMILY_COPY_VALIDATED = False\n\n";
 span(f.ident.start,"",newGlobals,"new fixed current30 selector and family evidence constants");
 body("preflight",s=>{
  const pairs=[
   ["SIX_FRESH_LITERAL89_SOURCES_EXACT_CURRENT33_NO_REPLAY","FOUR_FRESH_FAMILY_SOURCES_EXACT_CURRENT30_NO_REPLAY"],
   ["Exact six-source distinct review map is still required","Exact four-source distinct review map is still required"],
   ["Exact six reviewed literal89 source catalog","Exact four reviewed family source catalog"],
   ["Exact thirty-three already qualified literal89 prerequisite copies","Exact thirty already qualified family prerequisite copies"],
   ["len(TARGETS) != 6 or len(TARGET_SPECS) != 6","len(TARGETS) != 4 or len(TARGET_SPECS) != 4"],
   ["Exactly the six peer-closed literal89 sources are selected","Exactly the four peer-closed family sources are selected"],
   ["Literal89 exact diagnostic whitelist differs","Family exact diagnostic whitelist differs"],
   ['CATALOG["audit_vector"] != [8, 2, 0, 0, 3, 5]','CATALOG["audit_vector"] != [10, 4, 4, 3]'],
   ['CATALOG["imported_full_type_vector"] != [8, 3, 0, 0, 3, 5]','CATALOG["imported_full_type_vector"] != [10, 6, 7, 3]'],
   ['CATALOG["imported_audit_vector"] != [8, 2, 0, 0, 3, 5]','CATALOG["imported_audit_vector"] != [10, 4, 4, 3]'],
   ["Exact five-edge literal89 dependency/type/audit vectors differ","Exact one-edge family dependency/type/audit vectors differ"],
   ['"targets": 6','"targets": 4'],['"inline_audits": 18','"inline_audits": 21'],['"imported_audits": 18','"imported_audits": 21'],['"imported_full_type_assertions": 19','"imported_full_type_assertions": 26'],['"owned_PASS": 21','"owned_PASS": 18']];
  for(const[a,b]of pairs)s=replace(s,a,b);return s;
 });
 body("root_file_creation_authority",s=>replace(replace(s,"FFBA_ROOT_LITERAL89_SIX_CURRENT33_FIRST_ENTRY_ADMISSIONS_V1",admission),"len(ids) > 6","len(ids) > 4"));
 body("await_root_bindings",s=>replace(s,"len(INITIAL_PROVIDER_MODULES) != 33","len(INITIAL_PROVIDER_MODULES) != 30"));
 body("upload_package",s=>replace(s,"original89-first-hit-six-source-current33-artifact-only-",stem+"-"));
 body("preserve_initial_context",s=>replace(replace(s,"EXACT_LITERAL89_THIRTY_THREE_COPY_REFERENCE","EXACT_FAMILY_THIRTY_COPY_REFERENCE"),'"original_FULL_PASS_providers": 21','"original_FULL_PASS_providers": 18'));
 body("main",s=>replace(replace(s,"EXACT_THIRTY_THREE_LITERAL89_ACCEPTED_COPY_ONLY_HYDRATION","EXACT_THIRTY_FAMILY_ACCEPTED_COPY_ONLY_HYDRATION"),"ORIGINAL_SIX_FRESH_LITERAL89_SOURCE_CHECK","ORIGINAL_FOUR_FRESH_FAMILY_SOURCE_CHECK"));
 body("validate_legacy_copy_catalog",s=>{
  const renamed=s.replace("def validate_legacy_copy_catalog():","def validate_original33_copy_authority():")
     .replaceAll(/\bPROVIDERS\b/g,"ORIGINAL33_AUTHORITY_CATALOG");
  return renamed+B.family_original_helper.text+"\n"+B.family_physical_helper.text+"\n"+B.wrapper_helper.text;
 });
 body("hydrate_providers",s=>{
  for(const[a,b]of [
   ["enumerate(LITERAL89_PROVIDER_SPECS, 1)","enumerate(FAMILY_CURRENT_PROVIDER_SPECS, 1)"],
   ["EXACT_LITERAL89_ORIGINAL_QUALIFIED_PROOF_COPY","EXACT_FAMILY_ORIGINAL_QUALIFIED_PROOF_COPY"],
   ["len(PROVIDER_PINS) != 33 or len(INITIAL_PROVIDER_MODULES) != 33","len(PROVIDER_PINS) != 30 or len(INITIAL_PROVIDER_MODULES) != 30"],
   ["The exact thirty-three copied providers are incomplete","The exact thirty copied providers are incomplete"],
   ["P196_LITERAL89_THIRTY_THREE_COPY_CONTEXT_V1","P196_FAMILY_THIRTY_COPY_CONTEXT_V1"],
   ['"owned_actual_PASS": 21','"owned_actual_PASS": 18'],
   ['"original_authorities": LITERAL89_COPY_AUTHORITY_PINS','"original_authorities": FAMILY_COPY_AUTHORITY_PINS'],
   ['"accepted_support_original_evidence": STAGE33_SUPPORT_EVIDENCE_PINS,','"original33_authority": ORIGINAL33_AUTHORITY_CATALOG_PIN,\n        "accepted_family_original_evidence": FAMILY_EVIDENCE_PINS,\n        "accepted_family_physical_evidence": FAMILY_PHYSICAL_EVIDENCE_PINS,']
  ])s=replace(s,a,b);return s;
 });
 operations.sort((a,b)=>a.offset-b.offset);
 for(let i=1;i<operations.length;i++)if(operations[i-1].offset+operations[i-1].before.length>operations[i].offset)throw Error("overlap");
 let controller=base;for(const op of operations.slice().reverse())controller=controller.slice(0,op.offset)+op.after+controller.slice(op.offset+op.before.length);
 let shift=0;const inverse=operations.map(op=>{const x={offset:op.offset+shift,before:op.after,after:op.before,reason:op.reason};shift+=op.after.length-op.before.length;return x;});
 let restored=controller;for(const op of inverse.slice().reverse()){if(restored.slice(op.offset,op.offset+op.before.length)!==op.before)throw Error("inverse span");restored=restored.slice(0,op.offset)+op.after+restored.slice(op.offset+op.before.length);}
 if(restored!==base)throw Error("inverse mismatch");
 const delta={schema:"P196_FAMILY_CURRENT30_EXACT_REVERSIBLE_CONTROLLER_DELTA_V1",offset_unit:"JavaScript UTF16 code units",baseline:B.current33_controller.identity,result:H(controller),operation_count:operations.length,operations,inverse_operations:inverse};
 return {controller,delta,excluded:newExcluded,prefix,stem,owner,claim,admission};
}

