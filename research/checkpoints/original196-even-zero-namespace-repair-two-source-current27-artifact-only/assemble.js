function assembleEvenTwo(input, parser) {
 const {metadata:meta, catalog, providers, inherited_controller:basis, baseline_controller:executed, source_review, baseline_specs, baseline_drivers}=input;
 let code=basis; const edits=[];
 const replace=(before,after,label,expected=1)=>{
  const positions=[];let p=0;while((p=code.indexOf(before,p))>=0){positions.push(p);p+=before.length;}
  if(positions.length!==expected)throw Error(label+": expected "+expected+", found "+positions.length);
  for(let j=positions.length-1;j>=0;j--){const at=positions[j];edits.push({label,start:at,before,after});code=code.slice(0,at)+after+code.slice(at+before.length);}
 };
 const line=(name,value)=>{const m=code.match(new RegExp("^"+name+" = [^\\n]*","m"));if(!m)throw Error("constant "+name);replace(m[0],name+" = "+value,name);};
 const jsonConstant=(name,value)=>{const c=parser.pythonJSONConstant(code,name);replace(c.before,name+" = json.loads("+JSON.stringify(JSON.stringify(value))+")",name);};
 const functionChange=(name,changes)=>{const f=parser.pythonFunctionSpans(code)[name];if(!f)throw Error("function "+name);let next=f.text;for(const [before,after,count=1] of changes){if(next.split(before).length-1!==count)throw Error("function "+name+" fragment "+before);next=next.split(before).join(after);}replace(f.text,next,name);};
 const oldSlug="original196-nine-output-grammar-and-bad-cell-three-source-current27-artifact-only";
 const oldAdmission="FFBA_ROOT_NINE_OUTPUT_BAD_CELL_THREE_CURRENT27_FIRST_ENTRY_ADMISSIONS_V1";
 const header=code.match(/^#![^\n]*\n"""[\s\S]*?"""/)[0];
 replace(header,'#!/usr/bin/env python3\n"""Two fresh exact even-zero namespace repairs over 27 accepted copied providers.\nRoot alone freezes, activates and creates the two original source bindings.\nThe exact 18-provider source closure plus nine retained accepted copies is explicit.\n"""',"header");
 replace(oldSlug,meta.slug,"current namespace",3);
 line("CLAIM_MARKER",JSON.stringify(meta.claim_marker));
 line("TARGET_SOURCES","("+catalog.sources.map(s=>JSON.stringify(s.source_identity.git_blob)).join(", ")+")");
 const ex=code.match(/^EXCLUDED_PRIOR_SOURCES = (\([^\n]*\))$/m);
 const oldExcluded=JSON.parse("["+ex[1].slice(1,-1)+"]");
 const excluded=[...new Set([...oldExcluded,...["254c25062dc82d016a7abf0e12675cfd348e13c3","78268db70b64ab9c6854d971555bd785f0248dda","212212cdf29195e26527d1cbfe402ba606d699f9","df0ea2543133a96afc72475ade4fee5a9b8848b6","47610b83cabab30167e44671b31dda05482ae4f3","b0b2e9bb96d71e74ff3f1954b970e7586418771c","93c25b48129af28753f3f57034b49a53bf5c02bc"]])];
 line("EXCLUDED_PRIOR_SOURCES","("+excluded.map(x=>JSON.stringify(x)).join(", ")+")");
 replace(oldAdmission,meta.admission_schema,"current admission",3);
 const specs=catalog.sources.map((s,i)=>({...baseline_specs[i],source:s.source_identity,verification_scope:s.verification_scope,proof_claim:s.proof_claim,predecessor:s.predecessor}));
 const drivers=Object.fromEntries(catalog.sources.map(s=>[s.module,baseline_drivers[s.module]]));
 jsonConstant("TARGET_SPECS",specs);jsonConstant("TYPED_DRIVER_SPECS",drivers);
 jsonConstant("SOURCE_REVIEW_SPEC",source_review);
 jsonConstant("CURRENT27_COPY_AUTHORITY_PINS",providers.authorities);
 functionChange("preflight",[
  ["THREE_FRESH_NINE_OUTPUT_BAD_CELL_SOURCES_EXACT_CURRENT27_NO_REPLAY","TWO_FRESH_EVEN_ZERO_NAMESPACE_REPAIRS_EXACT_CURRENT27_NO_REPLAY"],
  ["Exact three-source distinct review map is still required","Exact two-source distinct repair review map is still required"],
  ["Exact three reviewed output-nine grammar and cell sources","Exact two reviewed even-zero namespace repair sources"],
  ["len(TARGETS) != 3 or len(TARGET_SPECS) != 3","len(TARGETS) != 2 or len(TARGET_SPECS) != 2"],
  ["Exactly the three peer-closed output-nine and cell sources are selected","Exactly the two peer-closed even-zero repair sources are selected"],
  ['CATALOG["audit_vector"] != [9, 2, 4]','CATALOG["audit_vector"] != [4, 3]'],
  ['CATALOG["imported_full_type_vector"] != [19, 3, 5]','CATALOG["imported_full_type_vector"] != [4, 3]'],
  ['CATALOG["imported_audit_vector"] != [9, 2, 4]','CATALOG["imported_audit_vector"] != [4, 3]'],
  ["Exact one-edge output-nine/cell dependency/type/audit vectors differ","Exact one-edge even-zero repair dependency/type/audit vectors differ"],
  ['"source_commit": HEAD, "targets": 3, "inline_audits": 15, "imported_audits": 15,','"source_commit": HEAD, "targets": 2, "inline_audits": 7, "imported_audits": 7,'],
  ['"imported_full_type_assertions": 27,','"imported_full_type_assertions": 7,']
 ]);
 functionChange("root_file_creation_authority",[["if len(ids) > 3 or","if len(ids) > 2 or"]]);
 functionChange("validate_legacy_copy_catalog",[
  ["P196_NINE_OUTPUT_BAD_CELL_EXACT_TWENTY_SEVEN_COPY_CATALOG_V1","P196_EVEN_ZERO_REPAIR_EXACT_TWENTY_SEVEN_COPY_CATALOG_V1"],
  ['PROVIDERS["required_union"] != 27 or PROVIDERS["unused_providers"] != 0','PROVIDERS["required_union"] != 18 or PROVIDERS["unused_providers"] != 9'],
  ['M["provider_policy"]["count"] != 27 or M["provider_policy"]["required_union"] != 27','M["provider_policy"]["count"] != 27 or M["provider_policy"]["required_union"] != 18'],
  ['union["count"] != 27 or union["required_union"] != 27 or union["unused_providers"] != 0','union["count"] != 27 or union["required_union"] != 18 or union["unused_providers"] != 9']
 ]);
 functionChange("hydrate_providers",[["P196_NINE_OUTPUT_BAD_CELL_TWENTY_SEVEN_COPY_CONTEXT_V1","P196_EVEN_ZERO_REPAIR_TWENTY_SEVEN_COPY_CONTEXT_V1"]]);
 functionChange("main",[["ORIGINAL_THREE_FRESH_NINE_OUTPUT_BAD_CELL_SOURCE_CHECK","ORIGINAL_TWO_FRESH_EVEN_ZERO_NAMESPACE_REPAIR_SOURCE_CHECK"]]);
 functionChange("preserve_initial_context",[["EXACT_NINE_OUTPUT_BAD_CELL_TWENTY_SEVEN_COPY_REFERENCE","EXACT_EVEN_ZERO_REPAIR_TWENTY_SEVEN_COPY_REFERENCE"]]);
 if(code.includes(oldSlug)||code.includes(oldAdmission))throw Error("stale operative namespace");
 let inverse=code;for(const e of [...edits].reverse()){if(inverse.slice(e.start,e.start+e.after.length)!==e.after)throw Error("inverse "+e.label);inverse=inverse.slice(0,e.start)+e.before+inverse.slice(e.start+e.after.length);}
 if(inverse!==basis)throw Error("inverse controller");
 const currentFunctions=parser.pythonFunctionSpans(code),oldFunctions=parser.pythonFunctionSpans(executed);
 const inherited=Object.keys(oldFunctions).filter(n=>currentFunctions[n]?.text===oldFunctions[n].text);
 const changed=Object.keys(oldFunctions).filter(n=>currentFunctions[n]?.text!==oldFunctions[n].text);
 const added=Object.keys(currentFunctions).filter(n=>!oldFunctions[n]);
 return {code,edits,excluded,specs,drivers,inherited_functions:inherited,changed_functions:changed,added_functions:added};
}