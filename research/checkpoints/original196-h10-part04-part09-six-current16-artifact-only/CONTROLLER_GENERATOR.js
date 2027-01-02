function buildH10Current16Controller(I){
 let t=I.basis;const ops=[];
 const replace=(before,after,label)=>{if(before===after)return;const at=t.indexOf(before);if(at<0||t.indexOf(before,at+1)>=0)throw Error("nonunique "+label);ops.push({label,offset:at,before,after});t=t.slice(0,at)+after+t.slice(at+before.length);};
 const replaceAll=(before,after,label)=>{if(before===after)return;let at=t.indexOf(before),n=0;while(at>=0){ops.push({label:label+"["+n+++"]",offset:at,before,after});t=t.slice(0,at)+after+t.slice(at+before.length);at=t.indexOf(before,at+after.length);}};
 const block=(name)=>I.block(t,name);
 const edit=(name,fn)=>{const before=block(name),after=fn(before);replace(before,after,"function "+name);};
 const one=(s,a,b)=>{if(s.split(a).length!==2)throw Error("function replacement "+a.slice(0,80));return s.replace(a,b);};
 const jc=(n,v)=>{const at=t.indexOf(n+" = json.loads(r'''");if(at<0)throw Error(n);const end=t.indexOf("''')",at)+4;replace(t.slice(at,end),n+" = json.loads(r'''"+JSON.stringify(v,null,2)+"''')","JSON "+n);};
 const oldStem="original196-h10-prefix-three-current13-owner-repair01-artifact-only",stem=I.stem;
 replaceAll(oldStem,stem,"live namespace before historical insertion");
 replace('CLAIM_MARKER = "ORIGINAL196_H10_PREFIX_THREE_CURRENT13_OWNER_REPAIR01_ARTIFACT_ONLY_HOSTED_RESERVED"','CLAIM_MARKER = "'+I.claim+'"',"live claim");
 replaceAll("FFBA_ROOT_H10_PREFIX_THREE13_FIRST_ENTRY_ADMISSIONS_V1",I.admission,"dedicated admission");
 const sources=I.targets.map(t=>t.spec.source.git_blob);
 replace(t.match(/^TARGET_SOURCES = .+$/m)[0],"TARGET_SOURCES = ("+sources.map(s=>JSON.stringify(s)).join(", ")+",)","six fresh source identities");
 const oldExcluded=JSON.parse("["+t.match(/^EXCLUDED_PRIOR_SOURCES = \((.*)\)$/m)[1].replace(/,\s*$/,"")+"]");
 const excluded=[...new Set([...oldExcluded.filter(s=>!sources.includes(s)),...I.extraExcluded])];
 replace(t.match(/^EXCLUDED_PRIOR_SOURCES = .+$/m)[0],"EXCLUDED_PRIOR_SOURCES = ("+excluded.map(s=>JSON.stringify(s)).join(", ")+",)","consumed/copy/unselected exclusion scope");
 jc("TARGET_SPECS",I.targets.map(x=>x.spec));
 const list="[MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC, D434_PROVIDER_SPEC]";
 const full="[MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC, D434_PROVIDER_SPEC, PART01_PROVIDER_SPEC, PART02_PROVIDER_SPEC, PART03_PROVIDER_SPEC]";
 edit("validate_mod11_original_pass",s=>one(s,list,full));
 edit("validate_history_original_pass",s=>one(s,"[MOD11_PROVIDER_SPEC, p, D434_PROVIDER_SPEC]","[MOD11_PROVIDER_SPEC, p, D434_PROVIDER_SPEC, PART01_PROVIDER_SPEC, PART02_PROVIDER_SPEC, PART03_PROVIDER_SPEC]"));
 edit("validate_d434_original_pass",s=>{
  s=one(s,'PROVIDERS["count"] == 13','PROVIDERS["count"] == 16');
  s=one(s,list,full);
  return one(s,'PROVIDERS["topological_order"][:-1]','PROVIDERS["topological_order"][:12]');
 });
 const constants=[
  "H10_UTF8_CACHE = {}","PART01_COPY_VALIDATED = False","PART02_COPY_VALIDATED = False","PART03_COPY_VALIDATED = False",
  ...Object.entries(I.newConstants).map(([n,v])=>n+" = json.loads(r'''"+JSON.stringify(v,null,2)+"''')")
 ].join("\n\n")+"\n\n";
 replace("\nD434_COPY_VALIDATED = False\n","\nD434_COPY_VALIDATED = False\n\n"+constants,"literal historical and new copy constants");
 const helpers=I.historicalFunction+I.part01Function+I.newHelper;
 replace("def validate_legacy_copy_catalog():",helpers+"\ndef validate_legacy_copy_catalog():","three historical/copy functions plus new separate validators");
 edit("validate_legacy_copy_catalog",s=>{
  s=one(s,"ORIGINAL196_CANONICAL_TWELVE_PLUS_D434_COPY_CATALOG_V1","ORIGINAL196_CANONICAL_THIRTEEN_PLUS_H10_PART01_PART02_PART03_COPY_CATALOG_V1");
  s=one(s,'PROVIDERS["count"] != 13','PROVIDERS["count"] != 16');
  s=one(s,list,full);
  s=one(s,'[MOD11_PROVIDER_SPEC["module"], HISTORY_PROVIDER_SPEC["module"], D434_PROVIDER_SPEC["module"]]','[p["module"] for p in '+full+']');
  s=one(s,'PROVIDERS["required_union"] != 13','PROVIDERS["required_union"] != 16');
  s=one(s,"Only the literal canonical12 and accepted d434 provider may be copied","Only the literal first ten and six accepted compiled providers may be copied");
  s=one(s,"(MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC, D434_PROVIDER_SPEC)","(MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC, D434_PROVIDER_SPEC, PART01_PROVIDER_SPEC, PART02_PROVIDER_SPEC, PART03_PROVIDER_SPEC)");
  s=one(s,'    available.add(D434_PROVIDER_SPEC["module"])\n    return available','    available.add(D434_PROVIDER_SPEC["module"])\n    validate_part01_original_pass()\n    available.add(PART01_PROVIDER_SPEC["module"])\n    validate_part02_original_pass()\n    available.add(PART02_PROVIDER_SPEC["module"])\n    validate_part03_original_pass()\n    available.add(PART03_PROVIDER_SPEC["module"])\n    return available');
  return s;
 });
 edit("hydrate_providers",s=>{
  s=one(s,"(D434_PROVIDER_SPEC, validate_d434_original_pass))","(D434_PROVIDER_SPEC, validate_d434_original_pass),\n                                (PART01_PROVIDER_SPEC, validate_part01_original_pass),\n                                (PART02_PROVIDER_SPEC, validate_part02_original_pass),\n                                (PART03_PROVIDER_SPEC, validate_part03_original_pass))");
  s=one(s,"len(PROVIDER_PINS) != 13 or len(INITIAL_PROVIDER_MODULES) != 13","len(PROVIDER_PINS) != 16 or len(INITIAL_PROVIDER_MODULES) != 16");
  s=one(s,"Exact canonical12 plus accepted d434 providers are incomplete","Exact sixteen accepted copied providers are incomplete");
  s=one(s,"ORIGINAL196_CANONICAL_TWELVE_PLUS_D434_CONTEXT_V1","ORIGINAL196_H10_PART04_PART09_CURRENT16_CONTEXT_V1");
  s=one(s,'"owned_actual_PASS": 3','"owned_actual_PASS": 6');
  s=one(s,'"accepted_d434_authority": D434_COPY_POLICY_PIN,','"accepted_d434_authority": D434_COPY_POLICY_PIN, "accepted_Part01_authority": PART01_COPY_POLICY_PIN, "accepted_Part02_Part03_authority": H10_CURRENT14_COPY_POLICY_PIN,');
  return s;
 });
 edit("await_root_bindings",s=>one(s,"len(INITIAL_PROVIDER_MODULES) != 13","len(INITIAL_PROVIDER_MODULES) != 16"));
 edit("root_file_creation_authority",s=>one(s,"len(ids) > 3","len(ids) > 6"));
 edit("preflight",s=>{
  const pairs=[
   ["THREE_FRESH_H10_STRUCTURAL_PREFIXES_CANONICAL12_PLUS_D434_NO_REPLAY","SIX_FRESH_H10_PART04_PART09_CURRENT16_NO_REPLAY"],
   ["Exact three reviewed H10 structural-prefix source catalog","Exact six reviewed H10 Part04 to Part09 source catalog"],
   ["Exact canonical12 plus accepted d434 copied-provider catalog","Exact sixteen accepted copied-provider catalog"],
   ["len(TARGETS) != 3 or len(TARGET_SPECS) != 3","len(TARGETS) != 6 or len(TARGET_SPECS) != 6"],
   ["Exactly Part01, Part02 and Part03 are selected","Exactly Part04 through Part09 are selected"],
   ['CATALOG["audit_vector"] != [0, 0, 0]','CATALOG["audit_vector"] != [0, 0, 0, 0, 0, 0]'],
   ['CATALOG["imported_full_type_vector"] != [63, 42, 60]','CATALOG["imported_full_type_vector"] != [60, 60, 60, 60, 60, 29]'],
   ["Exact two-edge structural-prefix policy or zero audit vector differs","Exact five-edge structural-prefix policy or zero audit vector differs"],
   ['"targets": 3','"targets": 6'],['"imported_full_type_assertions": 165','"imported_full_type_assertions": 329'],
   ['"source_diagnostic_lines": 180','"source_diagnostic_lines": 360'],['"owned_PASS": 3','"owned_PASS": 6']
  ];
  for(const[a,b]of pairs)s=one(s,a,b);
  return s;
 });
 edit("main",s=>s.replace("EXACT_THIRTEEN_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION","EXACT_SIXTEEN_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION").replace("ORIGINAL_ONE_FRESH_H10_MEMORY_REPAIR_CHECK","ORIGINAL_SIX_FRESH_H10_PART04_PART09_CHECK"));
 let back=t;for(const op of [...ops].reverse()){if(back.slice(op.offset,op.offset+op.after.length)!==op.after)throw Error("inverse "+op.label);back=back.slice(0,op.offset)+op.before+back.slice(op.offset+op.after.length);}
 if(back!==I.basis)throw Error("whole inverse");
 return{controller:t,ops,excluded,sources};
}
