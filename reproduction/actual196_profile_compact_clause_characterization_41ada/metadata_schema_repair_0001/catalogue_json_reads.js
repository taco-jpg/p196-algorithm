function catalogueFamilyJsonReads(source, raw, normalized, selectedFiles) {
 const J=Object.fromEntries(Object.entries(raw).map(([k,v])=>[k,JSON.parse(v)]));
 const selected=Object.fromEntries(J.custody.files.filter(e=>e.path.startsWith("original_stdout/")&&e.path.split("/").length===2).map(e=>[e.path.split("/")[1].split(".")[0],e]));
 const reports=["bridge","reachable","anchored","inactive","native","profile","reverse","rc"].map(k=>J[k]);
 const parents=["characterization","compact"].map(k=>normalized[k]),contracts=Object.values(J.contracts.groups);
 const single={bridge:J.bridge,reachable:J.reachable,anchored:J.anchored,inactive:J.inactive,recovery:J.recovery,native:J.native,profile:J.profile,reverse:J.reverse,extra:J.extra,rc:J.rc,contracts:J.contracts,inventory:J.inventory,spec:J.endpoint,cr:J.compile,derivation:J.wrapper_derivation,original_report:J.report,original_readback:J.readback,original_decode:J.decode,compiled_review:J.compiled_review,scope_review:J.scope_review,original_inputs:J.inputs,accepted_manifest:J.reverse_manifest,preserved:J.custody,selected};
 const rows=[],failures=[],excluded=[];
 const originalEnd=source.indexOf("    need(inverse == old,"), actualAfterLine=source.slice(0,originalEnd).split("\n").length;
 const lineDelta=actualAfterLine-422;
 function objects(variable,actualLine,field){
   const n=actualLine>=actualAfterLine?actualLine-lineDelta:actualLine;
   if(single[variable])return [single[variable]];
   if(variable==="original")return n<110?[J.characterization_primary,J.compact_primary]:n<117?[J.characterization_primary]:[J.compact_primary];
   if(variable==="acceptance")return n<117?[J.characterization_review]:[J.compact_review];
   if(variable==="contract")return contracts;
   if(variable==="primary")return parents;
   if(variable==="report")return n<200?reports:parents;
   if(variable==="dependency_report")return parents;
   if(variable==="row"){
     if(n<140)return n<117?[J.characterization_primary.modules[0]]:[J.compact_primary.modules[0]];
     if(n<214)return [...J.reachable.modules,...J.anchored.modules,...J.bridge.modules,...J.inactive.modules];
     if(n<241)return J.native.modules;
     if(n<400)return J.inventory.modules;
     if(n>=520&&n<=524)return J.reverse_manifest.files;
   }
   if(variable==="record"){
     if(n>=267&&n<=279)return [...J.profile.modules,...J.reverse.modules,...J.rc.modules];
     if(n>=323&&n<=334)return parents.map(p=>p.modules[0]);
     if(n>=355&&n<=360)return [J.compile];
     if(n>=551&&n<=560)return field==="sha256"||field==="bytes"?J.stdout_inventory.records.filter(r=>r.status==="EXACT_RAW_BYTES"):J.stdout_inventory.records;
   }
   if(variable==="entry"){
     if(n<235)return J.recovery.protected_files;
     if(n<264)return J.extra.protected_files;
     if(n>=534&&n<=545)return J.custody.files;
     if(n>=585&&n<=594)return [...J.scope_manifest.files,...J.phase_manifest.files];
   }
   if(variable==="edit")return J.wrapper_derivation.operations;
   if(variable==="r"){
     if(n===373)return J.inventory.modules;
     if(n===487)return J.inputs.protected_files;
     if(n===548)return J.stdout_inventory.records;
   }
   if(variable==="original_manifest")return [J.scope_manifest,J.phase_manifest];
   if(variable==="pin")return Object.values(selectedFiles);
   return null;
 }
 const localNames=new Set(["allowed","inherited","restored","identity","additional","common_pairs","accepted_targets","closure","graph","original_map","files","matches","parts"]);
 const pattern=/\b([A-Za-z_][A-Za-z0-9_]*)((?:\[(?:'[^']*'|[0-9]+)\])+)/g;
 for(const m of source.matchAll(pattern)){
   const line=source.slice(0,m.index).split("\n").length;
   const chain=[...m[2].matchAll(/\[(?:'([^']*)'|([0-9]+))\]/g)].map(x=>x[1]!==undefined?x[1]:Number(x[2]));
   const tail=source.slice(m.index+m[0].length), assignment=/^\s*=(?!=)/.test(tail);
   if(assignment){excluded.push({line,access:m[0],reason:"LOCAL_OUTPUT_ASSIGNMENT"});continue;}
   if(localNames.has(m[1])){excluded.push({line,access:m[0],reason:"DERIVED_LOCAL_MAP_VALIDATED_BY_COMPLETE_MAP_CHECKS"});continue;}
   const fixtures=objects(m[1],line,chain[0]);
   if(!fixtures){failures.push("Unmapped source read "+line+":"+m[0]);rows.push({line,access:m[0],covered:false});continue;}
   let count=0,types=new Set(),ok=true;
   for(const fixture of fixtures){
     let value=fixture;
     for(const key of chain){if(value===null||typeof value!=="object"||!Object.hasOwn(value,key)){ok=false;break;}value=value[key];}
     count++;types.add(Array.isArray(value)?"array":value===null?"null":typeof value);
   }
   rows.push({line,access:m[0],fixture_count:count,observed_types:[...types].sort(),covered:ok});
   if(!ok)failures.push("Missing raw JSON field "+line+":"+m[0]);
 }
 const optional=[];
 for(const m of source.matchAll(/\b([A-Za-z_][A-Za-z0-9_]*)\.get\('([^']+)'/g)){
   const line=source.slice(0,m.index).split("\n").length;
   if(localNames.has(m[1])){excluded.push({line,access:m[0],reason:"DERIVED_LOCAL_MAP_OPTIONAL_LOOKUP_VALIDATED"});continue;}
   const fixtures=objects(m[1],line,m[2]);
   if(!fixtures){failures.push("Unmapped optional read "+line+":"+m[0]);continue;}
   optional.push({line,access:m[0],fixture_count:fixtures.length,present:fixtures.filter(x=>Object.hasOwn(x,m[2])).length,default_permitted:true});
 }
 return {schema:"p196-family-freezer-literal-json-field-coverage-v1",status:failures.length?"FAIL_FIELD_COVERAGE":"PASS_ALL_LITERAL_JSON_READS_COVERED",source_line_count:source.split("\n").length,literal_reads:rows.length,optional_reads:optional.length,fixture_accesses:rows.reduce((n,x)=>n+(x.fixture_count||0),0),results:rows,optional,excluded_local_reads:excluded,failures,subject_program_calls:0,AST_calls:0,proof_calls:0};
}
