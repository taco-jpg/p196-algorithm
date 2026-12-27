(function verifyLeftNilRepair(input,G,R) {
 const checks=[],check=(label,ok,detail)=>{if(!ok)throw new Error(label);checks.push({check:label,result:"PASS",detail});};
 const {baseline,source,api,baseline_api,dependencies,original_map,supplier_bodies,diagnostic,metadata,patches}=input;
 check("exact failed source",R.eq(G.textPin(baseline),api.original_source),api.original_source);
 check("exact current source",R.eq(G.textPin(source),api.source),api.source);
 check("exact unchanged imports",R.eq(source.split("\n").filter(x=>x.startsWith("import ")),baseline.split("\n").filter(x=>x.startsWith("import "))),api.imports);
 check("exact unchanged options",R.eq(source.split("\n").filter(x=>x.startsWith("set_option ")),baseline.split("\n").filter(x=>x.startsWith("set_option "))),api.options);
 check("raw source preflight",!/\b(?:sorry|admit|axiom|native_decide|implemented_by)\b/.test(source),{unchanged_policy:true});
 check("complete declaration inventory",api.declarations.length===27&&R.eq(api.declarations.map(d=>d.name),baseline_api.declarations.map(d=>d.name)),{total:27,macros:6});
 let changed=0;
 for(const d of api.declarations){
   const b=baseline_api.declarations.find(x=>x.name===d.name);
   check("complete current definition "+d.name,source.slice(d.start_utf16,d.end_utf16).trim()===d.definition&&R.eq(G.textPin(d.definition),d.definition_pin),d.definition_pin);
   check("unchanged full header "+d.name,d.header===b.header&&R.eq(d.header_pin,b.header_pin),d.header_pin);
   if(d.definition!==b.definition){changed++;check("only nil body changed "+d.name,["low_append_cut","high_append_cut"].includes(d.name)&&d.definition.split("  | cons")[1]===b.definition.split("  | cons")[1],{name:d.name});}
   else check("unchanged complete declaration "+d.name,R.eq(d.definition_pin,b.definition_pin),d.definition_pin);
 }
 check("exactly two changed helpers",changed===2,{changed});
 check("five unchanged public endpoint declarations",api.public_endpoints.length===5&&api.public_endpoints.every(d=>d.definition===baseline_api.public_endpoints.find(x=>x.name===d.name).definition),{endpoints:api.public_endpoints.map(d=>d.qualified_name)});
 check("printed endpoints unchanged",R.eq(source.split("\n").filter(x=>x.startsWith("#print")),baseline.split("\n").filter(x=>x.startsWith("#print"))),{endpoints:api.printed_endpoints});
 for(const x of api.accepted_sources){
   const body=supplier_bodies[x.source.git_blob],record=dependencies.records[x.module];
   check("full accepted source "+x.module,typeof body==="string"&&R.eq(G.textPin(body),x.source)&&record.source_sha256===x.source.sha256&&R.eq(record,x.accepted_record),x.source);
 }
 for(const x of api.accepted_reference_spans){
   const body=supplier_bodies[x.source.git_blob];
   check("complete supplier definition "+x.module+"."+x.name,body.slice(x.start_utf16,x.end_utf16).trim()===x.definition&&R.eq(G.textPin(x.definition),x.definition_pin),x.definition_pin);
   check("complete supplier type "+x.module+"."+x.name,body.slice(x.start_utf16,x.type_end_utf16).trim()===x.header&&R.eq(G.textPin(x.header),x.header_pin),x.header_pin);
 }
 for(const [module,record] of Object.entries(dependencies.records))check("original full record "+module,R.eq(record,original_map[module]),{source_sha256:record.source_sha256,object_sha256:record.object_sha256});
 check("original100 count",Object.keys(dependencies.records).length===100,{count:100});
 const seen=new Set();function visit(m){if(!dependencies.records[m]){if(!["Std","Lean","Init","Lean.PrivateName"].includes(m))throw new Error("missing import "+m);return;}if(seen.has(m))return;seen.add(m);for(const i of dependencies.records[m].imports)visit(i);}for(const i of api.imports)visit(i);
 check("recursive closure exactly100",seen.size===100&&R.eq([...seen].sort(),Object.keys(dependencies.records).sort()),{count:seen.size});
 let f=baseline;for(const p of patches){check("forward region "+p.declaration,f.slice(p.new_start_utf16,p.new_start_utf16+p.old_text.length)===p.old_text,{offset:p.new_start_utf16});f=f.slice(0,p.new_start_utf16)+p.new_text+f.slice(p.new_start_utf16+p.old_text.length);}
 check("complete forward identity",f===source,{region_count:patches.length});
 let b=source;for(const p of [...patches].reverse()){check("reverse region "+p.declaration,b.slice(p.new_start_utf16,p.new_start_utf16+p.new_text.length)===p.new_text,{offset:p.new_start_utf16});b=b.slice(0,p.new_start_utf16)+p.old_text+b.slice(p.new_start_utf16+p.new_text.length);}
 check("complete reverse identity",b===baseline,{region_count:patches.length});
 check("complete diagnostic hash and length",G.textPin(diagnostic).bytes===metadata.displayed_bytes&&G.textPin(diagnostic).sha256===metadata.recorded_log_sha256,G.textPin(diagnostic));
 const errors=[...diagnostic.matchAll(/\.lean:(\d+):(\d+): error:/g)].map(m=>({line:Number(m[1]),column:Number(m[2])}));
 check("both observed error sites covered",R.eq(errors,[{line:167,column:11},{line:180,column:11}]),{errors});
 check("exact failed stage and source",metadata.exit_code===1&&metadata.wall_timeout===false&&metadata.stage==="strict-build-1"&&metadata.source_sha256===api.original_source.sha256,metadata);
 check("no additional Lean diagnostics",diagnostic.split("\n").filter(x=>/\.lean:\d+:\d+: (?:error|warning):/.test(x)).length===2,{diagnostic_count:2});
 return {schema:"e8-left-boundary-nil-base-repair02-static-checks-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",source:api.source,baseline:api.original_source,checks,check_count:checks.length};
})
