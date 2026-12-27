function(input,H){
 const checks=[],ck=(name,ok,detail={})=>checks.push({name,ok:!!ok,...detail});
 const stable=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.entries(v).sort(([a],[b])=>a.localeCompare(b))):v);
 const eq=(a,b)=>stable(a)===stable(b);
 const {reader,inverse,contract,api,baselinePeer,known}=input;
 const s=reader.text,v=inverse.value,c=contract.value,a=api.value;let old=s;
 ck("reader pin",eq(H.pin(s),c.reader));ck("inverse pin",eq(H.pin(inverse.text),c.reader_inverse));
 ck("baseline source peer",eq(baselinePeer.value.source,v.baseline)&&baselinePeer.value.counts.failed===0);
 for(const o of [...v.operations].reverse()){const n=old.split(o.after).length-1;ck("reverse "+o.name,n===1,{old_pin:H.pin(o.before),new_pin:H.pin(o.after)});if(n!==1)throw Error(o.name);old=old.replace(o.after,o.before);}
 ck("whole baseline",eq(H.pin(old),v.baseline));let fresh=old;
 for(const o of v.operations){const n=fresh.split(o.before).length-1;ck("forward "+o.name,n===1);if(n!==1)throw Error(o.name);fresh=fresh.replace(o.before,o.after);}
 ck("whole current",fresh===s);ck("API whole source",a.complete_source===s&&eq(a.source,reader.pin));ck("API whole baseline",a.complete_baseline_source===old&&eq(a.baseline,v.baseline));
 for(const [label,text,section,count] of [["current",s,a.current,23],["baseline",old,a.baseline_api,21]]){
   ck(label+" complete API assembly",section.header+section.blocks.map(b=>b.full_source).join("")+section.entrypoint===text);
   ck(label+" exact top-level inventory",section.blocks.length===count);
   for(const b of section.blocks){
     ck(label+" full block "+b.name,text.slice(b.offset,b.offset+b.full_source.length)===b.full_source&&eq(H.pin(b.full_source),b.pin));
     for(const m of b.methods||[])ck(label+" full method "+b.name+"."+m.name,b.full_source.includes(m.full_source)&&eq(H.pin(m.full_source),m.pin));
   }
 }
 for(const o of v.unchanged_full_blocks){const now=a.current.blocks.find(b=>b.name===o.name),prior=a.baseline_api.blocks.find(b=>b.name===o.name);ck("unchanged inherited "+o.name,!!now&&!!prior&&now.full_source===prior.full_source&&eq(now.pin,o.pin));}
 const fields={TARGET:"target",LIMITS:"limits",BINDINGS:"bindings",EXPECTED_SELECTED:"selected_members",ORIGINAL_OBJECT_PATHS:"original_raw_member_headers_only",ALLOWED_ROOTS:"allowed_archive_roots"};
 for(const [name,key] of Object.entries(fields)){
   const begin=s.indexOf(name+" = ")+name.length+3,end=s.indexOf("\n"+(s[begin]==="{"?"}":"]"),begin)+2;
   ck("complete frozen constant "+name,eq(JSON.parse(s.slice(begin,end)),c[key])&&eq(a.constants[name],c[key]));
 }
 for(const [name,key] of Object.entries({REPOSITORY:"repository",BRANCH:"branch",WORKFLOW:"workflow",GATE:"owned_prefix"})){const m=s.match(new RegExp('^'+name+' = ("[^"\\n]*")$','m'));ck("fixed route "+name,!!m&&JSON.parse(m[1])===c[key]);}
 const map=new Map(known);
 for(const [n,p] of Object.entries(c.bindings)){const z=map.get(p.git_blob);ck("retained original "+n,!!z&&["git_blob","bytes","sha256"].every(k=>z[k]===p[k]),{pin:p,path:z?.path});}
 ck("13 selected member paths",c.selected_members.length===13&&new Set(c.selected_members).size===13);
 ck("2 raw members not selected",c.original_raw_member_headers_only.length===2&&c.original_raw_member_headers_only.every(x=>!c.selected_members.includes(x)));
 ck("no raw gzip expansion",!s.includes("gzip.decompress")&&!s.includes("gzip.GzipFile"));
 ck("no original log or ref endpoints",!s.includes('"/logs"')&&!s.includes('"/git/refs"'));
 ck("first original artifact only",c.maximum_current_archive_requests===1&&c.current_archive_transfer_ordinal===1&&c.prior_original_artifact_requests===0);
 ck("raw and installation remain pending",c.raw_object_gzip_decodes===0&&c.object_installations===0&&c.canonical_acceptance===false&&c.ledger_adoption===false);
 ck("fixed12 pending",c.required_synthetic_tests===12&&c.ready===false);
 ck("explicit time and memory",c.limits.address_space_bytes===2147483648&&c.limits.controller_wall_seconds===1080&&c.limits.outer_wall_minutes===20);
 return {schema:"p196.head13.artifact_reader.root_source_comparison.v1",status:checks.every(x=>x.ok)?"PASS_SOURCE_API_ONLY":"FAIL",reader:reader.pin,contract:contract.pin,complete_api:api.pin,inverse:inverse.pin,checks:checks.length,failed:checks.filter(x=>!x.ok),rows:checks,operations:{Python:0,fixture:0,original_endpoint:0,Lean:0,raw_decode:0,ref_changes:0}};
}