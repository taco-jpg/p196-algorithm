function reviewNative37OfflineBoundary(d,H) {
 const checks=[]; const ck=(name,value)=>checks.push({name,pass:!!value});
 const eq=(a,b)=>H.equal(a,b);
 const obj=k=>JSON.parse(d[k].raw);
 const keys=Object.keys(d); for(const k of keys)ck("whole bytes "+k,eq(H.textPin(d[k].raw),d[k].pin));
 const spec=obj("input"),iface=obj("interface"),oldSpec=obj("old_input"),inv=obj("repair_inverse");
 const fn=(s,n)=>{const a=s.indexOf("def "+n+"(");if(a<0)throw Error(n);const t=s.slice(a+1).search(/\n(?:def |if __name__)/);return s.slice(a,t<0?s.length:a+1+t).trimEnd();};
 const funcs=["require","sha","blobsha","check","save","imports_of","get_blob","select_path","validate_inputs"];
 ck("exact current evaluator source binding",eq(iface.source,d.source.pin));
 ck("exact current input binding",eq(iface.input,d.input.pin));
 ck("three cases and exact mode",spec.cases.length===3&&spec.mode==="EXACT_FUNCTION_OFFLINE_PINNED_DATA_ONLY");
 ck("exact catalog count",spec.documents.length===249&&spec.document_count===249);
 ck("unique catalog",new Set(spec.documents.map(x=>x.pin.git_blob)).size===249);
 ck("catalog byte sum",spec.documents.reduce((s,x)=>s+x.pin.bytes,0)===29251400&&spec.document_bytes===29251400);
 for(const row of spec.documents)ck("catalog shape "+row.pin.git_blob,/^[0-9a-f]{40}$/.test(row.pin.git_blob)&&/^[0-9a-f]{64}$/.test(row.pin.sha256)&&Number.isInteger(row.pin.bytes)&&row.pin.bytes>=0&&Array.isArray(row.roles)&&row.roles.length>0);
 const cat=new Map(spec.documents.map(x=>[x.pin.git_blob,x.pin]));
 for(const [i,k]of ["original","fixed","fresh"].entries()){
   const c=spec.cases[i],cp=d[k+"_controller"].pin,mp=d[k+"_manifest"].pin,m=obj(k+"_manifest");
   ck(k+" controller case exact",eq(c.controller,cp));ck(k+" manifest case exact",eq(c.manifest,mp));
   ck(k+" controller catalog",eq(cat.get(cp.git_blob),cp));ck(k+" manifest catalog",eq(cat.get(mp.git_blob),mp));
   ck(k+" exact manifest counts",eq(m.counts,c.expected_counts));
   ck(k+" counts unchanged",eq(c.expected_counts,{copied_providers:195,copied_object_bytes:105690600,new_sources:9,source_bytes:173535,drivers:9,driver_bytes:17402,public_types:28,ordered_audits:28}));
   ck(k+" current1130",c.expected_consumed_count===1130);
   const mm=/^MANIFEST_PIN=(.*)$/m.exec(d[k+"_controller"].raw);
   ck(k+" controller literal manifest",!!mm&&eq(JSON.parse(mm[1]),mp));
 }
 ck("exact old RuntimeError",eq(spec.cases[0].expected,{outcome:"RAISED",type:"RuntimeError",message:"Exact one completed valid current observation; genuine whole current-byte candidate partition"}));
 ck("minimal fixed return expected",eq(spec.cases[1].expected,{outcome:"RETURNED"}));
 ck("fresh return expected",eq(spec.cases[2].expected,{outcome:"RETURNED"}));
 for(const n of funcs){
   ck("minimal exact function "+n,fn(d.original_controller.raw,n)===fn(d.fixed_controller.raw,n));
   if(n!=="validate_inputs")ck("fresh exact helper "+n,fn(d.original_controller.raw,n)===fn(d.fresh_controller.raw,n));
 }
 const rule=spec.relations.find(r=>r.kind==="EXACT_FUNCTION_BODY_WITH_BOUNDED_ROUTING_AND_HISTORY");
 ck("exact route replacements",eq(rule.routing,[{before:"native36",after:"native37"},{before:"NATIVE36",after:"NATIVE37"}]));
 ck("exact history pin",eq(rule.history_block,d.history_block.pin));
 ck("history catalog",eq(cat.get(rule.history_block.git_blob),rule.history_block));
 let rebuilt=fn(d.original_controller.raw,"validate_inputs").replace(/native36(?![0-9])/g,"native37").replace(/NATIVE36(?![0-9])/g,"NATIVE37");
 ck("one insertion anchor",rebuilt.split(rule.anchor).length===2);
 rebuilt=rebuilt.replace(rule.anchor,d.history_block.raw+rule.anchor);
 ck("fresh exact complete validation reconstruction",rebuilt===fn(d.fresh_controller.raw,"validate_inputs"));
 const paths=(a,b,p=[])=>{if(typeof a!==typeof b||a===null||b===null)return eq(a,b)?[]:[p];if(Array.isArray(a)||Array.isArray(b)){if(!Array.isArray(a)||!Array.isArray(b)||a.length!==b.length)return[p];return a.flatMap((x,i)=>paths(x,b[i],p.concat(i)));}if(typeof a==="object"){if(!eq(Object.keys(a).sort(),Object.keys(b).sort()))return[p];return Object.keys(a).flatMap(k=>paths(a[k],b[k],p.concat(k)));}return a===b?[]:[p];};
 const changed=paths(obj("original_manifest"),obj("fixed_manifest"));
 ck("only observer source three identity fields",eq(changed.map(x=>x.join(".")).sort(),["baseline.native34_observer.bytes","baseline.native34_observer.git_blob","baseline.native34_observer.sha256"]));
 const correct={git_blob:"757c039a5c77f2fa96421f462982375c402f8d4f",bytes:29366,sha256:"7bbb7d014ed2b970976d8b77ab891b354cc349f1b815de64b18e769bd5d2bd94"};
 ck("minimal observer SOURCE",eq(obj("fixed_manifest").baseline.native34_observer,correct));
 ck("fresh observer SOURCE",eq(obj("fresh_manifest").baseline.native34_observer,correct));
 for(const k of ["build_order","public_type_audits_by_module","counts","limits","runtime","current_consumption","current_parent_qualification"]){
   ck("minimal frozen "+k,eq(obj("original_manifest")[k],obj("fixed_manifest")[k]));
   ck("fresh frozen "+k,eq(obj("original_manifest")[k],obj("fresh_manifest")[k]));
 }
 for(const r of inv.subjects){
   ck("inverse before "+r.name,eq(H.textPin(r.before_utf8),r.before));
   ck("inverse after "+r.name,eq(H.textPin(r.after_utf8),r.after));
   let f=r.before_utf8;for(const e of r.edits){ck("one original region "+r.name,f.split(e.before).length-1===e.count);f=f.replace(e.before,e.after);}
   ck("whole forward inverse "+r.name,f===r.after_utf8);
   let b=r.after_utf8;for(const e of [...r.edits].reverse())b=b.replace(e.after,e.before);
   ck("whole reverse inverse "+r.name,b===r.before_utf8);
 }
 const old=d.old_source.raw,now=d.source.raw;let a=0;while(a<old.length&&a<now.length&&old[a]===now[a])a++;let z=0;while(z<old.length-a&&z<now.length-a&&old[old.length-1-z]===now[now.length-1-z])z++;
 ck("evaluator successor one insertion",old.slice(a,old.length-z)===""&&now.length-old.length===1041);
 ck("unchanged selected-case executor",fn(old,"execute_case")===fn(now,"execute_case"));
 ck("unchanged AST call boundary",fn(old,"check_function_calls")===fn(now,"check_function_calls"));
 ck("unchanged literal metadata boundary",fn(old,"literal_metadata")===fn(now,"literal_metadata"));
 ck("all prior catalog identities preserved",oldSpec.documents.every(r=>eq(cat.get(r.pin.git_blob),r.pin)));
 ck("no automatic retry",spec.automatic_retry===false);
 ck("one planned helper with three validations",spec.expected_actual_helper_invocations===1&&spec.expected_extracted_validation_calls===3);
 const tokens=[
 ["exact AST selected nodes","module = ast.Module(body=[selected[name] for name in FUNCTIONS], type_ignores=[])"],
 ["no controller main installed","all(name not in env for name in FORBIDDEN_ENTRIES)"],
 ["recorded requires retain original","return original_require(value, message)"],
 ["catalog identity before get_blob","return original_get_blob(pin)"],
 ["network adapter always raises",'raise RuntimeError("OFFLINE_ONLY_IMMUTABLE_BLOB_CACHE_MISS")'],
 ["whole catalog before cases",'raw = pinned(path.read_bytes(), pin, "document " + key)'],
 ["all require sites visited",'if site["evaluations"] == 0'],
 ["old final state absent",'env["CURRENT_MANIFEST"] is not None or returned is not None or artifacts'],
 ["only data output artifacts",'path.name in ("MANIFEST.json", "INPUTS_VERIFIED.json")'],
 ["all case failures retained",'findings.append({"case": row["name"]'],
 ["relation failures retained",'findings.append({"relation": row["rule"]'],
 ["nonzero exit on finding",'return 0 if not findings else 1']
 ];
 for(const[n,t]of tokens)ck(n,now.includes(t));
 return {schema:"P196_NATIVE37_OFFLINE_BOUNDARY_DISTINCT_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"STATIC_BOUNDARY_CLEAR_ACTUAL_EVALUATION_PENDING":"STATIC_FINDINGS",comparisons:checks.length,checks,findings:checks.filter(x=>!x.pass),scope:{actual_python_invocations:0,actual_validation_invocations:0,whole_catalog_payloads_independently_read:false,controller_execution:0,source_type_provider_entry:0,original_endpoint_calls:0}};
}