function reviewDelta(I,H){
 const C=[],ok=(name,p)=>C.push({name,pass:!!p}),pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const v=I.inverse,s=I.current,o=v.before.text,P=I.plan;
 ok("Exactly9 sequential UTF16 regions",v.regions.length===9&&v.coordinate_system==="zero_based_UTF16_code_units_sequential_intermediate_text");
 ok("Old exact body",H.equal(H.textPin(o),pin(v.before.pin))&&v.before.pin.git_blob==="b130e0def44ca105a4ab2aca413cb0003df2d0f0");
 ok("New exact body",H.equal(H.textPin(s),pin(v.after.pin))&&v.after.pin.git_blob==="191e4a1449c4f8d64af39aff3aa2f623e25c57a5"&&s===v.after.text);
 let f=o;v.regions.forEach((r,i)=>{ok("Forward region "+i,f.slice(r.start,r.start+r.delete.length)===r.delete);f=f.slice(0,r.start)+r.insert+f.slice(r.start+r.delete.length);});ok("Full forward",f===s);
 let b=s;v.regions.slice().reverse().forEach((r,i)=>{ok("Reverse region "+(8-i),b.slice(r.start,r.start+r.insert.length)===r.insert);b=b.slice(0,r.start)+r.delete+b.slice(r.start+r.insert.length);});ok("Full reverse",b===o);
 const sec=(t,a,z)=>t.slice(t.indexOf(a),t.indexOf(z,t.indexOf(a))).trim();
 ok("Hash/UTF8 helpers literal",o.slice(0,o.indexOf("async function observeOriginalGuard19"))===s.slice(0,s.indexOf("async function observeOriginalGuard19")));
 ok("Byte reader literal",sec(o," async function bytes("," async function json(")===sec(s," async function bytes("," async function json("));
 ok("JSON reader literal",sec(o," async function json("," async function stream(")===sec(s," async function json("," async function stream("));
 ok("Stream/axiom readers literal",sec(o," async function stream("," const act=await json(")===sec(s," async function stream("," let recoveryRows=null;"));
 ok("All dispositions/source/type/new-object/batch/cache logic literal",o.slice(o.indexOf(' const failure=await json("CONTROLLER_FAILURE.json"'))===s.slice(s.indexOf(' const failure=await json("CONTROLLER_FAILURE.json"')));
 ok("Plan exact",H.equal(H.textPin(I.planRaw),{git_blob:"41fb5ca9f87e7b387ef41319646a26b565e041ae",bytes:165824,sha256:"d18f39ec073024be14037853cfe8ab74962fe14f855c8b8e05a2e30715ca83f2"}));
 ok("58 prior objects/21 external/no new full-type credit",P.providers.length===58&&P.counts.external_original_objects===21&&P.counts.external_new_full_public_type_credit===0);
 const paths=P.providers.map(p=>p.transport.retained_path);
 ok("Unique omitted paths",new Set(paths).size===58&&paths.every(p=>p.startsWith("prior_object_carriers/"))&&!paths.includes("prior_object_carriers/CARRIER_CATALOG.json"));
 for(const p of P.providers){
  ok("Pinned payload "+p.module,/^[0-9a-f]{40}$/.test(p.transport.payload.git_blob)&&/^[0-9a-f]{64}$/.test(p.transport.payload.sha256)&&Number.isSafeInteger(p.transport.payload.bytes)&&p.transport.payload.bytes>0);
  ok("Restoration receipt is outside omission "+p.module,typeof p.restore_receipt_path==="string"&&!p.restore_receipt_path.startsWith("prior_object_carriers/"));
 }
 const cat={schema:"P196_GUARD19_RETAINED_ORIGINAL_OBJECT_CARRIERS_V1",descriptor:P.guard18_snapshot,rows:P.providers.map(p=>p.transport)};
 const sorted=x=>Array.isArray(x)?x.map(sorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x;
 const raw=JSON.stringify(sorted(cat),null,2)+"\n";
 ok("Catalogue exact Python-compatible serialization",Array.from(raw).every(c=>c.charCodeAt(0)<128)&&H.equal(H.textPin(raw),{git_blob:"2f8c686c047d4dbb425657eab279b779cb1c8532",bytes:39763,sha256:"35bcc20c0dafd43cc96145c77258157bbcab54453843b50b044068ce0ecc2afc"}));
 ok("Frozen save uses indent2/sort_keys",I.controller.includes('json.dump(obj,f,indent=2,sort_keys=True);f.write("\\n")'));
 ok("Frozen catalogue same data",I.controller.includes('"descriptor":m["guard18_snapshot"],"rows":[r["transport"] for r in rows]'));
 for(const [name,needle] of I.guards)ok(name,s.includes(needle));
 for(const p of I.recoveryPins)ok("Exact reviewed recovery "+p.git_blob,s.includes(p.git_blob)&&s.includes(p.sha256)&&s.includes("bytes:"+p.bytes));
 ok("Whole stream bound includes report before emission",I.recoveryScript.includes("assert packed_total + report_packed <= 4 * 1024 * 1024")&&I.recoveryScript.indexOf("assert packed_total + report_packed")<I.recoveryScript.indexOf("for path, raw in selected:\n    emit"));
 ok("Explicit Root provenance trust",I.schema.x_trust_boundary.includes("does not reacquire or independently establish external provenance"));
 ok("Explicit Uint8Array reader",I.schema.x_local_reader_contract.signature.includes("Uint8Array"));
 return{schema:"P196_GUARD19_CUSTODY_DELTA_DISTINCT_CHECKS_V1",comparisons:C.length,checks:C,findings:C.filter(r=>!r.pass),execution:{observer:0,original_evidence_reads:0,source_provider_controller_or_audit:0,endpoint_requests:0,refs:0}};
}