function checkGrowthOwnerCorrection(i,H){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});const eq=(a,b)=>H.canonical(a)===H.canonical(b),id=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const a=i.api,t=i.types,old=i.old_api,ot=i.old_types;
 for(const [k,w] of Object.entries(i.files))ck(k+" immutable bytes",eq(H.textPin(w.raw),id(w.pin)));
 ck("source/driver unchanged",eq(a.subject,old.subject)&&a.subject.full_source===i.source.raw&&a.complete_public_type_driver.full_source===i.driver.raw);
 ck("current type source/driver",eq(id(t.source),id(i.source.pin))&&eq(id(t.driver),id(i.driver.pin)));
 ck("current table has thirteen complete types",t.types.length===13&&t.public_type_count===13);
 let changedPairs=0;const expected=JSON.parse(JSON.stringify(ot));expected.source=t.source;
 for(let j=0;j<t.types.length;j++){const r=t.types[j],p=ot.types[j],d=a.own_declarations.find(d=>d.qualified_name===r.name);
  ck(r.name+" current extent",r.source_start_utf16===d.source_start_utf16&&r.source_end_utf16===d.source_end_utf16);
  ck(r.name+" literal header/type/example",r.full_header===p.full_header&&r.full_type===p.full_type&&r.imported_example===p.imported_example);
  ck(r.name+" exact driver example",i.driver.raw.slice(r.driver_start_utf16,r.driver_end_utf16)===r.imported_example);
  if(r.source_start_utf16!==p.source_start_utf16||r.source_end_utf16!==p.source_end_utf16)changedPairs++;
  expected.types[j].source_start_utf16=d.source_start_utf16;expected.types[j].source_end_utf16=d.source_end_utf16;
 }
 ck("exact eleven shifted extent pairs",changedPairs===11);ck("table only owner/offset changes",eq(expected,t));
 ck("API current table reference",eq(id(a.full_type_packet),id(i.files.types.pin)));
 ck("API driver semantic rows retained",a.complete_public_type_driver.types.every((r,j)=>r.full_header===t.types[j].full_header&&r.full_type===t.types[j].full_type&&r.imported_example===t.types[j].imported_example));
 ck("embedded driver section is historical literal",eq(a.complete_public_type_driver,old.complete_public_type_driver));
 const want=JSON.parse(JSON.stringify(old));want.full_type_packet=a.full_type_packet;want.historical_full_type_packet=a.historical_full_type_packet;want.metadata_correction=a.metadata_correction;
 ck("API only owner/offset metadata amendments",eq(want,a));
 ck("historical table remains linked",eq(id(a.historical_full_type_packet),id(i.old_types_file.pin)));
 ck("historical API remains linked in correction",eq(id(i.correction.historical_API),id(i.old_api_file.pin)));
 ck("correction pins exact",eq(id(i.correction.current_type_table),id(i.files.types.pin))&&eq(id(a.metadata_correction),id(i.files.correction.pin)));
 ck("author forty metadata joins",i.correction.comparisons===40&&Array.isArray(i.correction.findings)&&i.correction.findings.length===0);
 ck("full twelve placement set",i.readback.length===12&&new Set(i.readback.map(r=>r.path)).size===12);
 for(const r of i.readback){ck(r.path+" read back",!!r.pin&&!r.error);ck(r.path+" exact identity",!!r.pin&&eq(id(r.pin),id(r.expected)));}
 ck("current handoff exact API/source/driver",eq(id(i.handoff.api),id(i.files.api.pin))&&eq(id(i.handoff.source),id(i.source.pin))&&eq(id(i.handoff.driver),id(i.driver.pin)));
 ck("all prior positive static checks retained",i.core.findings.length===0&&i.core.comparisons===150&&i.initial.comparisons===395&&i.initial.findings.length===12);
 return {schema:"P196_GROWTH_CURRENT_OWNER_OFFSET_CORRECTION_PEER_V1",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,scope:"Only current owner/offset bindings and final publication join; previous exact proof/inverse/header/driver/provider checks retained.",execution:{source:0,driver:0,provider:0,native:0,endpoint:0,ref:0}};
}