async function runObserver37FocusedCases(H,build,run){
 const fixture=build(H);
 const cases=[
  {name:"valid one original36 copied object",expected:true,change:f=>{}},
  {name:"missing added raw object",expected:false,change:f=>{delete f.raw[f.P.adopted_guard36.providers[0].retained_path];}},
  {name:"corrupt added raw object",expected:false,change:f=>{f.raw[f.P.adopted_guard36.providers[0].retained_path]+="CORRUPT";}},
  {name:"repinned qualified rejection",expected:false,change:f=>{const e=f.P.adopted_guard36.evidence[0].qualified_receipt,v=JSON.parse(f.raw[e.path]);v.status="REJECTED";f.raw[e.path]=JSON.stringify(v,null,2)+"\n";e.pin=H.textPin(f.raw[e.path]);f.catalog[e.path]=e.pin;}},
  {name:"actual inventory not fully emitted",expected:false,change:f=>{f.cloudInventory.adopted_guard36_saved_objects.objects[0].fully_emitted=false;}},
  {name:"repinned descriptor wrong original index",expected:false,change:f=>{const ap=f.P.adopted_guard36;ap.providers[0].original_index=1;const v=JSON.parse(f.raw[ap.descriptor_path]);v.providers=ap.providers;f.raw[ap.descriptor_path]=JSON.stringify(v,null,2)+"\n";ap.descriptor=H.textPin(f.raw[ap.descriptor_path]);f.catalog[ap.descriptor_path]=ap.descriptor;}}
 ];
 const rs=await Promise.allSettled(cases.map(async c=>{const f=JSON.parse(JSON.stringify(fixture));c.change(f);const result=await run(f);return{name:c.name,expected_accepted:c.expected,result,pass:result.accepted===c.expected};}));
 return rs.map((r,n)=>r.status==="fulfilled"?r.value:{name:cases[n].name,error:String(r.reason),pass:false});
}
