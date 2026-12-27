function prefixClockIndependentStatic(B, initial, core) {
  const H=eval(load("peer4_HSource")), G=eval(load("peer4_GSource"));
  const checks=[]; const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
  const ck=(id,ok,detail={})=>{checks.push({id,pass:!!ok,...detail});};
  const get=s=>{if(!B[s])throw Error("Missing ordinary text "+s);return B[s];};
  const json=s=>get(s).value??JSON.parse(get(s).text);
  const pins=(id,t,p)=>{const q=G.textPin(t); for(const k of ["git_blob","sha256","bytes"])ck(id+"."+k,q[k]===p[k],{actual:q[k],expected:p[k]});};
  const manifest=initial.manifest.value;
  ck("manifest.count",manifest.payloads.length===67);
  ck("manifest.bytes",manifest.payloads.reduce((a,p)=>a+p.bytes,0)===10320415);
  ck("manifest.unique",new Set(manifest.payloads.map(p=>p.git_blob)).size===67);
  for(const p of manifest.payloads)pins("full."+p.path,get(p.git_blob).text,p);
  function inverseText(id, spec, old, cur) {
    pins(id+".old",old,spec.old_pin);pins(id+".current",cur,spec.new_pin);
    let forward="",reverse="",oa=0,na=0;
    for(let i=0;i<spec.regions.length;i++){
      const r=spec.regions[i], n=id+".region."+i;
      ck(n+".order",r.old_start_utf16>=oa&&r.new_start_utf16>=na);
      ck(n+".old_slice",old.slice(r.old_start_utf16,r.old_end_utf16)===r.old_text);
      ck(n+".new_slice",cur.slice(r.new_start_utf16,r.new_end_utf16)===r.new_text);
      ck(n+".gap",old.slice(oa,r.old_start_utf16)===cur.slice(na,r.new_start_utf16));
      forward+=old.slice(oa,r.old_start_utf16)+r.new_text;
      reverse+=cur.slice(na,r.new_start_utf16)+r.old_text;
      oa=r.old_end_utf16;na=r.new_end_utf16;
    }
    forward+=old.slice(oa);reverse+=cur.slice(na);
    ck(id+".count",spec.regions.length===spec.region_count);
    ck(id+".tail",old.slice(oa)===cur.slice(na));
    ck(id+".forward",forward===cur);ck(id+".reverse",reverse===old);
  }
  const inv=core.inverse.value;
  inverseText("driver",inv.driver,get("916065fb77a07bd404bf1322633cb82c66add68a").text,core.driver.text);
  inverseText("workflow",inv.workflow,get("8e902bffe53f99211513e2f64521bfb46928a8c5").text,core.workflow.text);
  const jsons={
    outer:["e382c7da29dea5824ec7bcfb521b6e2b890f74a7","1943aa84f75e56a7fc04622355feb40310384c3f",9],
    static_inputs:["184b419ef316fbd4964b486b5c6e6f2c69f31fd8","6398a49f76ec8e724edc8b75a05a223b7017f058",5],
    source_descriptor:["7079d1836b296ef6e8d5ef30603411897bfecd94","fe928a05465433910eedb1ccea05c4ff74485123",13],
    proof_plan:["a26ade9303b061285f3056e361ecfa2ec5ea2a2d","fdad7e86e34e109d108a13e3bdb67ccc172e0645",15]
  };
  for(const [n,[a,b,count]] of Object.entries(jsons)){
    const old=json(a),cur=json(b),s=inv.json[n],f=JSON.parse(JSON.stringify(old)),r=JSON.parse(JSON.stringify(cur));
    ck("json."+n+".count",s.roots.length===count&&s.root_count===count);
    ck("json."+n+".unique",new Set(s.roots.map(x=>x.key)).size===count);
    for(const x of s.roots){
      ck("json."+n+"."+x.key+".old_presence",Object.hasOwn(old,x.key)===x.old_present);
      ck("json."+n+"."+x.key+".new_presence",Object.hasOwn(cur,x.key)===x.new_present);
      if(x.old_present)ck("json."+n+"."+x.key+".old_value",same(old[x.key],x.old_value));
      if(x.new_present)ck("json."+n+"."+x.key+".new_value",same(cur[x.key],x.new_value));
      if(x.new_present)f[x.key]=x.new_value;else delete f[x.key];
      if(x.old_present)r[x.key]=x.old_value;else delete r[x.key];
    }
    ck("json."+n+".forward",same(f,cur));ck("json."+n+".reverse",same(r,old));
  }
  function funcs(t){
    const starts=[...t.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\([^\n]*\):\n/gm)];
    return starts.map((m,i)=>({name:m[1],signature:m[0].trimEnd(),body:t.slice(m.index,i+1<starts.length?starts[i+1].index:t.length)}));
  }
  const oldf=funcs(get("916065fb77a07bd404bf1322633cb82c66add68a").text),curf=funcs(core.driver.text),donor=funcs(get("fb3092779085a88ce7ef7daa520fd5418bd61e69").text);
  ck("functions.count42",oldf.length===42&&curf.length===42);
  ck("functions.names",same(oldf.map(x=>x.name),curf.map(x=>x.name)));
  let unchanged=0,donorcount=0;
  for(const f of core.api.value.functions){
    const a=oldf.find(x=>x.name===f.name),b=curf.find(x=>x.name===f.name);
    ck("function."+f.name+".exists",!!a&&!!b);if(!a||!b)continue;
    const bodyA=f.name==="main"?f.complete_old_body:a.body, bodyB=f.name==="main"?f.complete_current_body:b.body;
    if(f.name==="main"){
      ck("function.main.old_exact_prefix",a.body.startsWith(bodyA));
      ck("function.main.new_exact_prefix",b.body.startsWith(bodyB));
      ck("function.main.remaining_suffix_exact",a.body.slice(bodyA.length)===b.body.slice(bodyB.length));
    }
    ck("function."+f.name+".signature",a.signature===b.signature);
    ck("function."+f.name+".old_api",bodyA===f.complete_old_body);
    ck("function."+f.name+".new_api",bodyB===f.complete_current_body);
    pins("function."+f.name+".old",bodyA,f.old);pins("function."+f.name+".new",bodyB,f.current);
    const equal=bodyA===bodyB;if(equal)unchanged++;
    ck("function."+f.name+".unchanged_flag",equal===f.whole_unchanged);
    if(f.exact_executed_crop_donor){
      donorcount++;const d=donor.find(x=>x.name===f.name);
      ck("function."+f.name+".donor_exists",!!d);
      ck("function."+f.name+".donor_full",d?.body===bodyB);
      ck("function."+f.name+".donor_api",bodyB===f.exact_executed_crop_donor.complete_body);
    }
  }
  ck("functions.unchanged31",unchanged===31);ck("functions.donor4",donorcount===4);
  return {schema:"e8-prefix-clock-independent-static-checks-v1",checks,counts:{total:checks.length,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length},failures:checks.filter(x=>!x.pass)};
}
