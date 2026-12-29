export function reproduce(files) {
 const read=path=>{const value=files instanceof Map?files.get(path):files[path];if(typeof value!=="string")throw Error("Missing artifact "+path);return value;};
 const load=(path,imports={})=>{const m={exports:{}};new Function("module","exports","require",read(path))(m,m.exports,n=>{if(!(n in imports))throw Error("Unapproved import "+n);return imports[n];});return m.exports;};
 const hash=load("hash_runtime.cjs"),H=hash.H;
 const manifest=JSON.parse(read("INPUTS.json"));
 const artifacts=[];const C=(id,ok)=>artifacts.push({id,ok:!!ok});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const chunks=manifest.parts.map((p,i)=>{
  const body=read(p.path);C("part-pin:"+p.path,eq(H(body),p.pin));
  const j=JSON.parse(body);C("part-order:"+p.path,j.index===i+1&&j.total===manifest.parts.length);
  return j.fragment;
 });
 const serialized=chunks.join("");
 C("assembled-input-pin",eq(H(serialized),manifest.assembled_inputs_pin));
 const inputs=JSON.parse(serialized);
 C("complete-input-count",inputs.length===manifest.ordinary_input_count);
 for(const p of manifest.programs)C("program-pin:"+p.path,eq(H(read(p.path)),p.pin));
 if(artifacts.some(x=>!x.ok))return{passed:artifacts.filter(x=>x.ok).length,failed:artifacts.filter(x=>!x.ok).length,artifacts,source:null,report:null};
 const iface=load("interface_runtime.cjs");
 const sourceModule=load("check_source.cjs",{"./hash_runtime.cjs":hash,"./interface_runtime.cjs":iface});
 const reportModule=load("check_report.cjs",{"./hash_runtime.cjs":hash,"./interface_runtime.cjs":iface});
 const cfg=JSON.parse(read("REVIEW_CONFIG.json")),report=JSON.parse(read("COMBINED_REVIEW.json"));
 const evidence=JSON.parse(read("ACTUAL_GIT_EVIDENCE.json"));
 const source=sourceModule.checkSource(inputs,cfg,evidence);
 const contract=reportModule.checkReport(report,inputs,cfg,source);
 return{schema:"p196-returned-independent-source-review-reproduction-v1",passed:source.passed+contract.passed+artifacts.filter(x=>x.ok).length,failed:source.failed+contract.failed+artifacts.filter(x=>!x.ok).length,source,report:contract,artifacts,ordinary_inputs:inputs.length,ordinary_bytes:inputs.reduce((n,x)=>n+x.bytes,0),operations:{lean:0,native:0,original:0,parser:0,archive:0,scalar_diagnostics:0,old_author_suites:0}};
}
