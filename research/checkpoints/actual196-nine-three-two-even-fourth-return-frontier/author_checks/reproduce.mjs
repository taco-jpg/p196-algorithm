export function reproduce(files) {
 const read=p=>{const x=files instanceof Map?files.get(p):files[p];if(typeof x!=="string")throw Error("Missing artifact "+p);return x;};
 const load=(p,imports={})=>{const m={exports:{}};new Function("module","exports","require",read(p))(m,m.exports,n=>{if(!(n in imports))throw Error("Unapproved import "+n);return imports[n];});return m.exports;};
 const hash=load("hash_runtime.cjs"),H=hash.H,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const manifest=JSON.parse(read("INPUTS.json")),artifacts=[],C=(id,ok)=>artifacts.push({id,ok:!!ok});
 const serialized=manifest.parts.map((p,i)=>{const s=read(p.path),j=JSON.parse(s);C("part-pin:"+p.path,eq(H(s),p.pin));C("part-order:"+p.path,j.index===i+1&&j.total===manifest.parts.length);return j.fragment;}).join("");
 C("assembled-input-pin",eq(H(serialized),manifest.assembled_inputs_pin));
 const inputs=JSON.parse(serialized);C("complete-input-count",inputs.length===manifest.ordinary_input_count);
 for(const p of manifest.programs)C("artifact-pin:"+p.path,eq(H(read(p.path)),p.pin));
 if(artifacts.some(x=>!x.ok))return{passed:artifacts.filter(x=>x.ok).length,failed:artifacts.filter(x=>!x.ok).length,artifacts,source:null};
 const iface=load("interface_runtime.cjs"),current=load("check_source.cjs",{"./hash_runtime.cjs":hash,"./interface_runtime.cjs":iface});
 const cfg=JSON.parse(read("AUTHOR_CONFIG.json")),evidence=JSON.parse(read("ACTUAL_GIT_EVIDENCE.json"));
 const source=current.checkSource(inputs,cfg,evidence),author=JSON.parse(read("AUTHOR_REPORT.json"));
 C("author-summary-counts",author.current_checks.passed===source.passed&&author.current_checks.failed===source.failed);
 C("author-source-only-status",author.status==="AUTHOR_SOURCE_ONLY_NATIVE_PENDING"&&author.native_acceptance===false&&author.independent_current_genuine==="PENDING");
 return{schema:"p196-nine-three-two-even-fourth-returned-author-reproduction-v1",passed:source.passed+artifacts.filter(x=>x.ok).length,failed:source.failed+artifacts.filter(x=>!x.ok).length,source,artifacts,ordinary_inputs:inputs.length,ordinary_bytes:inputs.reduce((n,x)=>n+x.bytes,0),operations:{lean:0,native:0,original:0,parser:0,archive:0,scalar_diagnostics:0,old_suites:0},qualification:"Current author structural/source/authority reproduction only; no Lean proof process or imported supplier review is executed."};
}
