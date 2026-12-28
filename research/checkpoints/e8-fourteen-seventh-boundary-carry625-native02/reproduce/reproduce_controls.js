function reproduceQ14Native02(index,bodies,G){
 function text(p){const t=bodies[p.git_blob];if(typeof t!=="string")throw Error("Missing full ordinary body "+p.git_blob);const q=G.textPin(t);for(const k of ["git_blob","sha256","bytes"])if(p[k]!==undefined&&q[k]!==p[k])throw Error("Body identity "+p.git_blob+" "+k);return t;}
 const I={};for(const [key,r]of Object.entries(index.fields)){const t=text(r.pin);I[key]=r.kind==="json"?JSON.parse(t):t;}I.texts=Object.fromEntries(Object.entries(index.texts).map(([k,r])=>[k,text(r.pin)]));
 const out=eval("("+text(index.generator)+")")(I,G,eval("("+text(index.parser)+")"));const checks=[];
 for(const [k,p]of Object.entries(index.expected_outputs)){const actual=G.textPin(out[k]);checks.push({id:"generated_exact_bytes."+k,pass:out[k]===text(p),expected:p,actual});}
 return{schema:"p196.e8.q14-native02.generator-reproduction.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,execution:"PURE_JAVASCRIPT_METADATA_DERIVATION_NO_PYTHON_LEAN_OR_RUNTIME"};
}