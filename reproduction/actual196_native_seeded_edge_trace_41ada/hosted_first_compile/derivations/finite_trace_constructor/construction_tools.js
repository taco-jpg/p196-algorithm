function finiteTraceConstructionTools(S,H) {
 const clone=v=>JSON.parse(JSON.stringify(v));
 const encode=v=>JSON.stringify(v,null,2)+"\n";
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function need(ok,name){S.checks.push({index:S.checks.length+1,name,status:ok?"PASS":"FAIL"});if(!ok){S.failure={name,stage:S.stage};throw Error(name);}}
 function put(path,body){if(typeof body!=="string")throw Error("Source-only UTF8 body required");const d={path,mode:"100644",...H.pin(body)};S.mapping[path]=d;S.bodies[d.git_blob]=body;S.generated_paths[path]=d.git_blob;return d;}
 const putj=(path,obj)=>put(path,encode(obj));
 function alias(path,d){S.mapping[path]={path,mode:"100644",bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob};return S.mapping[path];}
 function historical(path){if(S.donor_mapping[path])alias("history/accepted_native_finite_label_operations/"+path,S.donor_mapping[path]);}
 function transformed(v){if(typeof v==="string"){for(const[a,b]of S.replacements)v=v.split(a).join(b);return v;}if(Array.isArray(v))return v.map(transformed);if(v&&typeof v==="object")return Object.fromEntries(Object.entries(v).map(([k,x])=>[transformed(k),transformed(x)]));return v;}
 function exact(s,a,b,count){const n=s.split(a).length-1;need(count===undefined?n>0:n===count,"new_source_literal/"+a.slice(0,75));return s.split(a).join(b);}
 function numeric(s,pairs){for(const[a,b]of pairs)s=s.replace(new RegExp("(?<![A-Za-z0-9_])"+a+"(?![A-Za-z0-9_])","g"),String(b));return s;}
 const textBase=path=>transformed(S.R[path]);
 function py(v){if(v===null)return "None";if(typeof v==="boolean")return v?"True":"False";if(typeof v==="number")return String(v);if(typeof v==="string")return JSON.stringify(v);if(Array.isArray(v))return "["+v.map(py).join(", ")+"]";return "{"+Object.entries(v).map(([k,x])=>py(k)+": "+py(x)).join(", ")+"}";}
 function derived(path,body){
  const old=S.R[path];if(typeof old!=="string")throw Error("Missing exact donor source: "+path);
  historical(path);
  const A=old.match(/[^\n]*\n|[^\n]+$/g)||[],B=body.match(/[^\n]*\n|[^\n]+$/g)||[];
  const dp=Array.from({length:A.length+1},()=>new Uint32Array(B.length+1));
  for(let i=A.length-1;i>=0;i--)for(let j=B.length-1;j>=0;j--)dp[i][j]=A[i]===B[j]?dp[i+1][j+1]+1:Math.max(dp[i+1][j],dp[i][j+1]);
  const ops=[];let i=0,j=0,oa=0,nb=0,start=null;
  function flush(){if(start){start.old_end=oa;start.new_end=nb;ops.push(start);start=null;}}
  while(i<A.length||j<B.length){
   if(i<A.length&&j<B.length&&A[i]===B[j]){flush();oa+=A[i].length;nb+=B[j].length;i++;j++;}
   else {if(!start)start={old_start:oa,new_start:nb,old_utf8:"",new_utf8:""};
    if(j<B.length&&(i===A.length||dp[i][j+1]>=dp[i+1][j])){start.new_utf8+=B[j];nb+=B[j].length;j++;}
    else{start.old_utf8+=A[i];oa+=A[i].length;i++;}
   }
  }flush();
  let forward=old,inverse=body;
  for(const x of [...ops].reverse())forward=forward.slice(0,x.old_start)+x.new_utf8+forward.slice(x.old_end);
  for(const x of [...ops].reverse())inverse=inverse.slice(0,x.new_start)+x.old_utf8+inverse.slice(x.new_end);
  need(forward===body&&inverse===old,"new_exact_forward_inverse/"+path);
  const byteOps=ops.map(x=>({old_start:H.utf8(old.slice(0,x.old_start)).length,old_end:H.utf8(old.slice(0,x.old_end)).length,new_start:H.utf8(body.slice(0,x.new_start)).length,new_end:H.utf8(body.slice(0,x.new_end)).length,old_utf8:x.old_utf8,new_utf8:x.new_utf8}));
  const derivation="derivations/finite_trace/"+path.split("/").join("__")+".json";
  putj(derivation,{schema:"p196-finite-trace-exact-source-derivative-v2",constructor:"explicit V8 pure text/data continuation",python_constructor_invoked:false,path,donor:H.pin(old),current:H.pin(body),operations:byteOps,exact_forward:true,exact_inverse:true,program_evaluations:0});
  S.derivations.push({path,old:H.pin(old),new:H.pin(body),operations:byteOps.length,derivation});
  return put(path,body);
 }
 function treeHash(rows){let bytes=new Uint8Array(0);for(const r of [...rows].sort((a,b)=>a.sha256<b.sha256?-1:a.sha256>b.sha256?1:0)){const hash=Uint8Array.from(r.git_blob.match(/../g).map(x=>parseInt(x,16)));bytes=H.concat(bytes,H.concat(H.utf8("100644 "+r.sha256+"\0"),hash));}return H.sha1(H.concat(H.utf8("tree "+bytes.length+"\0"),bytes));}
 function descriptorFields(d){return {bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob};}
 return {clone,encode,eq,need,put,putj,alias,historical,transformed,exact,numeric,textBase,py,derived,treeHash,descriptorFields};
}