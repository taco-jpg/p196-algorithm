function root222ReviewPart2() {
 if(!load("root222_root_control_part1_complete"))throw Error("Part1 incomplete");
 const H=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
 const F=load("root222_controller_files"),D=load("root222_controller_descriptor"),B=load("root219_controller_files"),checks=load("root222_root_control_checks");
 const canonical=v=>v===undefined?"<undefined>":JSON.stringify(v,(_,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,x[k]])):x);
 const eq=(a,b)=>canonical(a)===canonical(b);
 function check(name,ok,detail){const r={name,pass:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);store("root222_root_control_checks",checks);if(!ok)throw Error(name);}
 function pin(name,body,p){const q=H.fingerprint(body);check(name,["bytes","sha256","git_blob_sha1"].every(k=>q[k]===p[k]),{actual:q,expected:p});}
 const delta=JSON.parse(F["EXACT_CONTROLLER_DELTA.json"]);
 const reorder=(v,shape)=>Array.isArray(shape)?shape.map((x,k)=>reorder(v[k],x)):shape&&typeof shape==="object"?Object.fromEntries(Object.keys(shape).map(k=>[k,reorder(v[k],shape[k])])):v;
 function patch(raw,ops,inverse,expected,name){let v=JSON.parse(raw);for(const z of inverse?[...ops].reverse():ops){const o=inverse?{op:z.op==="add"?"remove":z.op==="remove"?"add":"replace",path:z.path,before:z.after,after:z.before}:z;const path=o.path.substring(1).split("/").map(k=>k.replace(/~1/g,"/").replace(/~0/g,"~"));let parent=v;for(const k of path.slice(0,-1)){if(!Object.hasOwn(parent,k))throw Error("Missing patch parent "+o.path);parent=parent[k];}const k=path.at(-1);if(o.op!=="add")check(name+" "+(inverse?"inverse":"forward")+" preimage "+o.path,eq(parent[k],o.before));if(o.op==="remove"){if(Array.isArray(parent))parent.splice(Number(k),1);else delete parent[k];}else if(o.op==="add"&&Array.isArray(parent))parent.splice(Number(k),0,o.after);else parent[k]=o.after;}
  const wanted=JSON.parse(expected);check(name+" "+(inverse?"inverse":"forward")+" complete semantic equality",eq(v,wanted));return JSON.stringify(reorder(v,wanted),null,2)+"\n";}
 const counts={"SOURCE_IMPORT_CLOSURE.json":4,"CLOSED_ACCEPTED_OBJECT_MANIFEST.json":4,"ACTIVATION.TEMPLATE.json":29,"INPUT_BINDINGS.json":99,"PRESERVED_HISTORY.json":10};
 for(const [name,x] of Object.entries(delta.metadata)){check(name+" exact delta operation count",x.operations.length===counts[name]);pin(name+" original metadata pin",B[name],x.before);pin(name+" current metadata pin",F[name],x.after);check(name+" complete byte forward",patch(B[name],x.operations,false,F[name],name)===F[name]);check(name+" complete byte inverse",patch(F[name],x.operations,true,B[name],name)===B[name]);}
 store("root222_root_control_metadata_counts",counts);store("root222_root_control_part2_complete",true);return{current_pass:checks.length,fail:0,metadata_whole_inverses:true};
}
