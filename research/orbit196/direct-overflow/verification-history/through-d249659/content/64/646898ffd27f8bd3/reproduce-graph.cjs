const fs=require("fs"),crypto=require("crypto");
const packed=JSON.parse(fs.readFileSync("graph-packed.json","utf8"));
function decodeNodes(p){const dec=k=>{const a=[0,0,0,0];for(let i=3;i>=0;i--){a[i]=k%19;k=Math.floor(k/19);}return a;},bits=b=>Array.from({length:5},(_,i)=>(b>>i)&1);return p.nodes.map(([k,depth,count,es])=>{const edges=es.map(([x,m,l,h])=>{const source=dec(x),mode=m?"G":"NG";return{mode,source,witness:{mode,source,low:bits(l),upper:bits(h)}};});return count===null?{key:dec(k).join(","),depth,status:"BOUNDARY",edges}:{key:dec(k).join(","),depth,status:"EXPANDED",raw_profile_count:count,edges};});}
const nodes=decodeNodes(packed),{scope,native_actions,...front}=packed.metadata;
const exact={...front,nodes,scope,native_actions};
const expected=JSON.parse(fs.readFileSync("graph-custody.json","utf8"));
const body=JSON.stringify(exact,null,2)+"\n";
if(crypto.createHash("sha256").update(body).digest("hex")!==expected.original_pretty_result_sha256)throw Error("packed graph mismatch");
const initial=JSON.parse(fs.readFileSync("initial-filtered-result.json","utf8"));
const parameters=JSON.parse(fs.readFileSync("graph-parameters.json","utf8"));
const I={root:parameters.root,existing_keys:parameters.existing_keys,max_additional:25000,cached_nodes:initial.nodes};
const actual=new Function("I",fs.readFileSync("continuation-program.js","utf8"))(I);
if(JSON.stringify(actual)!==JSON.stringify(exact))throw Error("diagnostic differs");
process.stdout.write("Exact bounded graph reproduced; no actual-orbit claim.\n");
