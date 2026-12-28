import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
export function verifySeventhWhole(input,pinText,treeHash){
 const checks=[];const check=(name,pass,detail={})=>{checks.push({name,pass:Boolean(pass),...detail});};
 const tidy=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})});
 const sort=es=>es.map(tidy).sort((a,b)=>a.path.localeCompare(b.path));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const nodes=new Map(input.nodes.map(n=>[n.path,n]));
 check("fixed_parent",input.parent.sha==="140372f457960cd2412348b3154efc1cf9595280"&&input.parent.tree.sha==="14d6952581cbe2271ffe815d95953ef661e574ff");
 check("candidate_sole_parent",input.candidate.parents.length===1&&input.candidate.parents[0].sha===input.parent.sha);
 check("candidate_tree",input.candidate.tree.sha===input.tree&&nodes.get("").after_tree===input.tree);
 check("base_root_tree",nodes.get("").before_tree===input.parent.tree.sha);
 check("unique_file_paths",new Set(input.files.map(f=>f.path)).size===input.files.length);
 check("exact27_files",input.files.length===27);
 check("exact8_nodes",input.nodes.length===8);
 check("exact5_new_directories",input.nodes.filter(n=>n.before_tree===null).length===5);
 for(const n of input.nodes){
  check("before_canonical:"+n.path,n.before_tree===null?n.before_entries.length===0:treeHash(n.before_entries)===n.before_tree);
  check("after_canonical:"+n.path,treeHash(n.after_entries)===n.after_tree);
  check("fresh_complete_after:"+n.path,n.fresh_after.truncated===false&&n.fresh_after.sha===n.after_tree&&eq(sort(n.fresh_after.tree),sort(n.after_entries)));
  const expected=new Map(n.before_entries.map(e=>[e.path,tidy(e)])),prefix=n.path?n.path+"/":"",seen=new Set();
  for(const f of input.files){
   if(!f.path.startsWith(prefix))continue;
   const suffix=f.path.slice(prefix.length),parts=suffix.split("/"),name=parts[0];
   if(seen.has(name))continue;seen.add(name);
   if(parts.length===1){
    check("file_absent_before:"+f.path,!expected.has(name));
    expected.set(name,{path:name,mode:"100644",type:"blob",sha:f.pin.git_blob,size:f.pin.bytes});
   }else{
    const childPath=prefix+name,child=nodes.get(childPath),old=expected.get(name);
    check("complete_child:"+childPath,Boolean(child));
    if(!child)continue;
    check("child_before:"+childPath,old?old.type==="tree"&&child.before_tree===old.sha:child.before_tree===null);
    expected.set(name,{path:name,mode:"040000",type:"tree",sha:child.after_tree});
   }
  }
  check("exact_complete_overlay:"+n.path,eq(sort([...expected.values()]),sort(n.after_entries)));
 }
 for(const f of input.files){
  check("scoped_path:"+f.path,f.path.startsWith(input.checkpoint+"/")&&!f.path.includes("..")&&!f.path.startsWith(".github/"));
  const p=pinText(f.text);check("complete_body:"+f.path,p.git_blob===f.pin.git_blob&&p.sha256===f.pin.sha256&&p.bytes===f.pin.bytes);
  check("ordinary_fresh_readback:"+f.path,f.ordinary_full_readback===true);
  let n=nodes.get(""),leaf=null;
  const parts=f.path.split("/");
  for(let i=0;i<parts.length;i++){
   leaf=n?.after_entries.find(e=>e.path===parts[i]);
   if(i<parts.length-1){
    const path=parts.slice(0,i+1).join("/"),child=nodes.get(path);
    if(!leaf||leaf.type!=="tree"||!child||child.after_tree!==leaf.sha){leaf=null;break;}
    n=child;
   }
  }
  check("candidate_leaf:"+f.path,leaf?.type==="blob"&&leaf.mode==="100644"&&leaf.sha===f.pin.git_blob&&leaf.size===f.pin.bytes);
 }
 const failed=checks.filter(c=>!c.pass).length;
 return{schema:"e8-phase-nine-seventh-profile-whole-checks-v1",status:failed?"FAIL":"PASS_COMPLETE_ADDITIVE_SOURCE_CANDIDATE",candidate:input.candidate.sha,tree:input.tree,parent:input.parent.sha,checkpoint:input.checkpoint,ordinary_additions:input.files.length,complete_changed_nodes:input.nodes.length,new_directories:input.nodes.filter(n=>n.before_tree===null).length,checks,check_count:checks.length,passed:checks.length-failed,failed,proof_compilation:false,mathematical_peer_status:"PENDING",runtime:0,originals:0,opaque_reads:0,refs:0};
}
function objectHash(type,b){return createHash("sha1").update(Buffer.from(type+" "+b.length+"\0")).update(b).digest("hex");}
function pinText(s){const b=Buffer.from(s,"utf8");return{git_blob:objectHash("blob",b),sha256:createHash("sha256").update(b).digest("hex"),bytes:b.length};}
function treeHash(es){const bs=[];for(const e of [...es].sort((x,y)=>{const a=x.path+(x.type==="tree"?"/":""),b=y.path+(y.type==="tree"?"/":"");return a<b?-1:a>b?1:0;})){bs.push(Buffer.from((e.mode==="040000"?"40000":e.mode)+" "+e.path+"\0"),Buffer.from(e.sha,"hex"));}return objectHash("tree",Buffer.concat(bs));}
if(process.argv[1]&&path.resolve(process.argv[1])===fileURLToPath(import.meta.url)){const root=path.resolve(process.argv[2]||".");const input=JSON.parse(readFileSync(new URL("./WHOLE_INPUTS.json",import.meta.url),"utf8"));input.files=input.files.map(f=>({...f,text:readFileSync(path.join(root,f.path),"utf8")}));const result=verifySeventhWhole(input,pinText,treeHash);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.failed)process.exitCode=1;}
