"use strict";
module.exports=function(I,P){
const checks=[],C=(id,p)=>{checks.push({id,pass:!!p});if(!p)throw Error(id);},J=k=>JSON.parse(I.refs[k].content),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const binding=J("current:binding/ACTUAL_SOURCE_BINDING.json"),manifest=J("current:CORE_MANIFEST.json"),pins=binding.source_input_pins;
C("90 actual input pins",Object.keys(pins).length===90&&same(pins,manifest.input_pins));
for(const [name,pin] of Object.entries(pins)){const q=P.inputs[name];C("actual immutable input leaf:"+name,q.chain[0].tree===I.git.core.tree.sha&&q.chain.map(x=>x.path).join("/")===I.prefix+"/"+name&&q.leaf.sha===pin.git_blob&&q.leaf.size===pin.bytes&&q.leaf.type==="blob"&&q.leaf.mode==="100644"&&q.chain.every((x,i)=>i===0||q.chain[i-1].leaf.sha===x.tree));}
C("cache source path and root",P.cache_path.chain[0].tree===I.git.core.tree.sha&&P.cache_path.chain.map(x=>x.path).join("/")===I.prefix+"/origin-cache"&&P.cache_path.leaf.sha==="fffdf268d7186208440c5d397cb8fe138a900767"&&P.cache_tree.sha===P.cache_path.leaf.sha&&P.cache_tree.truncated===false);
const md=J("current:METADATA_DELTA.json"),before=J("baseline:GIT_ORIGIN_CACHE_MANIFEST.json"),entries=before.entries.map(e=>({...e,cache_path:e.cache_path.replace(md.cache.cache_path_replacement.before,md.cache.cache_path_replacement.after)})).concat(md.cache.added_entries),by=Object.fromEntries(P.cache_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
C("exact683 cache leaves",entries.length===683&&Object.keys(by).length===683);
for(const e of entries){const prefix=I.prefix+"/origin-cache/",name=e.cache_path.slice(prefix.length),leaf=by[name];C("actual cached immutable origin:"+e.original_commit+":"+e.original_path,e.cache_path.startsWith(prefix)&&leaf&&leaf.sha===e.expected.git_blob_sha1&&leaf.size===e.expected.bytes&&leaf.mode===e.expected.mode&&leaf.type===e.expected.type);}
C("111 inherited physical destinations",manifest.physical_destinations===111&&J("current:CONTROL_REVIEW_CONTRACT.json").legacy_graft_count===111);
return{schema:"p196-root95-next-two-physical-input-checks-v1",checks_passed:checks.length,checks_failed:0,checks,input_pin_count:90,cache_leaf_count:683,cache_tree:P.cache_tree.sha,opaque_body_reads:0,original_requests:0,native_processes:0};
};