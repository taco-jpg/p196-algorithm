function diffJsonExact(before,after,path=[]){
 if(JSON.stringify(before)===JSON.stringify(after))return[];
 const aObj=before!==null&&typeof before==="object",bObj=after!==null&&typeof after==="object";
 if(Array.isArray(before)&&Array.isArray(after)){const out=[];for(let i=0;i<Math.max(before.length,after.length);i++){if(i>=before.length)out.push({path:path.concat(i),before_present:false,after_present:true,after:after[i]});else if(i>=after.length)out.push({path:path.concat(i),before_present:true,after_present:false,before:before[i]});else out.push(...diffJsonExact(before[i],after[i],path.concat(i)));}return out;}
 if(aObj&&bObj&&!Array.isArray(before)&&!Array.isArray(after)){
  const bk=Object.keys(before),ak=Object.keys(after);
  if(path.length&&JSON.stringify(bk)!==JSON.stringify(ak))return[{path,before_present:true,after_present:true,before,after}];
  const out=[];for(const k of [...bk,...ak.filter(k=>!Object.prototype.hasOwnProperty.call(before,k))]){if(!Object.prototype.hasOwnProperty.call(before,k))out.push({path:path.concat(k),before_present:false,after_present:true,after:after[k]});else if(!Object.prototype.hasOwnProperty.call(after,k))out.push({path:path.concat(k),before_present:true,after_present:false,before:before[k]});else out.push(...diffJsonExact(before[k],after[k],path.concat(k)));}return out;
 }
 return[{path,before_present:true,after_present:true,before,after}];
}
function applyJsonExact(value,patches,inverse=false){let out=JSON.parse(JSON.stringify(value));for(const p of inverse?patches.slice().reverse():patches){const exists=inverse?p.before_present:p.after_present,v=inverse?p.before:p.after;if(!p.path.length){out=JSON.parse(JSON.stringify(v));continue;}let parent=out;for(const k of p.path.slice(0,-1))parent=parent[k];const k=p.path.at(-1);if(exists)parent[k]=JSON.parse(JSON.stringify(v));else if(Array.isArray(parent))parent.splice(Number(k),1);else delete parent[k];}return out;}
