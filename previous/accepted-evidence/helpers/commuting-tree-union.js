return async function merge(H,T,G,base,left,right){
 const same=(a,b)=>a===null?b===null:b!==null&&a.type===b.type&&a.mode===b.mode&&a.sha===b.sha;
 const clean=e=>e?({path:e.path,type:e.type,mode:e.mode,sha:e.sha}):null;
 const directories=[],partitions=[];let conditions=0;
 const need=(v,c)=>{if(!v)throw Error(c);conditions++;};
 async function walk(path,bs,ls,rs){
  const get=async s=>s?await G.get("tree",s):null;
  const [b,l,r]=await Promise.all([get(bs),get(ls),get(rs)]);
  const bm=new Map((b?.parsed.tree||[]).map(e=>[e.path,clean(e)])),lm=new Map((l?.parsed.tree||[]).map(e=>[e.path,clean(e)])),rm=new Map((r?.parsed.tree||[]).map(e=>[e.path,clean(e)])),out=[],choices=[];
  const names=[...new Set([...bm.keys(),...lm.keys(),...rm.keys()])].sort();
  for(const name of names){
   const be=bm.get(name)||null,le=lm.get(name)||null,re=rm.get(name)||null,full=path?path+"/"+name:name;let chosen,reason;
   if(same(le,re)){chosen=le;reason="identical_both";}
   else if(same(le,be)){chosen=re;reason="right_change_left_literal_base";}
   else if(same(re,be)){chosen=le;reason="left_change_right_literal_base";}
   else{
    need((!be||be.type==="tree")&&le?.type==="tree"&&re?.type==="tree","NONCOMMUTING_FILE:"+full);
    const child=await walk(full,be?.sha||null,le.sha,re.sha);chosen={path:name,type:"tree",mode:"040000",sha:child};reason="recursively_commuting_subtrees";
   }
   if(chosen)out.push(chosen);choices.push({name,base:be,left:le,right:re,chosen,reason});
   if(reason!=="recursively_commuting_subtrees")partitions.push({path:full,base:be,left:le,right:re,chosen,reason});
  }
  const hash=T(H,out).sha;
  const inverse=side=>choices.map(c=>c[side]).filter(Boolean);
  need(!l||T(H,inverse("left")).sha===ls,"LEFT_INVERSE:"+path);
  need(!r||T(H,inverse("right")).sha===rs,"RIGHT_INVERSE:"+path);
  need(!b||T(H,inverse("base")).sha===bs,"BASE_INVERSE:"+path);
  directories.push({path,base:b,left:l,right:r,after:{sha:hash,entries:out},choices});return hash;
 }
 const tree=await walk("",base.tree,left.tree,right.tree);
 return {schema:"p196.exact-commuting-tree-union.plan.v1",base,left,right,tree,directories,partitions,conditions,source_edits:false,ref_update:false};
};