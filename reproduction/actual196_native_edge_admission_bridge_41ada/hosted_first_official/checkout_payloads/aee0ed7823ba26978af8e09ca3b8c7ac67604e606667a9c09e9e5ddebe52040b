return function(rows) {
  const root = {};
  for (const r of rows) {
    const parts=r.path.split('/');
    if(parts.some(x=>!x||x==='.'||x==='..')||r.path.includes('\\'))throw Error('Unsafe manifest path');
    let node=root;
    for(const p of parts.slice(0,-1)){ if(node[p]?.blob)throw Error('Directory collision'); node=node[p]||(node[p]={}); }
    const name=parts.at(-1); if(node[name])throw Error('Duplicate manifest path'); node[name]={blob:r.git_blob};
  }
  function build(node){
    const entries=Object.entries(node).map(([name,value])=>({name,dir:!value.blob,sha:value.blob||build(value)}));
    entries.sort((a,b)=>{const x=a.name+(a.dir?'/':''),y=b.name+(b.dir?'/':'');return x<y?-1:x>y?1:0;});
    const bytes=[];
    for(const e of entries){
      bytes.push(...H.utf8((e.dir?'40000':'100644')+' '+e.name+'\0'));
      for(let i=0;i<40;i+=2)bytes.push(parseInt(e.sha.slice(i,i+2),16));
    }
    return H.digest1([...H.utf8('tree '+bytes.length+'\0'),...bytes]);
  }
  return build(root);
};