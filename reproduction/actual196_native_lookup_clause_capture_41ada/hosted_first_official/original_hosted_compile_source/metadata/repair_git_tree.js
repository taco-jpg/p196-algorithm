function gitTreeFromRows(rows,sha1,utf8){
  const root={};
  for(const r of rows){
    const p=r.path.split("/");let x=root;
    for(let i=0;i<p.length-1;i++)x=x[p[i]]??=(Object.create(null));
    const n=p[p.length-1];if(x[n])throw Error("duplicate tree path "+r.path);
    x[n]={__blob:r.git_blob};
  }
  function visit(node){
    const es=Object.entries(node).map(([name,v])=>v.__blob?{name,mode:"100644",sha:v.__blob,sort:name+"\0"}:{name,mode:"40000",sha:visit(v),sort:name+"/"}).sort((a,b)=>a.sort<b.sort?-1:a.sort>b.sort?1:0);
    const out=[];
    for(const e of es){out.push(...utf8(e.mode+" "+e.name+"\0"));for(let i=0;i<40;i+=2)out.push(parseInt(e.sha.slice(i,i+2),16));}
    const head=utf8("tree "+out.length+"\0");
    return sha1([...head,...out]);
  }
  return visit(root);
}
