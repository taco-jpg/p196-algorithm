function checkOne(inputs) {
  const allowed = [[7,0,9]];
  const sources = new Map(inputs.owners.map(x => [x.pin,x.body]));
  const tree = inputs.tree, data = inputs.data;
  function start(pin,name) {
    const s=sources.get(pin);
    const re=new RegExp("^def "+name+" : CodeTree := ","m"),m=re.exec(s);
    if(!m) throw Error("missing definition "+name);
    return {pin,pos:m.index+m[0].length,name};
  }
  function skipSpace(s,p){while(/\s/.test(s[p]||"")&&p<s.length)p++;return p;}
  function skipTerm(s,p) {
    p=skipSpace(s,p);
    if(s[p]==="("){let d=1,q=p+1;for(;q<s.length&&d;q++){if(s[q]==="(")d++;else if(s[q]===")")d--;}if(d)throw Error("unclosed term");return q;}
    const m=/^(?:\.empty|leaf\d+)/.exec(s.slice(p));
    if(!m)throw Error("bad term at "+p);
    return p+m[0].length;
  }
  function lookup(word) {
    const key=word.reduce((a,d)=>19*a+d,1),path=[];
    let cur=start(tree,"fset");
    for(let depth=0;depth<40;depth++){
      const s=sources.get(cur.pin),p=skipSpace(s,cur.pos);
      if(s.startsWith(".empty",p)){path.push({owner:cur.pin,definition:cur.name,offset:p,term:".empty"});return {word,key,result:null,path};}
      const leaf=/^leaf\d+/.exec(s.slice(p));
      if(leaf){path.push({owner:cur.pin,definition:cur.name,offset:p,reference:leaf[0]});cur=start(data,leaf[0]);continue;}
      const m=/^\(\s*\.node\s+(\d+)\s+(\d+)\s+/.exec(s.slice(p));
      if(!m)throw Error("bad node "+p);
      const pivot=Number(m[1]),rank=Number(m[2]),left=p+m[0].length;
      const right=skipSpace(s,skipTerm(s,left)),endRight=skipSpace(s,skipTerm(s,right));
      if(s[endRight]!==")")throw Error("bad node closure "+p);
      const choice=key<pivot?"left":pivot<key?"right":"equal";
      path.push({owner:cur.pin,definition:cur.name,offset:p,head:s.slice(p,p+m[0].length).trimEnd(),pivot,rank,choice});
      if(choice==="equal")return {word,key,result:rank,path};
      cur={...cur,pos:choice==="left"?left:right};
    }
    throw Error("depth guard");
  }
  return {scope:"exactly one original-tree lookup [7,0,9]; no invariant reconstruction or Lean execution",queries:allowed.map(lookup),lookup_count:1};
}