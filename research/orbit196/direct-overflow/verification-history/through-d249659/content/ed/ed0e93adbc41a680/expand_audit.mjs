function expandPredicates(registry, rootName) {
  let serial=0;
  const trace=[];
  const names=Object.keys(registry);
  const pattern=new RegExp("\\b("+names.join("|")+")\\b","g");
  function term(text,start){
    let p=start;while(/\s/.test(text[p]||"")&&p<text.length)p++;
    if(text[p]==="("){let d=0,q=p;for(;q<text.length;q++){if(text[q]==="(")d++;else if(text[q]===")"){d--;if(d===0)return{value:text.slice(p,q+1),end:q+1};}}throw Error("unclosed argument");}
    const m=/^[A-Za-z_][A-Za-z0-9_']*/.exec(text.slice(p));
    if(!m)throw Error("unsupported predicate argument "+text.slice(p,p+40));
    return{value:m[0],end:p+m[0].length};
  }
  function expand(name,args){
    const def=registry[name];if(!def||args.length!==def.params.length)throw Error("arity "+name);
    const id=++serial;
    const substitution=Object.fromEntries(def.params.map((p,i)=>[p,args[i]]));
    for(const p of def.bound)substitution[p]=p+"__"+id;
    let body=def.body.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,w=>substitution[w]??w);
    trace.push({name,arguments:args,bound_renaming:Object.fromEntries(def.bound.map(p=>[p,substitution[p]]))});
    while(true){
      pattern.lastIndex=0;const m=pattern.exec(body);if(!m)break;
      const child=registry[m[1]],terms=[];let end=m.index+m[0].length;
      for(let i=0;i<child.params.length;i++){const a=term(body,end);terms.push(a.value);end=a.end;}
      body=body.slice(0,m.index)+"("+expand(m[1],terms)+")"+body.slice(end);
    }
    return body;
  }
  const body=expand(rootName,registry[rootName].params);
  return{body,trace};
}
export { expandPredicates };
