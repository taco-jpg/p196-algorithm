function extractLate162OwnAPI(H, sources) {
  const all=[], documents=[], index=[];
  for(const d of sources){
    const text=d.text, ns=text.match(/^namespace ([^\n]+)/m)?.[1];
    if(!ns)throw Error("namespace "+d.path);
    const starts=[...text.matchAll(/^(abbrev|def|theorem)\s+([^\s(:]+)/gm)];
    const records=[];
    for(let i=0;i<starts.length;i++){
      const m=starts[i],start=m.index;
      let end=i+1<starts.length?starts[i+1].index:text.length;
      const fragment=text.slice(start,end),stop=fragment.search(/^#print axioms |^end |^\/--/m);
      if(stop>=0)end=start+stop;
      const full=text.slice(start,end).trimEnd();end=start+full.length;
      const split=full.indexOf(":=");
      if(split<0)throw Error("separator "+m[2]);
      const type=full.slice(0,split),separator=":=",body=full.slice(split+2);
      if(type+separator+body!==full)throw Error("reconstruction");
      records.push({name:m[2],kind:m[1],qualified_name:ns+"."+m[2],module:d.module,source_file:d.path,source:d.pin,role:"OWN",char_start:start,char_end:end,start_byte:H.utf8(text.slice(0,start)).length,end_byte:H.utf8(text.slice(0,end)).length,full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)});
    }
    const imports=[...text.matchAll(/^import ([^\n]+)/gm)].map(x=>x[1]);
    const rawPrints=[...text.matchAll(/^#print axioms ([^\n]+)/gm)].map(x=>x[1]);
    const prints=rawPrints.map(n=>n.startsWith("W20ScalarT240.")?n:ns+"."+n);
    const known=new Set(records.map(r=>r.qualified_name));
    if(!prints.every(n=>known.has(n)))throw Error("print declaration "+d.path);
    const value={schema:"p196-late162-module-complete-api-v1",status:"SOURCE_ONLY_NOT_INVOKED",module:d.module,source:d.pin,source_file:d.path,namespace:ns,imports,axiom_commands:prints,raw_axiom_commands:rawPrints,own:records};
    const body=JSON.stringify(value,null,2)+"\n";
    const api={path:"api/"+d.module.split(".").at(-1)+".json",text:body,pin:H.pin(body),value,remote_readback:false};
    documents.push(api);all.push(...records);
    index.push({module:d.module,path:d.path,source:d.pin,imports,own_declarations:records.length,axiom_commands:prints,api:api.pin,status:"NOT_INVOKED"});
  }
  return {all,documents,index,counts:{sources:sources.length,declarations:all.length,prints:index.reduce((a,r)=>a+r.axiom_commands.length,0)}};
}