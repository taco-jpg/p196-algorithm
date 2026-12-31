function parseOwn(raw,module,H){
  const starts=[...raw.matchAll(/^(?:(private) )?(def|theorem) ([A-Za-z0-9_]+)\b/gm)];
  return starts.map((m,i)=>{
    let end=i+1<starts.length?starts[i+1].index:raw.indexOf("\n#print axioms",m.index);
    if(end<0)end=raw.indexOf("\nend ",m.index);
    let whole=raw.slice(m.index,end);
    const doc=whole.indexOf("\n/--");if(doc>=0)whole=whole.slice(0,doc);
    whole=whole.trimEnd()+"\n";
    let cut=whole.indexOf(" :=");
    if(cut<0)cut=whole.indexOf("\n  |");
    if(cut<0)throw Error("missing body boundary "+m[3]);
    const header=whole.slice(0,cut).trimEnd();
    const suffix=header.slice(m[0].length);
    let d=0,colon=-1;
    for(let j=0;j<suffix.length;j++){const c=suffix[j];if("({[".includes(c))d++;if(")}]".includes(c))d--;if(c===":"&&d===0){colon=j;break;}}
    if(colon<0)throw Error("missing return colon "+m[3]);
    const params=suffix.slice(0,colon);const args=[];
    for(let j=0;j<params.length;j++){
      if(!"({[".includes(params[j]))continue;
      const beg=j;let depth=1;j++;
      for(;j<params.length&&depth;j++){if("({[".includes(params[j]))depth++;if(")}]".includes(params[j]))depth--;}
      const group=params.slice(beg+1,j-1);const names=group.slice(0,group.indexOf(":")).trim().split(/\s+/);
      if(names.some(n=>!/^[_A-Za-z][A-Za-z0-9_]*$/.test(n)))throw Error("binder names "+m[3]);
      args.push(...names);j--;
    }
    return {module,kind:m[2],name:m[3],modifier:m[1]||"public",qualified_name:module+"."+m[3],source_start_utf16:m.index,source_end_utf16:m.index+whole.length,full_header:header,full_declaration:whole,header_identity:H.textPin(header+"\n"),declaration_identity:H.textPin(whole),parameters:args,example:"example"+suffix+" :=\n  @"+module+"."+m[3]+(args.length?" "+args.join(" "):"")+"\n"};
  });
}
function makeDriver(raw,module,decls){
  const opens=raw.split("\n").filter(l=>l.startsWith("open ")).join("\n");
  const audits=[...raw.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  return "import "+module+"\n\nnoncomputable section\nnamespace "+module+".ImportedTypes\n\n"+opens+"\n\nset_option autoImplicit false\nset_option Elab.async false\n\n"+decls.filter(x=>x.modifier==="public").map(x=>x.example).join("\n")+"\nend "+module+".ImportedTypes\n\n"+audits.map(x=>"#print axioms "+module+"."+x).join("\n")+"\n\nend\n";
}