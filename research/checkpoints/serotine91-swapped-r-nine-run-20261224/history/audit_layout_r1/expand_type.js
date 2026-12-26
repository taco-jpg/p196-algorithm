function expandType(raw, definitions){
  const names=Object.keys(definitions).sort((a,b)=>b.length-a.length);
  const re=new RegExp("\\b("+names.join("|")+")\\b");
  function atom(s,p){while(p<s.length&&/\s/.test(s[p]))p++;const st=p;if(s[p]==="("){let d=0;do{if(s[p]==="(")d++;if(s[p]===")")d--;p++;if(p>s.length)throw Error("unclosed argument");}while(d);return[s.slice(st,p),p];}const m=s.slice(p).match(/^[A-Za-z_][A-Za-z0-9_']*/);if(!m)throw Error("argument at "+s.slice(p,p+70));return[m[0],p+m[0].length];}
  let count=0,match;
  while((match=raw.match(re))){
    if(++count>1000)throw Error("expansion limit");
    const definition=definitions[match[1]],args=[];let end=match.index+match[0].length;
    for(const _ of definition.parameters){const got=atom(raw,end);args.push(got[0]);end=got[1];}
    const body="(\n"+definition.parameters.map((p,i)=>"let "+p+" := "+args[i]+";\n").join("")+definition.body.replace(/^(\s*let [^\n]+)$/gm,"$1;")+"\n)";
    raw=raw.slice(0,match.index)+body+raw.slice(end);
  }
  const ar=/\balternatingPhase\b/;
  while((match=raw.match(ar))){
    let p=match.index+match[0].length;const a=atom(raw,p),b=atom(raw,a[1]);
    raw=raw.slice(0,match.index)+"(Nat.rec "+a[0]+" (fun _ previous => 9-previous) "+b[0]+")"+raw.slice(b[1]);
  }
  return {text:raw,replacements:count};
}
