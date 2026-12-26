export function expandGoal(goal,definitions) {
  const specs={};
  for(const [name,raw] of Object.entries(definitions)){
    const boundary=raw.indexOf(":=");
    if(boundary<0 || !new RegExp("^def\\s+"+name+"\\b").test(raw))throw Error("bad definition "+name);
    const head=raw.slice(raw.indexOf(" ")+1,boundary);
    const args=[...head.matchAll(/\(([^:()]+):[^()]*\)/g)]
      .flatMap(m=>m[1].trim().split(/\s+/));
    specs[name]={args,body:raw.slice(raw.indexOf(":=",boundary)+2).trim()};
  }
  function term(s,p){
    while(/\s/.test(s[p]||"")&&p<s.length)p++;
    const start=p;
    if(s[p]==="("){let d=0;do{if(s[p]==="(")d++;if(s[p]===")")d--;p++;if(p>s.length)throw Error("unclosed argument");}while(d);return [s.slice(start+1,p-1),p];}
    const m=s.slice(p).match(/^[A-Za-z_][A-Za-z0-9_'.]*/);
    if(!m)throw Error("unsupported argument "+s.slice(p,p+40));
    return [m[0],p+m[0].length];
  }
  let out=goal;
  for(let guard=0;guard<1000;guard++){
    let found=null;
    for(const name of Object.keys(specs)){
      const m=new RegExp("\\b"+name+"\\b").exec(out);
      if(m&&(!found||m.index<found.at))found={name,at:m.index};
    }
    if(!found)return out;
    const spec=specs[found.name], values={};let p=found.at+found.name.length;
    for(const a of spec.args){const z=term(out,p);values[a]=z[0];p=z[1];}
    const re=new RegExp("\\b("+spec.args.join("|")+")\\b","g");
    const body=spec.body.replace(re,n=>"("+values[n]+")");
    out=out.slice(0,found.at)+"("+body+")"+out.slice(p);
  }
  throw Error("expansion limit");
}
