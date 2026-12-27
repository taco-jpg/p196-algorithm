function makeFive104ReviewUtilities() {
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pair=x=>({bytes:x.bytes,sha256:x.sha256});
  const count=(s,v)=>s.split(v).length-1;
  function blocks(source, methods=false) {
    const re=methods?/^    def ([A-Za-z_][A-Za-z0-9_]*)\b/gm:/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/gm;
    const starts=[...source.matchAll(re)],out={};
    for(let i=0;i<starts.length;i++)out[starts[i][1]]=source.slice(starts[i].index,starts[i+1]?.index??source.length);
    return out;
  }
  function assignment(source,name) {
    const m=new RegExp("^"+name+"\\s*=\\s*","m").exec(source);
    if(!m)throw Error("Missing literal assignment "+name);
    const start=m.index+m[0].length, ch=source[start];
    if(ch==='"'){let esc=false;for(let i=start+1;i<source.length;i++){if(esc){esc=false;continue;}if(source[i]==="\\"){esc=true;continue;}if(source[i]==='"')return JSON.parse(source.slice(start,i+1));}}
    if(ch!=="["&&ch!=="{")throw Error("Non-JSON assignment "+name);
    let depth=0,quoted=false,escaped=false;
    for(let i=start;i<source.length;i++){
      const c=source[i];if(quoted){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;continue;}
      if(c==='"'){quoted=true;continue;}if(c==="["||c==="{")depth++;
      if(c==="]"||c==="}"){depth--;if(depth===0)return JSON.parse(source.slice(start,i+1));}
    }throw Error("Unclosed literal "+name);
  }
  function applyFrame(source,frame,reverse=false) {
    const from=reverse?frame.after:frame.before,to=reverse?frame.before:frame.after;
    if(!frame.callable){if(count(source,from)!==1)throw Error("Nonunique global frame "+frame.label);return source.replace(from,to);}
    const ms=[...source.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],i=ms.findIndex(m=>m[1]===frame.callable);
    if(i<0)throw Error("Missing callable "+frame.callable);
    const start=ms[i].index,end=ms[i+1]?.index??source.length,body=source.slice(start,end);
    if(count(body,from)!==1)throw Error("Nonunique callable frame "+frame.label);
    return source.slice(0,start)+body.replace(from,to)+source.slice(end);
  }
  function canonical(value) {
    const sorted=v=>Array.isArray(v)?v.map(sorted):v!==null&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sorted(v[k])])):v;
    return JSON.stringify(sorted(value)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  }
  function leanTypes(source,audit,module,endpoints) {
    const publicTypes={};
    for(const m of source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const end=source.indexOf(":=",m.index+m[0].length);if(end<0)throw Error("Unclosed public type");publicTypes[module+"."+m[1]]=source.slice(m.index+m[0].length,end).trim();}
    const auditTypes={},examples=[...audit.matchAll(/^example\b/gm)];
    if(examples.length!==endpoints.length)throw Error("Audit inventory mismatch");
    examples.forEach((m,i)=>{const end=audit.indexOf(":=",m.index+m[0].length);if(end<0)throw Error("Unclosed audit type");auditTypes[endpoints[i]]=audit.slice(m.index+m[0].length,end).trim();});
    return {publicTypes,auditTypes};
  }
  const aliasAccepts=(entry,expected)=>{let seen=false;for(const k of ["git_blob","git_blob_sha1"])if(Object.hasOwn(entry,k)){seen=true;if(entry[k]!==expected)return false;}return seen;};
  return {eq,pair,count,blocks,assignment,applyFrame,canonical,leanTypes,aliasAccepts};
}
