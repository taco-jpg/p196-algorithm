function makeLiteralReader(records) {
  const defs=new Map(records.filter(r=>r.kind==="def").map(r=>[r.name,r]));
  const memo=new Map(),active=new Set(),dependencies=new Map();
  function tokens(text){
    const out=[];let i=0;const re=/\s+|--[^\n]*|\+\+|\.[A-Za-z][A-Za-z0-9_]*|[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|[()[\],]/y;
    while(i<text.length){re.lastIndex=i;const m=re.exec(text);if(!m)throw Error("unsupported literal token at "+i+" "+text.slice(i,i+50));i=re.lastIndex;if(!/^\s|^--/.test(m[0]))out.push(m[0]);}return out;
  }
  function read(name){
    if(memo.has(name))return memo.get(name);
    if(active.has(name))throw Error("literal reference cycle "+name);
    const r=defs.get(name);if(!r)throw Error("missing literal definition "+name);
    active.add(name);const dep=[];const v=parse(r.body,n=>{dep.push(n);return read(n);});
    active.delete(name);memo.set(name,v);dependencies.set(name,dep);return v;
  }
  function parse(text,lookup){
    const ts=tokens(text);let pos=0;
    const need=t=>{if(ts[pos++]!==t)throw Error("literal expected "+t);};
    function atom(){
      const t=ts[pos++];if(t===undefined)throw Error("truncated literal");
      if(t==="("){const x=expr();need(")");return x;}
      if(t==="["){const xs=[];if(ts[pos]!=="]"){xs.push(expr());while(ts[pos]===","){pos++;xs.push(expr());}}need("]");return xs;}
      if(/^[0-9]+$/.test(t))return Number(t);
      if(t===".empty")return{kind:"tree",rows:[],shape:["empty"]};
      if(t===".node"){const l=atom(),q=atom(),r=atom();if(l.kind!=="tree"||r.kind!=="tree"||!Array.isArray(q)||!q.every(Number.isSafeInteger))throw Error("tree shape");return{kind:"tree",rows:[...l.rows,q,...r.rows],shape:["node",l.shape,q,r.shape]};}
      if(t===".leaf"){const a=atom();if(a.kind!=="tree")throw Error("leaf shape");return{kind:"forest",rows:a.rows,shape:["leaf",a.shape]};}
      if(t===".join"){const a=atom(),b=atom();if(a.kind!=="forest"||b.kind!=="forest")throw Error("join shape");return{kind:"forest",rows:[...a.rows,...b.rows],shape:["join",a.shape,b.shape]};}
      if(t==="forestMembers"){const f=atom();if(f.kind!=="forest")throw Error("members shape");return f.rows;}
      if(/^[A-Za-z_]/.test(t))return lookup(t);
      throw Error("unsupported literal atom "+t);
    }
    function expr(){let x=atom();while(ts[pos]==="++"){pos++;const y=atom();if(!Array.isArray(x)||!Array.isArray(y))throw Error("append shape");x=x.concat(y);}return x;}
    const v=expr();if(pos!==ts.length)throw Error("unconsumed literal "+ts.slice(pos).join(" "));return v;
  }
  return {read,parse,defs,memo,dependencies};
}
