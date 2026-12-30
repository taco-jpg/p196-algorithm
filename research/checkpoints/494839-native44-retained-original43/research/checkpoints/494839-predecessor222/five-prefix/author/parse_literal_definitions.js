function parseLeanLiteralDefinitions(text){
 const definitions={};
 const re=/^(?:private\s+)?def\s+([A-Za-z_][A-Za-z0-9_]*)\b/gm;
 for(const m of text.matchAll(re)){
  const start=m.index,end0=text.indexOf("\n\n",start),end=end0<0?text.length:end0;
  const full=text.slice(start,end).trimEnd(),i=full.indexOf(":=");
  if(i>=0)definitions[m[1]]={name:m[1],full,body:full.slice(i+2).trim(),start_char:start,end_char:start+full.length};
 }
 const cache={},active=new Set();
 function resolve(name){if(Object.hasOwn(cache,name))return cache[name];if(active.has(name))throw Error("literal cycle "+name);if(!definitions[name])throw Error("missing literal "+name);active.add(name);const value=parse(definitions[name].body);active.delete(name);cache[name]=value;return value;}
 function parse(body){
  const matches=[...body.matchAll(/\+\+|[()[\],]|[0-9]+|[A-Za-z_][A-Za-z0-9_]*/g)],tokens=matches.map(m=>m[0]);
  let p=0,previous=0;for(const m of matches){if(body.slice(previous,m.index).trim())throw Error("unrecognized literal text");previous=m.index+m[0].length;}if(body.slice(previous).trim())throw Error("trailing literal text");
  function atom(){const x=tokens[p++];if(x==="["){const out=[];if(tokens[p]!=="]"){out.push(expr());while(tokens[p]===","){p++;out.push(expr());}}if(tokens[p++]!=="]")throw Error("list close");return out;}if(x==="("){const v=expr();if(tokens[p++]!==")")throw Error("paren close");return v;}if(/^[0-9]+$/.test(x??""))return Number(x);if(/^[A-Za-z_][A-Za-z0-9_]*$/.test(x??""))return resolve(x);throw Error("literal atom "+x);}
  function expr(){let v=atom();while(tokens[p]==="++"){p++;const w=atom();if(!Array.isArray(v)||!Array.isArray(w))throw Error("non-list append");v=v.concat(w);}return v;}
  const out=expr();if(p!==tokens.length)throw Error("trailing tokens");return out;
 }
 return {definitions,resolve,parse};
}
