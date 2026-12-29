"use strict";
// Independent review utilities. Ordinary saved JSON only; no transcript execution.
function canonical(v){
  if(Array.isArray(v))return v.map(canonical);
  if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]));
  return v;
}
function equal(a,b){return JSON.stringify(canonical(a))===JSON.stringify(canonical(b));}
function occurrences(s,x){const out=[];for(let i=0;(i=s.indexOf(x,i))>=0;i+=x.length)out.push(i);return out;}
function applyFrames(s,frames,inverse=false){
  const log=[];
  for(const f of (inverse?[...frames].reverse():frames)){
    const from=inverse?f.after:f.before,to=inverse?f.before:f.after;
    const positions=occurrences(s,from),expected=inverse?f.positions_after:f.positions_before;
    if(positions.length!==f.count||!equal(positions,expected))throw Error("Frame positions "+f.id);
    log.push({id:f.id,occurrences:positions.length});s=s.split(from).join(to);
  }
  return {text:s,log};
}
function topDefs(s){
  const ms=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};
  for(let i=0;i<ms.length;i++){
    let end=i+1<ms.length?ms[i+1].index:s.length;
    const chunk=s.slice(ms[i].index,end);
    const nondef=chunk.search(/\n(?:class |OPENER =|if __name__)/);
    if(nondef>=0)end=ms[i].index+nondef+1;
    out[ms[i][1]]=s.slice(ms[i].index,end).trimEnd();
  }
  return out;
}
function rawHeader(source,name){
  if(!/^[A-Za-z_]\w*$/.test(name))throw Error("Unexpected local theorem name");
  const re=new RegExp("^theorem "+name+"(?=\\s)","m"),m=re.exec(source);
  if(!m)throw Error("Theorem absent "+name);
  const start=m.index+m[0].length,end=source.indexOf(":=",start);
  if(end<0)throw Error("Header end "+name);return source.slice(start,end);
}
function auditExamples(audit){
  const ms=[...audit.matchAll(/^example(?=\s)/gm)];
  return ms.map((m,i)=>{const st=m.index+m[0].length,en=audit.indexOf(":=",st);
    const lim=i+1<ms.length?ms[i+1].index:audit.length;
    return {raw:audit.slice(st,en),body:audit.slice(en+2,lim).split("\n#print")[0].trim()};});
}
function binderNames(header){
  const s=header.trimStart(),out=[];let p=0;
  while(p<s.length){
    while(/\s/.test(s[p]||"")&&p<s.length)p++;
    if(s[p]!=="(")break;
    const begin=++p;let depth=1;
    while(p<s.length&&depth){if(s[p]==="(")depth++;if(s[p]===")")depth--;p++;}
    if(depth)throw Error("Binder delimiters");
    const group=s.slice(begin,p-1),colon=group.indexOf(":");
    if(colon<0)throw Error("Untyped binder");
    out.push(...group.slice(0,colon).trim().split(/\s+/));
  }
  return out;
}
function losslessJSON(s){
  let p=0;const ws=()=>{while(/\s/.test(s[p]||"")&&p<s.length)p++;};
  function string(){const st=p++;let esc=false;for(;p<s.length;p++){const c=s[p];if(c==='"'&&!esc){p++;return JSON.parse(s.slice(st,p));}if(c==="\\"&&!esc)esc=true;else esc=false;}throw Error("JSON string");}
  function value(){ws();const c=s[p];
    if(c==='"')return string();
    if(c==="["){p++;const a=[];ws();if(s[p]==="]"){p++;return a;}while(true){a.push(value());ws();if(s[p++]==="]")return a;if(s[p-1]!==",")throw Error("JSON array");}}
    if(c==="{"){p++;const a={};ws();if(s[p]==="}"){p++;return a;}while(true){ws();if(s[p]!=='"')throw Error("JSON key");const k=string();if(Object.prototype.hasOwnProperty.call(a,k))throw Error("Duplicate JSON key");ws();if(s[p++]!==":")throw Error("JSON colon");a[k]=value();ws();if(s[p++]==="}")return a;if(s[p-1]!==",")throw Error("JSON object");}}
    for(const [word,v]of [["true",true],["false",false],["null",null]])if(s.startsWith(word,p)){p+=word.length;return v;}
    const m=/^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/.exec(s.slice(p));
    if(!m)throw Error("JSON token "+p);p+=m[0].length;return {$decimal:m[0]};
  }
  const v=value();ws();if(p!==s.length)throw Error("Trailing JSON");return v;
}
function numericTokens(v){
  if(v&&typeof v==="object"&&!Array.isArray(v)&&Object.keys(v).length===1&&typeof v.$decimal==="string")return [v.$decimal];
  return v&&typeof v==="object"?Object.values(v).flatMap(numericTokens):[];
}
function ordinary(v){
  if(v&&typeof v==="object"&&!Array.isArray(v)&&Object.keys(v).length===1&&typeof v.$decimal==="string")return Number(v.$decimal);
  if(Array.isArray(v))return v.map(ordinary);
  if(v&&typeof v==="object")return Object.fromEntries(Object.entries(v).map(([k,x])=>[k,ordinary(x)]));
  return v;
}
function pythonJSON(v,level=0){
  if(v&&typeof v==="object"&&!Array.isArray(v)&&Object.keys(v).length===1&&typeof v.$decimal==="string")return v.$decimal;
  if(v===null||typeof v==="boolean"||typeof v==="number")return JSON.stringify(v);
  if(typeof v==="string")return JSON.stringify(v).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
  const indent="  ".repeat(level),next=indent+"  ";
  if(Array.isArray(v))return v.length?"[\n"+v.map(x=>next+pythonJSON(x,level+1)).join(",\n")+"\n"+indent+"]":"[]";
  const ks=Object.keys(v).sort();return ks.length?"{\n"+ks.map(k=>next+pythonJSON(k)+": "+pythonJSON(v[k],level+1)).join(",\n")+"\n"+indent+"}":"{}";
}
module.exports={canonical,equal,occurrences,applyFrames,topDefs,rawHeader,auditExamples,binderNames,losslessJSON,numericTokens,ordinary,pythonJSON};
