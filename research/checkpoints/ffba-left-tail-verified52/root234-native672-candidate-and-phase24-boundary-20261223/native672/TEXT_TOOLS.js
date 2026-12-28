function native672IntakeTextTools(){
 function parseTokens(text){
  if(typeof text!=="string")throw Error("JSON text is required");
  let i=0;
  const ws=()=>{while(i<text.length&&/[ \t\r\n]/.test(text[i]))i++;};
  function stringToken(){
   const start=i;if(text[i++]!=='"')throw Error("JSON string expected");
   let closed=false;
   while(i<text.length){const c=text[i++];if(c==="\\"){if(i>=text.length)throw Error("Truncated escape");i++;}else if(c==='"'){closed=true;break;}else if(c.charCodeAt(0)<32)throw Error("Raw control character");}
   if(!closed)throw Error("Unterminated JSON string");
   const raw=text.slice(start,i);return {kind:"string",raw,value:JSON.parse(raw)};
  }
  function value(depth){
   if(depth>256)throw Error("JSON nesting exceeds the explicit contract");
   ws();const start=i,c=text[i];
   if(c==='"')return stringToken();
   if(c==="{"){
    i++;ws();const entries=[],seen=new Set();
    if(text[i]==="}"){i++;return {kind:"object",entries};}
    while(true){
     ws();const key=stringToken();if(seen.has(key.value))throw Error("Duplicate JSON object key");seen.add(key.value);
     ws();if(text[i++]!==":")throw Error("JSON object colon expected");
     entries.push({key,node:value(depth+1)});ws();
     if(text[i]==="}"){i++;break;}if(text[i++]!==",")throw Error("JSON object comma expected");
    }
    return {kind:"object",entries};
   }
   if(c==="["){
    i++;ws();const items=[];if(text[i]==="]"){i++;return {kind:"array",items};}
    while(true){items.push(value(depth+1));ws();if(text[i]==="]"){i++;break;}if(text[i++]!==",")throw Error("JSON array comma expected");}
    return {kind:"array",items};
   }
   const match=/^(?:-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?|true|false|null)/.exec(text.slice(i));
   if(!match)throw Error("Strict JSON scalar expected");
   i+=match[0].length;return {kind:"scalar",raw:text.slice(start,i)};
  }
  const node=value(0);ws();if(i!==text.length)throw Error("Trailing JSON text");
  return {node,value:JSON.parse(text)};
 }
 function unicodeCompare(a,b){
  const x=Array.from(a,c=>c.codePointAt(0)),y=Array.from(b,c=>c.codePointAt(0));
  for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]<y[i]?-1:1;
  return x.length===y.length?0:x.length<y.length?-1:1;
 }
 function pythonReceipt(node){
  function format(n,level){
   if(n.kind==="string"||n.kind==="scalar")return n.raw;
   if(n.kind==="array"){
    if(!n.items.length)return "[]";
    return "[\n"+n.items.map(v=>" ".repeat((level+1)*2)+format(v,level+1)).join(",\n")+"\n"+" ".repeat(level*2)+"]";
   }
   if(n.kind!=="object")throw Error("Unknown JSON token node");
   for(let i=1;i<n.entries.length;i++)if(unicodeCompare(n.entries[i-1].key.value,n.entries[i].key.value)>=0)throw Error("Provider JSON keys are not Python sort_keys order");
   if(!n.entries.length)return "{}";
   return "{\n"+n.entries.map(e=>" ".repeat((level+1)*2)+e.key.raw+": "+format(e.node,level+1)).join(",\n")+"\n"+" ".repeat(level*2)+"}";
  }
  if(node.kind!=="object")throw Error("Provider receipt must be a JSON object");
  return format(node,0)+"\n";
 }
 function decodeRawJobLog(rawText){
  const root=parseTokens(rawText).value,found=[];
  const object=v=>v&&typeof v==="object"&&!Array.isArray(v);
  function inspect(v,where,allowBlocks){
   if(!object(v))throw Error("Tool response object required");
   if(v.isError===true)throw Error("Job-log tool returned an error");
   if(typeof v.content==="string")found.push({where:where+".content",content:v.content});
   if(v.structuredContent!==undefined){
    if(!object(v.structuredContent)||typeof v.structuredContent.content!=="string")throw Error("Malformed structured job-log payload");
    found.push({where:where+".structuredContent.content",content:v.structuredContent.content});
   }
   if(allowBlocks&&Array.isArray(v.content)){
    for(let i=0;i<v.content.length;i++){
     const block=v.content[i];
     if(!object(block)||block.type!=="text"||typeof block.text!=="string")continue;
     let payload;try{payload=parseTokens(block.text).value;}catch{continue;}
     if(object(payload)&&(typeof payload.content==="string"||payload.structuredContent!==undefined))
      inspect(payload,where+".content["+i+"].text(JSON)",false);
    }
   }
  }
  inspect(root,"raw",true);
  if(found.length===0)throw Error("No recognized content:string job-log payload");
  if(found.some(v=>v.content!==found[0].content))throw Error("Conflicting job-log payload copies");
  return {log:found[0].content,payload_paths:found.map(v=>v.where)};
 }
 function consoleRecords(log){
  if(typeof log!=="string")throw Error("Decoded log string required");
  const records=[];
  for(const [lineIndex,line]of log.split("\n").entries()){
   const start=line.indexOf("{");if(start<0)continue;
   const json=line.slice(start);let parsed;try{parsed=parseTokens(json);}catch{continue;}
   if(parsed.value&&typeof parsed.value==="object"&&!Array.isArray(parsed.value))
    records.push({line:lineIndex+1,json,node:parsed.node,data:parsed.value});
  }
  return records;
 }
 function canonicalAbsolute(path){
  return typeof path==="string"&&path.startsWith("/")&&path!=="/"&&!path.endsWith("/")&&!path.includes("\\")&&!path.includes("\u0000")&&path.split("/").slice(1).every(p=>p!==""&&p!=="."&&p!=="..");
 }
 return {parseTokens,pythonReceipt,decodeRawJobLog,consoleRecords,canonicalAbsolute};
}